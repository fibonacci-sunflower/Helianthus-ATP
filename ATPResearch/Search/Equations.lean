import Lean

open Lean Meta Elab Tactic

namespace ATPResearch.Equations

private inductive Source where
  | lemma (name : Name)
  | hypothesis (proof : Expr)

private def Source.proof : Source → MetaM Expr
  | .lemma name => mkConstWithFreshMVarLevels name
  | .hypothesis proof => pure proof

private structure Rule where
  source : Source
  reverse : Bool

private def headKey (term : Expr) : Option (Expr × Nat) :=
  let head := term.getAppFn
  match head with
  | .const name _ => some (mkConst name, term.getAppNumArgs)
  | .fvar _ => some (head, term.getAppNumArgs)
  | _ => none

private abbrev RuleIndex := Std.HashMap (Expr × Nat) (Array Rule)

private def indexRules (sources : Array Source) : MetaM RuleIndex :=
  withoutModifyingState do
    let mut index : RuleIndex := {}
    for source in sources do
      let proof ← source.proof
      let (_, _, body) ← forallMetaTelescopeReducing (← inferType proof)
      let some (_, lhs, rhs) ← matchEq? body | continue
      for (side, reverse) in [(lhs, false), (rhs, true)] do
        if let some key := headKey side.consumeMData then
          index := index.alter key fun rules => some ((rules.getD #[]).push ⟨source, reverse⟩)
    return index

private inductive Frame where
  | fn (arg : Expr)
  | arg (fn : Expr)

private def plug (term : Expr) (frames : List Frame) : Expr :=
  frames.foldl (fun term frame => match frame with
    | .fn arg => mkApp term arg
    | .arg fn => mkApp fn term) term

private partial def locations (rules : RuleIndex) (term : Expr) (frames : List Frame := [])
    (found : Array (Expr × List Frame × Array Rule) := #[]) :
    Array (Expr × List Frame × Array Rule) :=
  let term := term.consumeMData
  let found := match (headKey term).bind (fun key => rules[key]?) with
    | some matching => found.push (term, frames, matching)
    | none => found
  match term with
  | .app fn arg =>
    let found := locations rules fn (.fn arg :: frames) found
    locations rules arg (.arg fn :: frames) found
  | _ => found

-- Match at a single application position. Every binder in the rule must be
-- instantiated by the match before accepting its proof.
private def rewriteAt (rule : Rule) (term : Expr) (frames : List Frame) :
    MetaM (Option (Expr × Expr)) := withoutModifyingState do
  let lemma ← rule.source.proof
  let (args, _, body) ← forallMetaTelescopeReducing (← inferType lemma)
  let some (_, lhs, rhs) ← matchEq? body | return none
  let (pattern, replacement) := if rule.reverse then (rhs, lhs) else (lhs, rhs)
  unless ← withReducible (isDefEq pattern term) do return none
  let proof ← instantiateMVars (mkAppN lemma args)
  let replacement ← instantiateMVars replacement
  if proof.hasMVar || replacement.hasMVar || term == replacement then return none
  let proof ← if rule.reverse then mkEqSymm proof else pure proof
  if frames.isEmpty then return some (replacement, proof)
  let some proof ← observing? (do
    let context := mkLambda `value .default (← inferType term) (plug (mkBVar 0) frames)
    check context
    mkCongrArg context proof) | return none
  return some (plug replacement frames, proof)

private structure Node where
  term : Expr
  proof : Expr
  fromLeft : Bool
  depth : Nat := 0
  reverseSteps : Nat := 0
  deriving Inhabited

private structure Work where
  states : Nat := 0
  expanded : Nat := 0
  attempts : Nat := 0
  proofSteps : Nat := 0
  reverseSteps : Nat := 0

private structure JoinWork where
  tried : Std.HashSet (Expr × Expr) := {}
  cached : Nat := 0
  capped : Nat := 0
  endpoint : Nat := 0
  interior : Nat := 0

private def joinLimit : Nat := 64
private def comparisonCap : Nat := 4000

private def boundedProbe (cap : Nat) (action : MetaM α) : MetaM (Option α) := do
  let context ← readThe Core.Context
  let start ← IO.getNumHeartbeats
  let limit := if context.maxHeartbeats == 0 then cap else
    min cap (context.maxHeartbeats - (start - context.initHeartbeats))
  if limit == 0 then return none
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with initHeartbeats := start, maxHeartbeats := limit }) do
      let result ← withoutModifyingState action
      if (← IO.getNumHeartbeats) - start > limit then return none
      return some result)
    (fun e => if e.isMaxHeartbeat || e.isMaxRecDepth then pure none else throw e)

private def joinPair (term : Expr) (fromLeft : Bool) (candidate : Node) : Expr × Expr :=
  if fromLeft then (term, candidate.term) else (candidate.term, term)

private def checkJoin (work : IO.Ref JoinWork) (term : Expr) (fromLeft : Bool)
    (candidate : Node) (cap := comparisonCap) : MetaM Bool := do
  let pair := joinPair term fromLeft candidate
  let stats ← work.get
  if stats.tried.contains pair then
    work.modify fun w => { w with cached := w.cached + 1 }
    return false
  if stats.tried.size >= joinLimit then return false
  work.modify fun w => { w with tried := w.tried.insert pair }
  match ← boundedProbe cap (withDefault (isDefEq pair.1 pair.2)) with
  | none =>
    work.modify fun w => { w with capped := w.capped + 1 }
    return false
  | some false => return false
  | some true =>
    work.modify fun w =>
      if candidate.depth == 0 then { w with endpoint := w.endpoint + 1 }
      else { w with interior := w.interior + 1 }
    return true

private def isPeer (key : Expr × Nat) (fromLeft : Bool) (candidate : Node) : Bool :=
  candidate.fromLeft != fromLeft && candidate.depth != 0 && headKey candidate.term == some key

-- Try the opposite endpoint and the first two queued peers with the same head.
-- The queue provides deterministic ordering and keeps the raw rewrite states.
private def nearMeeting (work : IO.Ref JoinWork) (term : Expr) (fromLeft : Bool)
    (endpoint : Node) (queue : Array Node) : MetaM (Option Node) := do
  if (← work.get).tried.size >= joinLimit then return none
  if ← checkJoin work term fromLeft endpoint then return some endpoint
  let some key := headKey term | return none
  let mut peers := 0
  for candidate in queue do
    unless isPeer key fromLeft candidate do continue
    if ← checkJoin work term fromLeft candidate then return some candidate
    peers := peers + 1
    if peers == 2 then break
  return none

private structure Probe where
  source : Node
  candidate : Node
  deriving Inhabited

private structure RankedJoin where
  forms : Std.HashMap Expr (Option Expr) := {}
  queued : Std.HashSet (Expr × Expr) := {}
  similar : Array Probe := #[]
  fallback : Array Probe := #[]
  nextSimilar : Nat := 0
  nextFallback : Nat := 0
  shapeHits : Nat := 0
  shapeCaps : Nat := 0
  shapeRaw : Nat := 0
  spent : Nat := 0

private def probeBudget : Nat := joinLimit * comparisonCap

private def reducedForm (ranked : IO.Ref RankedJoin) (term : Expr) : MetaM (Option Expr) := do
  let state ← ranked.get
  if let some cached := state.forms[term]? then
    ranked.modify fun w => { w with shapeHits := w.shapeHits + 1 }
    return cached
  let cap := min 2000 (min (64000 - state.shapeRaw) (probeBudget - state.spent))
  if cap == 0 then return none
  let start ← IO.getNumHeartbeats
  let form ← boundedProbe cap (whnfD term)
  let cost := (← IO.getNumHeartbeats) - start
  ranked.modify fun w => { w with
    forms := w.forms.insert term form
    shapeCaps := w.shapeCaps + (if form.isNone then 1 else 0)
    shapeRaw := w.shapeRaw + cost
    spent := w.spent + cost }
  return form

private def rankedCheck (work : IO.Ref JoinWork) (ranked : IO.Ref RankedJoin)
    (probe : Probe) : MetaM Bool := do
  let cap := min comparisonCap (probeBudget - (← ranked.get).spent)
  if cap == 0 then return false
  let start ← IO.getNumHeartbeats
  let equal ← checkJoin work probe.source.term probe.source.fromLeft probe.candidate cap
  let cost := (← IO.getNumHeartbeats) - start
  ranked.modify fun w => { w with spent := w.spent + cost }
  return equal

-- Exact agreement of the reduced forms justifies trying a pair immediately.
-- Other pairs wait for the rewrite agenda, with matching reduced heads first.
private def rankPair (work : IO.Ref JoinWork) (ranked : IO.Ref RankedJoin)
    (source candidate : Node) : MetaM Bool := do
  let pair := joinPair source.term source.fromLeft candidate
  if (← ranked.get).queued.contains pair || (← work.get).tried.contains pair then return false
  let left ← reducedForm ranked source.term
  let right ← reducedForm ranked candidate.term
  let probe := ⟨source, candidate⟩
  if left.isSome && left == right then return ← rankedCheck work ranked probe
  let leftHead := left.bind headKey
  let similar := leftHead.isSome && leftHead == right.bind headKey
  ranked.modify fun w =>
    if similar then
      if w.similar.size < joinLimit then
        { w with similar := w.similar.push probe, queued := w.queued.insert pair }
      else w
    else if w.fallback.size < joinLimit then
      { w with fallback := w.fallback.push probe, queued := w.queued.insert pair }
    else w
  return false

private def rankedMeeting (work : IO.Ref JoinWork) (ranked : IO.Ref RankedJoin)
    (source endpoint : Node) (queue : Array Node) : MetaM (Option Node) := do
  if (← work.get).tried.size >= joinLimit || (← ranked.get).spent >= probeBudget then return none
  if ← rankPair work ranked source endpoint then return some endpoint
  let some key := headKey source.term | return none
  let mut peers := 0
  for candidate in queue do
    unless isPeer key source.fromLeft candidate do continue
    if ← rankPair work ranked source candidate then return some candidate
    peers := peers + 1
    if peers == 2 then break
  return none

private def meetingProof (work : IO.Ref Work) (source meeting : Node) : MetaM Expr := do
  let (l, r) := if source.fromLeft then (source.proof, meeting.proof) else (meeting.proof, source.proof)
  work.modify fun w => { w with
    proofSteps := source.depth + meeting.depth
    reverseSteps := source.reverseSteps + meeting.reverseSteps }
  mkEqTrans l (← mkEqSymm r)

private def delayedMeeting (work : IO.Ref Work) (join : IO.Ref JoinWork)
    (ranked : IO.Ref RankedJoin) (count : Nat) : MetaM (Option Expr) := do
  for _ in [:count] do
    if (← join.get).tried.size >= joinLimit then return none
    let state ← ranked.get
    if state.spent >= probeBudget then return none
    let probe ← if let some probe := state.similar[state.nextSimilar]? then do
      ranked.modify fun w => { w with nextSimilar := w.nextSimilar + 1 }
      pure probe
    else if let some probe := state.fallback[state.nextFallback]? then do
      ranked.modify fun w => { w with nextFallback := w.nextFallback + 1 }
      pure probe
    else return none
    if ← rankedCheck join ranked probe then
      return some (← meetingProof work probe.source probe.candidate)
  return none

private inductive JoinOrder where
  | disabled
  | fifo
  | ranked
  deriving BEq

private def search (lhs rhs : Expr) (rules : RuleIndex) (twoSided : Bool)
    (work : IO.Ref Work) (join : Option (IO.Ref JoinWork))
    (ranked : Option (IO.Ref RankedJoin)) : MetaM (Option Expr) := do
  if ← withReducible (isDefEq lhs rhs) then return some (← mkEqRefl lhs)
  let left : Node := ⟨lhs, ← mkEqRefl lhs, true, 0, 0⟩
  let right : Node := ⟨rhs, ← mkEqRefl rhs, false, 0, 0⟩
  let mut queue := if twoSided then #[left, right] else #[left]
  let mut leftSeen : Std.HashMap Expr Node := ({} : Std.HashMap Expr Node).insert lhs left
  let mut rightSeen : Std.HashMap Expr Node := ({} : Std.HashMap Expr Node).insert rhs right
  let mut next := 0
  let mut attempts := 0
  let mut layer := 0
  let drain (count : Nat) : MetaM (Option Expr) := match join, ranked with
    | some join, some ranked => delayedMeeting work join ranked count
    | _, _ => pure none
  let sizeLimit := max 256 (2 * max lhs.sizeWithoutSharing rhs.sizeWithoutSharing)
  work.modify fun w => { w with states := queue.size }
  while next < queue.size do
    let node := queue[next]!
    next := next + 1
    if node.depth > layer then
      layer := node.depth
      if let some proof ← drain 2 then return some proof
    if node.depth == 6 then continue
    work.modify fun w => { w with expanded := w.expanded + 1 }
    let own := if node.fromLeft then leftSeen else rightSeen
    let other := if node.fromLeft then rightSeen else leftSeen
    let otherRoot := if node.fromLeft then right else left
    let mut seen := own
    for (term, frames, matching) in locations rules node.term do
      for rule in matching do
        if attempts == 768 then return ← drain (2 * joinLimit)
        attempts := attempts + 1
        work.modify fun w => { w with attempts }
        let some (term, edge) ← rewriteAt rule term frames | continue
        if seen.contains term || term.sizeWithoutSharing > sizeLimit then continue
        let depth := node.depth + 1
        let reverseSteps := node.reverseSteps + (if rule.reverse then 1 else 0)
        let makeCandidate := do
          return Node.mk term (← mkEqTrans node.proof edge) node.fromLeft depth reverseSteps
        let mut ready := none
        let meeting ← if let some previous := other[term]? then pure (some previous)
          else if ← withReducible (isDefEq term otherRoot.term) then pure (some otherRoot)
          else if let some join := join then
            if let some ranked := ranked then do
              let candidate ← makeCandidate
              ready := some candidate
              rankedMeeting join ranked candidate otherRoot queue
            else nearMeeting join term node.fromLeft otherRoot queue
          else pure none
        if meeting.isSome || queue.size < 128 then
          let candidate ← match ready with
            | some candidate => pure candidate
            | none => makeCandidate
          if let some meeting := meeting then return some (← meetingProof work candidate meeting)
          queue := queue.push candidate
          seen := seen.insert term candidate
          work.modify fun w => { w with states := queue.size }
    if node.fromLeft then leftSeen := seen else rightSeen := seen
  drain (2 * joinLimit)

private def solve (names : Array Name) (twoSided : Bool) (order : JoinOrder := .disabled) :
    TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) ← matchEq? target | throwError "expected an equality goal"
  if target.hasMVar then throwError "equational search requires a fixed goal"
  let mut sources := names.map Source.lemma
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      sources := sources.push (.hypothesis decl.toExpr)
  let rules ← indexRules sources
  let work ← IO.mkRef ({} : Work)
  let join ← if order != .disabled then some <$> IO.mkRef ({} : JoinWork) else pure none
  let ranked ← if order == .ranked then some <$> IO.mkRef ({} : RankedJoin) else pure none
  try
    let some proof ← search lhs rhs rules twoSided work join ranked
      | throwError "equational search exhausted its bounded rewrite graph"
    goal.assign proof
    replaceMainGoal []
  finally
    let w ← work.get
    logInfo m!"atp_equation_work: {w.states} {w.expanded} {w.attempts} {w.proofSteps} {w.reverseSteps}"
    if let some join := join then
      let j ← join.get
      logInfo m!"atp_equation_join: {j.tried.size} {j.cached} {j.capped} {j.endpoint} {j.interior}"
    if let some ranked := ranked then
      let r ← ranked.get
      logInfo m!"atp_equation_rank: {r.forms.size} {r.shapeHits} {r.shapeCaps} {r.queued.size} {r.spent}"

elab "equations_meet" "[" rules:ident,* "]" : tactic => do
  let names ← rules.getElems.mapM fun id => realizeGlobalConstNoOverloadWithInfo id.raw
  solve names true

elab "equations_forward" "[" rules:ident,* "]" : tactic => do
  let names ← rules.getElems.mapM fun id => realizeGlobalConstNoOverloadWithInfo id.raw
  solve names false

elab "equations_meet_defeq" "[" rules:ident,* "]" : tactic => do
  let names ← rules.getElems.mapM fun id => realizeGlobalConstNoOverloadWithInfo id.raw
  solve names true .fifo

elab "equations_meet_ranked" "[" rules:ident,* "]" : tactic => do
  let names ← rules.getElems.mapM fun id => realizeGlobalConstNoOverloadWithInfo id.raw
  solve names true .ranked

private inductive AccumulatorSide where
  | suffix
  | prefix

private inductive AccumulatorOp where
  | append
  | add
  | mul

private def AccumulatorOp.operations : AccumulatorOp → Name × Name
  | .append => (``HAppend.hAppend, ``List.append)
  | .add => (``HAdd.hAdd, ``Nat.add)
  | .mul => (``HMul.hMul, ``Nat.mul)

private def AccumulatorOp.identity : AccumulatorOp → AccumulatorSide → Name
  | .append, .suffix => ``List.append_nil
  | .append, .prefix => ``List.nil_append
  | .add, .suffix => ``Nat.add_zero
  | .add, .prefix => ``Nat.zero_add
  | .mul, .suffix => ``Nat.mul_one
  | .mul, .prefix => ``Nat.one_mul

private def AccumulatorOp.ofInitial (initial : Expr) : MetaM (Option AccumulatorOp) := do
  if initial.isAppOfArity ``List.nil 1 then return some .append
  match ← getNatValue? initial with
  | some 0 => return some .add
  | some 1 => return some .mul
  | _ => return none

private def AccumulatorOp.operands? (op : AccumulatorOp) (update : Expr) :
    Option (Expr × Expr) := do
  let (overloaded, direct) := op.operations
  let directArity := match op with
    | .append => 3
    | _ => 2
  guard (update.isAppOfArity overloaded 6 || update.isAppOfArity direct directArity)
  return (update.appFn!.appArg!, update.appArg!)

private structure AccumulatorCandidate where
  call : Expr
  output : Expr
  position : Nat
  reversed : Bool
  preferPrefix : Bool
  op : AccumulatorOp

-- The base must return the parameter, and a recursive call on a constructor
-- field must update that same parameter using its old value.
private def accumulatorEvidence (op : AccumulatorOp) (head : Name) (arity major position : Nat) :
    MetaM (Option Bool) := do
  let some equations ← getEqnsFor? head | return none
  let mut projects := false
  let mut updates := false
  let mut prefersPrefix := false
  for equation in equations do
    let (base, step, prefixStep) ← forallTelescope (← getConstInfo equation).type fun _ body => do
      let some (_, lhs, rhs) := body.eq? | return (false, false, false)
      unless lhs.isAppOfArity head arity do return (false, false, false)
      let args := lhs.getAppArgs
      let constructor ← (← whnf args[major]!).toCtorIfLit
      let acc := args[position]!
      unless acc.isFVar do return (false, false, false)
      let .const ctor _ := constructor.getAppFn | return (false, false, false)
      let .ctorInfo _ ← getConstInfo ctor | return (false, false, false)
      let fields := constructor.getAppArgs
      let changingCall (term : Expr) := Id.run do
        unless term.isAppOfArity head arity do return false
        let args := term.getAppArgs
        let child := args[major]!
        let update := args[position]!
        unless child.isFVar && fields.contains child do return false
        match op with
        | .append => return update != acc && update.containsFVar acc.fvarId!
        | _ =>
          let some (left, right) := op.operands? update | return false
          return (left == acc && !right.containsFVar acc.fvarId!) ||
            (right == acc && !left.containsFVar acc.fvarId!)
      let prefixStep := (rhs.find? fun term => changingCall term &&
        ((op.operands? term.getAppArgs[position]!).map Prod.fst) == some acc).isSome
      return (rhs == acc, prefixStep || (rhs.find? changingCall).isSome, prefixStep)
    projects := projects || base
    updates := updates || step
    prefersPrefix := prefersPrefix || prefixStep
  return if projects && updates then some prefersPrefix else none

private def accumulatorCandidate (focus : FVarId) (lhs rhs : Expr) :
    MetaM (Option AccumulatorCandidate) := do
  for (call, output, reversed) in [(lhs, rhs, false), (rhs, lhs, true)] do
    let .const head _ := call.getAppFn | continue
    let args := call.getAppArgs
    let some major := args.findIdx? (· == mkFVar focus) | continue
    for position in [:args.size] do
      let initial := args[position]!
      let some op ← AccumulatorOp.ofInitial initial | continue
      unless ← withReducible (isDefEq (← inferType initial) (← inferType output)) do continue
      if let some preferPrefix ← accumulatorEvidence op head args.size major position then
        return some { call, output, position, reversed, preferPrefix, op }
  return none

private def accumulatorMotive (candidate : AccumulatorCandidate) (side : AccumulatorSide) :
    MetaM Expr := do
  let args := candidate.call.getAppArgs
  let initial := args[candidate.position]!
  withLocalDeclD `acc (← inferType initial) fun acc => do
    let lhs := mkAppN candidate.call.getAppFn (args.set! candidate.position acc)
    let opArgs := match side with
      | .suffix => #[candidate.output, acc]
      | .prefix => #[acc, candidate.output]
    let rhs ← mkAppM candidate.op.operations.1 opArgs
    mkForallFVars #[acc] (← mkEq lhs rhs)

private structure ScreenWork where
  instances : Nat := 0
  refuted : Nat := 0
  capped : Nat := 0
  inductionTrials : Nat := 0
  transported : Nat := 0

private inductive ScreenMode where
  | full
  | short
  | directed
  | helper
  | commutative
  | forwarding

private def ScreenMode.usesCommutativity : ScreenMode → Bool
  | .commutative | .forwarding => true
  | _ => false

-- Only generate closed samples for nonindexed inductive types.
private def constructorHeads (type : Expr) : MetaM (List (Expr × Nat)) := do
  let type ← whnf type
  if type.hasFVar || type.hasMVar then return []
  let .const name levels := type.getAppFn | return []
  let .inductInfo info ← getConstInfo name | return []
  if info.numIndices != 0 then return []
  (info.ctors.take 4).mapM fun name => do
    let ctor ← getConstInfoCtor name
    return (mkAppN (mkConst name levels) type.getAppArgs, ctor.numFields)

private def shallowSamples (type : Expr) : MetaM (Array Expr) := do
  if (← whnf type).isConstOf ``Nat then return #[mkNatLit 0, mkNatLit 1, mkNatLit 2]
  let ctors ← constructorHeads type
  let mut values := (ctors.filterMap fun (ctor, fields) =>
    if fields == 0 then some ctor else none).toArray
  for (ctor, fields) in ctors do
    if fields == 0 || fields > 6 then continue
    let samples ← forallTelescope (← inferType ctor) fun fields _ => do
      let choices ← fields.mapM fun field => do
        let type ← whnf (← inferType field)
        if type.isConstOf ``Nat then
          return #[mkNatLit 0, mkNatLit 1, mkNatLit 2]
        return (← constructorHeads type).filterMap (fun (ctor, count) =>
          if count == 0 then some ctor else none) |>.toArray
      if choices.any Array.isEmpty then return #[]
      return (#[0, 1, 2]).map fun i => mkAppN ctor (choices.map fun values =>
        values[min i (values.size - 1)]!)
    for sample in samples do
      unless values.contains sample do values := values.push sample
    if values.size >= 4 then break
  return values.extract 0 4

private def groundInput (fields : Array Expr) (pattern : Expr) : MetaM (Option Expr) := do
  let mut input := pattern
  for field in fields do
    unless input.containsFVar field.fvarId! do continue
    let type ← whnf (← inferType field)
    let value ← if type.isConstOf ``Nat then pure (some (mkNatLit 0))
      else pure (((← constructorHeads type).find? (fun (_, count) => count == 0)).map Prod.fst)
    let some value := value | return none
    input := input.replaceFVar field value
  return if input.hasFVar || input.hasMVar then none else some input

private def conditionalArgs? (term : Expr) : Option (Expr × Expr × Expr) := do
  guard (term.isAppOfArity ``ite 5 || term.isAppOfArity ``dite 5 || term.isAppOfArity ``cond 4)
  let args := term.getAppArgs
  return (args[1]!, args[args.size - 2]!, args.back!)

-- Inspect only equations of the form f x₁ … xₙ = g x₁ … xₙ.
private def forwardingHelper (head equation : Name) (arity : Nat) : MetaM (Option Name) := do
  forallTelescope (← getConstInfo equation).type fun fields body => do
    let some (_, lhs, rhs) := body.eq? | return none
    unless lhs.isAppOfArity head arity && lhs.getAppArgs == fields &&
        rhs.getAppArgs == fields do return none
    let .const forwarded _ := rhs.getAppFn | return none
    return if forwarded == head then none else some forwarded

-- Use one registered helper equation to propose a shape for an input or one
-- of its fields. The enclosed ground probe still decides whether it refutes.
private def helperSample (fields : Array Expr) (input rhs acc : Expr) (forwarding : Bool) :
    MetaM (Option Expr) := do
  let erased (branch : Expr) := !branch.containsFVar acc.fvarId!
  let some conditional := rhs.find? (fun term =>
    match conditionalArgs? term with
    | some (_, yes, no) => erased yes != erased no
    | none => false) | return none
  let some (condition, yes, _) := conditionalArgs? conditional | return none
  let desired := mkConst (if erased yes then ``Bool.true else ``Bool.false)
  let calls := match condition.eq? with
    | some (_, lhs, rhs) => [(lhs, some rhs), (rhs, some lhs)]
    | none => [(condition, none)]
  for (call, expected) in calls do
    let .const head _ := call.getAppFn | continue
    let args := call.getAppArgs
    let some pos := args.findIdx? (fun arg =>
      arg.hasFVar && (input.find? (· == arg)).isSome) | continue
    let some direct ← getEqnsFor? head | continue
    let mut equations := direct
    let mut helper := head
    if forwarding && direct.size == 1 then
      if let some forwarded ← forwardingHelper head direct[0]! args.size then
        if let some forwardedEquations ← getEqnsFor? forwarded then
          equations := forwardedEquations
          helper := forwarded
    for equation in equations.toList.take 4 do
      let sample ← forallTelescope (← getConstInfo equation).type fun helperFields body => do
        let some (_, lhs, value) := body.eq? | return none
        unless lhs.isAppOfArity helper args.size && !value.hasFVar do return none
        let patterns := lhs.getAppArgs
        for i in [:args.size] do
          if i != pos && !args[i]!.hasFVar && !patterns[i]!.hasFVar then
            unless ← isDefEq args[i]! patterns[i]! do return none
        let pattern ← (← whnf patterns[pos]!).toCtorIfLit
        let .const ctor _ := pattern.getAppFn | return none
        let .ctorInfo _ ← getConstInfo ctor | return none
        let result ← match expected with
          | some expected =>
            if expected.hasFVar then pure none else some <$> (mkDecide (← mkEq value expected))
          | none => if ← isProp value then some <$> mkDecide value else pure (some value)
        let some result := result | return none
        unless ← isDefEq result desired do return none
        groundInput (fields ++ helperFields) (input.replace fun e =>
          if e == args[pos]! then some pattern else none)
      if sample.isSome then return sample
  return none

-- Field defaults only generate candidates. A counterexample still needs proof.
private def directedSamples (focus : FVarId) (candidate : AccumulatorCandidate)
    (mode : ScreenMode) :
    MetaM (Array Expr) := do
  let .const head _ := candidate.call.getAppFn | return #[]
  let args := candidate.call.getAppArgs
  let some major := args.findIdx? (· == mkFVar focus) | return #[]
  let some equations ← getEqnsFor? head | return #[]
  let mut samples := #[]
  for equation in equations.toList.take 8 do
    let sample ← forallTelescope (← getConstInfo equation).type fun fields body => do
      let some (_, lhs, rhs) := body.eq? | return none
      unless lhs.isAppOfArity head args.size do return none
      let args := lhs.getAppArgs
      let acc := args[candidate.position]!
      let input ← (← whnf args[major]!).toCtorIfLit
      let .const ctor _ := input.getAppFn | return none
      let .ctorInfo _ ← getConstInfo ctor | return none
      if acc.isFVar && rhs.containsFVar acc.fvarId! then
        let testsAccumulator := (rhs.find? fun term =>
          (conditionalArgs? term).any (fun (guard, _, _) => guard.containsFVar acc.fvarId!)).isSome
        unless testsAccumulator do
          match mode with
          | .helper | .commutative => return ← helperSample fields input rhs acc false
          | .forwarding => return ← helperSample fields input rhs acc true
          | _ => return none
      groundInput fields input
    if let some sample := sample then
      unless samples.contains sample do samples := samples.push sample
    if samples.size == 2 then break
  return samples

private structure GroundCounterexample where
  input : Expr
  seed : Expr
  proof : Expr

private structure ScreenResult where
  witness : Option GroundCounterexample := none
  capped : Bool := false

private def AccumulatorOp.commutativity : AccumulatorOp → Option Name
  | .add => some ``Nat.add_comm
  | .mul => some ``Nat.mul_comm
  | .append => none

private def groundMotive (focus input seed motive : Expr) : Expr :=
  (motive.replaceFVar focus input).bindingBody!.instantiate1 seed

private def checkGroundProof (proof target : Expr) : MetaM Bool := do
  let .ok actual := Kernel.check (← getEnv) {} proof | return false
  isDefEq actual target

private def checkedNegation (proposition : Expr) : MetaM (Option Expr) := do
  let result ← observing? do
    let negation := mkApp (mkConst ``Not) proposition
    unless ← isDefEq (← mkDecide negation) (mkConst ``Bool.true) do return none
    let proof ← instantiateMVars (← mkDecideProof negation)
    return if ← checkGroundProof proof negation then some proof else none
  return result.getD none

private def transportCounterexample (op : AccumulatorOp) (focus motive : Expr)
    (witness : GroundCounterexample) : MetaM (Option GroundCounterexample) := do
  let some law := op.commutativity | return none
  let proposition := groundMotive focus witness.input witness.seed motive
  let some (_, _, rhs) := proposition.eq? | return none
  let some (left, right) := op.operands? rhs | return none
  let commute ← mkAppM law #[left, right]
  let proof ← withLocalDeclD `h proposition fun h => do
    let reverseEq ← mkEqTrans h commute
    mkLambdaFVars #[h] (mkApp witness.proof reverseEq)
  let proof ← instantiateMVars proof
  unless ← checkGroundProof proof (mkApp (mkConst ``Not) proposition) do return none
  return some { witness with proof }

private def findCounterexample (focus : FVarId) (motive : Expr) (candidate : AccumulatorCandidate)
    (mode : ScreenMode) (work : IO.Ref ScreenWork) (previous : Option GroundCounterexample) :
    MetaM ScreenResult := do
  let x := mkFVar focus
  if (motive.abstract #[x]).hasFVar then return {}
  let (cap, limit) := match mode with
    | .full => (24000, 4)
    | _ => (16000, 2)
  let result ← boundedProbe cap do
    -- An instance can be inadmissible in a context that constrains the focus.
    for decl in ← getLCtx do
      if !decl.isAuxDecl && decl.fvarId != focus &&
          (decl.type.containsFVar focus || (← isProp decl.type)) then
        return none
    if let some witness := previous then
      let transported ← observing? (transportCounterexample candidate.op x motive witness)
      if let some (some witness) := transported then return some (witness, true)
    let inputs ← match mode with
      | .directed | .helper | .commutative | .forwarding => do
        let samples ← observing? (directedSamples focus candidate mode)
        pure (samples.getD #[])
      | _ => pure #[]
    let mut inputs := inputs
    if inputs.size < limit then
      for input in ← shallowSamples (← inferType x) do
        unless inputs.contains input do inputs := inputs.push input
        if inputs.size >= limit then break
    if inputs.isEmpty then return none
    let initial := candidate.call.getAppArgs[candidate.position]!
    let type ← inferType initial
    let extra ← if (← whnf type).isConstOf ``Nat then pure (some (mkNatLit 2))
      else pure (← shallowSamples type)[1]?
    let seeds := match mode with
      | .full => extra.toArray.push initial
      | _ => extra.toArray
    for seed in seeds do
      for input in inputs do
        let proposition := groundMotive x input seed motive
        if proposition.hasFVar || proposition.hasMVar then continue
        work.modify fun w => { w with instances := w.instances + 1 }
        if let some proof ← checkedNegation proposition then
          return some ({ input, seed, proof }, false)
    return none
  match result with
  | none =>
    work.modify fun w => { w with capped := w.capped + 1 }
    return { capped := true }
  | some none => return {}
  | some (some (witness, transported)) =>
    if transported then work.modify fun w => { w with transported := w.transported + 1 }
    return { witness := some witness }

private def accumulatorSides (candidate : AccumulatorCandidate) : AccumulatorSide × AccumulatorSide :=
  if candidate.preferPrefix then (.prefix, .suffix) else (.suffix, .prefix)

private def probeFirstOrientation (focus : FVarId) (candidate : AccumulatorCandidate)
    (mode : ScreenMode) (work : IO.Ref ScreenWork) (motive : Expr) :
    MetaM (ScreenResult × Option ScreenResult) := do
  let first ← findCounterexample focus motive candidate mode work none
  if mode.usesCommutativity then
    if candidate.op.commutativity.isSome && first.capped then
      -- Keep the other result even if transfer fails, so it is only probed once.
      let other ← accumulatorMotive candidate (accumulatorSides candidate).2
      let next ← findCounterexample focus other candidate mode work none
      if let some witness := next.witness then
        let transferred ← boundedProbe 6000 do
          observing? (transportCounterexample candidate.op (mkFVar focus) motive witness)
        if let some (some (some witness)) := transferred then
          work.modify fun w => { w with transported := w.transported + 1 }
          return ({ first with witness := some witness }, some next)
      return (first, some next)
  return (first, none)

private def proveAccumulator (focus : FVarId) (recursor : Name) (candidate : AccumulatorCandidate)
    (side : AccumulatorSide) (motive : Expr) (closeBranch : TacticM Unit) : TacticM Expr := do
  let initial := candidate.call.getAppArgs[candidate.position]!
  let witness ← mkFreshExprSyntheticOpaqueMVar motive
  for branch in ← witness.mvarId!.induction focus recursor do
    let (_, goal) ← branch.mvarId.intro1P
    setGoals [goal]
    closeBranch
    unless (← getUnsolvedGoals).isEmpty do
      throwError "accumulator induction branch remains open"
  let proof ← mkEqTrans (← instantiateMVars (mkApp witness initial))
    (← mkAppM (candidate.op.identity side) #[candidate.output])
  if candidate.reversed then mkEqSymm proof else pure proof

private inductive AccumulatorSearch where
  | fifo
  | simp
  | hybrid

-- Restore the original induction branch before FIFO. This preserves its rules
-- and starting expressions even when simplification made partial progress.
private def simplifyBeforeFifo (simplify fifo : TacticM Unit) : TacticM Unit := do
  let saved ← Tactic.saveState
  let context ← readThe Core.Context
  let start ← IO.getNumHeartbeats
  let cap := 32000
  let limit := if context.maxHeartbeats == 0 then cap else
    min cap (context.maxHeartbeats - (start - context.initHeartbeats))
  let outcome ← if limit == 0 then pure "capped" else
    tryCatchRuntimeEx
      (withTheReader Core.Context (fun c => { c with initHeartbeats := start, maxHeartbeats := limit }) do
        let closed ← observing? (simplify *> (List.isEmpty <$> getUnsolvedGoals))
        if (← IO.getNumHeartbeats) - start > limit then return "capped"
        return if closed == some true then "simp" else "open")
      (fun e => if e.isMaxHeartbeat || e.isMaxRecDepth then pure "capped" else throw e)
  unless outcome == "simp" do
    saved.restore (restoreInfo := true)
    fifo
  logInfo m!"atp_accumulator_branch: {outcome}"

private def solveAccumulator (focus : Syntax) (rules : Array Syntax) (search : AccumulatorSearch)
    (screen : Option (ScreenMode × IO.Ref ScreenWork) := none) :
    TacticM Unit := withMainContext do
  let focus ← getFVarId focus
  let names ← rules.mapM fun id => realizeGlobalConstNoOverloadWithInfo id
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) ← matchEq? target | throwError "expected an equality goal"
  if target.hasMVar then throwError "accumulator search requires a fixed goal"
  let some candidate ← accumulatorCandidate focus lhs rhs
    | throwError "no supported accumulator initialized at an identity"
  let .const inductiveName _ := (← whnf (← focus.getDecl).type).getAppFn
    | throwError "expected an inductive variable"
  let (firstSide, secondSide) := accumulatorSides candidate
  let sides := [firstSide, secondSide]
  let fifo := solve names true .fifo
  let closeBranch ← match search with
  | .fifo => pure fifo
  | .simp | .hybrid => do
    let lemmas ← names.mapM fun name => `(Parser.Tactic.simpLemma| $(mkIdent name):ident)
    let tactic ← `(tactic| simp only [$lemmas,*, *])
    let simplify := withOptions (fun opts => opts.setBool `linter.unusedSimpArgs false) (evalTactic tactic)
    match search with
    | .hybrid => pure (simplifyBeforeFifo simplify fifo)
    | _ => pure simplify
  let goals ← getUnsolvedGoals
  let saved ← Tactic.saveState
  let mut previous : Option GroundCounterexample := none
  let mut pending : Option ScreenResult := none
  for (side, index) in sides.zipIdx do
    let proof ← try
      let motive ← accumulatorMotive candidate side
      if let some (mode, work) := screen then
        let result ← if index == 0 then do
          let (first, later) ← probeFirstOrientation focus candidate mode work motive
          pending := later
          pure first
        else match pending with
          | some result => pure result
          | none => findCounterexample focus motive candidate mode work previous
        if let .commutative := mode then
          if candidate.op.commutativity.isSome then previous := result.witness
        if result.witness.isSome then
          work.modify fun w => { w with refuted := w.refuted + 1 }
          saved.restore (restoreInfo := true)
          continue
        work.modify fun w => { w with inductionTrials := w.inductionTrials + 1 }
      some <$> proveAccumulator focus (inductiveName ++ `rec) candidate side motive closeBranch
    catch _ =>
      saved.restore (restoreInfo := true)
      pure none
    if let some proof := proof then
      goal.assign proof
      setGoals goals.tail
      let orientation := match side with
        | .suffix => "suffix"
        | .prefix => "prefix"
      logInfo m!"atp_accumulator: {orientation}"
      return
  throwError "neither accumulator invariant closed its induction branches"

/-- Infer an invariant for a list or Nat accumulator and close branches by FIFO rewrite search. -/
elab "equations_accumulator" focus:ident "[" rules:ident,* "]" : tactic =>
  solveAccumulator focus.raw (rules.getElems.map (·.raw)) .fifo

/-- Try the same accumulator invariants with simplification in the induction branches. -/
elab "equations_accumulator_simp" focus:ident "[" rules:ident,* "]" : tactic =>
  solveAccumulator focus.raw (rules.getElems.map (·.raw)) .simp

/-- Try bounded simplification on each branch, with FIFO rewrite search as fallback. -/
elab "equations_accumulator_hybrid" focus:ident "[" rules:ident,* "]" : tactic =>
  solveAccumulator focus.raw (rules.getElems.map (·.raw)) .hybrid

private structure OptionOffsetCandidate where
  call : Expr
  output : Expr
  position : Nat
  unfoldProof : Option Expr
  reversed : Bool

private def optionOffsetEvidence (head : Name) (arity input position : Nat) : MetaM Bool := do
  let some equations ← getEqnsFor? head | return false
  let mut empty := false
  let mut advances := false
  for equation in equations.toList.take 8 do
    let (returnsNone, updatesOnTail) ← forallTelescope (← getConstInfo equation).type fun _ body => do
      let some (_, lhs, rhs) := body.eq? | return (false, false)
      unless lhs.isAppOfArity head arity do return (false, false)
      let args := lhs.getAppArgs
      let list := args[input]!
      if list.isAppOfArity ``List.nil 1 then
        return (rhs.isAppOfArity ``Option.none 1, false)
      let offset := args[position]!
      unless list.isAppOfArity ``List.cons 3 && offset.isFVar do return (false, false)
      let tail := list.appArg!
      let recurs := rhs.find? fun call => Id.run do
        unless call.isAppOfArity head arity do return false
        let updated := call.getAppArgs
        unless updated[input]! == tail do return false
        let update := updated[position]!
        if update.isAppOfArity ``Nat.succ 1 then return update.appArg! == offset
        let some (left, right) := AccumulatorOp.add.operands? update | return false
        let independent (term : Expr) := !term.containsFVar offset.fvarId!
        return (left == offset && independent right) || (right == offset && independent left)
      return (false, recurs.isSome)
    empty := empty || returnsNone
    advances := advances || updatesOnTail
  return empty && advances

private def optionOffsetPosition (focus call : Expr) : MetaM (Option Nat) := do
  let .const head _ := call.getAppFn | return none
  let args := call.getAppArgs
  let some input := args.findIdx? (· == focus) | return none
  for position in [:args.size] do
    unless (← getNatValue? args[position]!) == some 0 do continue
    if ← optionOffsetEvidence head args.size input position then return some position
  return none

private def optionOffsetCandidate (focus lhs rhs : Expr) : MetaM (Option OptionOffsetCandidate) := do
  for (side, output, reversed) in [(lhs, rhs, false), (rhs, lhs, true)] do
    if let some position ← optionOffsetPosition focus side then
      return some { call := side, output, position, unfoldProof := none, reversed }
    let .const wrapper _ := side.getAppFn | continue
    let some #[equation] ← getEqnsFor? wrapper | continue
    let some (call, unfoldProof) ← rewriteAt ⟨.lemma equation, false⟩ side [] | continue
    if let some position ← optionOffsetPosition focus call then
      return some { call, output, position, unfoldProof := some unfoldProof, reversed }
  return none

private def mapOffset (offset output : Expr) : MetaM Expr := do
  let shift ← withLocalDeclD `index (mkConst ``Nat) fun index => do
    mkLambdaFVars #[index] (← mkAppM ``HAdd.hAdd #[offset, index])
  mkAppM ``Option.map #[shift, output]

private def solveOptionOffset (focus : Syntax) (rules : Array Syntax) (splitResult : Bool) :
    TacticM Unit := withMainContext do
  let focus := mkFVar (← getFVarId focus)
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  if target.hasMVar then throwError "option-offset search requires a fixed goal"
  let some (type, lhs, rhs) ← matchEq? target | throwError "expected an equality goal"
  let optionNat := mkApp (mkConst ``Option [Level.zero]) (mkConst ``Nat)
  unless ← withReducible (isDefEq type optionNat) do throwError "expected an Option Nat result"
  let inputType ← whnf (← inferType focus)
  unless inputType.isAppOfArity ``List 1 do throwError "expected a list input"
  let some candidate ← optionOffsetCandidate focus lhs rhs
    | throwError "no supported Option Nat offset initialized at zero"
  let args := candidate.call.getAppArgs
  let initial := args[candidate.position]!
  let motive ← withLocalDeclD `offset (mkConst ``Nat) fun offset => do
    let lhs := mkAppN candidate.call.getAppFn (args.set! candidate.position offset)
    mkForallFVars #[offset] (← mkEq lhs (← mapOffset offset candidate.output))
  let names ← rules.mapM fun rule => realizeGlobalConstNoOverloadWithInfo rule
  let names := names ++ #[``Option.map_none, ``Option.map_some, ``Bool.cond_eq_ite,
    ``Nat.succ_eq_add_one, ``Nat.add_assoc, ``Nat.add_comm, ``Nat.add_left_comm,
    ``Nat.add_zero, ``Nat.zero_add]
  let names := if splitResult then names else names ++ #[``Option.map_map, ``Function.comp_def]
  let lemmas ← names.mapM fun name => `(Parser.Tactic.simpLemma| $(mkIdent name):ident)
  let cleanup ← `(tactic| simp (config := { maxSteps := 512, failIfUnchanged := false }) only [$lemmas,*, *])
  let guarded ← `(tactic| try (split <;> $cleanup:tactic))
  let goals ← getUnsolvedGoals
  let witness ← mkFreshExprSyntheticOpaqueMVar motive
  for branch in ← witness.mvarId!.induction focus.fvarId! ``List.rec do
    let (_, branchGoal) ← branch.mvarId.intro1P
    setGoals [branchGoal]
    withOptions (fun opts => opts.setBool `linter.unusedSimpArgs false) do
      evalTactic cleanup
      unless (← getUnsolvedGoals).isEmpty do evalTactic guarded
      if splitResult && !(← getUnsolvedGoals).isEmpty then
        if let #[_, tail, _] := branch.fields then
          let result ← withMainContext (Term.exprToSyntax (candidate.output.replaceFVar focus tail))
          evalTactic (← `(tactic| all_goals (cases resultEq : $result <;> $cleanup:tactic)))
    if let remaining :: _ ← getUnsolvedGoals then
      throwTacticEx `equations_option_offset remaining "induction branch remains open"
  let identity ← mkFreshExprSyntheticOpaqueMVar (← mkEq (← mapOffset initial candidate.output) candidate.output)
  setGoals [identity.mvarId!]
  evalTactic (← `(tactic| simp only [Nat.zero_add, Option.map_id_apply']))
  let result ← mkEqTrans (← instantiateMVars (mkApp witness initial)) (← instantiateMVars identity)
  let result ← match candidate.unfoldProof with
    | some unfoldProof => mkEqTrans unfoldProof result
    | none => pure result
  let result ← if candidate.reversed then mkEqSymm result else pure result
  goal.assign result
  setGoals goals.tail
  logInfo m!"atp_option_offset: {if splitResult then "cases" else "fusion"}"

/-- Infer an offset invariant and compose the shifts on the optional result. -/
elab "equations_option_offset" focus:ident "[" rules:ident,* "]" : tactic =>
  solveOptionOffset focus.raw (rules.getElems.map (·.raw)) false

/-- Infer the same invariant and split the tail result into none and some. -/
elab "equations_option_offset_cases" focus:ident "[" rules:ident,* "]" : tactic =>
  solveOptionOffset focus.raw (rules.getElems.map (·.raw)) true

private structure ArrayPrefixCandidate where
  call : Expr
  output : Expr
  unfoldProof : Expr
  remaining : Nat
  buffer : Nat
  original : Option Nat
  reversed : Bool

private def arrayPrefixEvidence (head : Name) (arity remaining buffer : Nat)
    (original : Option Nat) : MetaM Bool := do
  let some equations ← getEqnsFor? head | return false
  let mut base := false
  let mut step := false
  for name in equations.toList.take 8 do
    let (projects, advances) ← forallTelescope (← getConstInfo name).type fun _ body => do
      let some (_, lhs, rhs) := body.eq? | return (false, false)
      unless lhs.isAppOfArity head arity do return (false, false)
      let args := lhs.getAppArgs
      let rest := args[remaining]!
      let out := args[buffer]!
      if rest.isAppOfArity ``List.nil 1 then
        let projects := if let some index := original then rhs == args[index]!
          else rhs.isAppOfArity ``Array.toList 2 && rhs.appArg! == out
        return (projects, false)
      unless rest.isAppOfArity ``List.cons 3 do return (false, false)
      let item := rest.appFn!.appArg!
      let tail := rest.appArg!
      let advances := (rhs.find? fun call => Id.run do
        unless call.isAppOfArity head arity do return false
        let updated := call.getAppArgs
        let push := updated[buffer]!
        return updated[remaining]! == tail &&
          push.isAppOfArity ``Array.push 3 && push.appFn!.appArg! == out && push.appArg! == item &&
          (original.all fun index => updated[index]! == args[index]!)
      ).isSome
      return (false, advances)
    base := base || projects
    step := step || advances
  return base && step

private def arrayPrefixCandidate (focus lhs rhs : Expr) : MetaM (Option ArrayPrefixCandidate) := do
  for (side, output, reversed) in [(lhs, rhs, false), (rhs, lhs, true)] do
    let .const wrapper _ := side.getAppFn | continue
    let some #[equation] ← getEqnsFor? wrapper | continue
    let some (call, unfoldProof) ← rewriteAt ⟨.lemma equation, false⟩ side [] | continue
    let .const head _ := call.getAppFn | continue
    let args := call.getAppArgs
    let inputs := (List.range args.size).filter fun i => args[i]! == focus
    unless inputs.length == 1 || inputs.length == 2 do continue
    for buffer in [:args.size] do
      let initial := args[buffer]!
      let type ← whnf (← inferType initial)
      unless type.isAppOfArity ``Array 1 do continue
      let nil ← mkAppOptM ``List.nil #[some type.appArg!]
      let emptyView ← mkAppM ``List.toArray #[nil]
      let empty ← mkAppOptM ``Array.empty #[some type.appArg!]
      unless ← withReducible (isDefEq initial emptyView <||> isDefEq initial empty) do continue
      for remaining in inputs do
        let original := inputs.find? (· != remaining)
        unless ← arrayPrefixEvidence head args.size remaining buffer original do continue
        return some { call, output, unfoldProof, remaining, buffer, original, reversed }
  return none

private def prefixAppend (left right : Expr) : MetaM Expr :=
  mkAppM ``HAppend.hAppend #[left, right]

private def advancePrefixShape (shape out item rest : Expr) : MetaM Expr := do
  let pushLaw ← mkAppOptM ``Array.toList_push #[none, some out, some item]
  let list ← mkAppM ``Array.toList #[out]
  let appendRest ← withLocalDeclD `prefixList (← inferType list) fun prefixList => do
    mkLambdaFVars #[prefixList] (← prefixAppend prefixList rest)
  let pushAppend ← mkCongrArg appendRest pushLaw
  let singleton ← mkAppM ``List.cons #[item, ← mkAppOptM ``List.nil #[some (← inferType item)]]
  let reassociate ← mkAppM ``List.append_assoc #[list, singleton, rest]
  let normalize ← mkEqTrans pushAppend reassociate
  mkEqTrans shape (← mkEqSymm normalize)

private def proveArrayPrefix (focus : Expr) (candidate : ArrayPrefixCandidate) (relate : Bool)
    (closeBranch : Option FVarId → TacticM Unit) : TacticM Expr := do
  let args := candidate.call.getAppArgs
  let initial := args[candidate.buffer]!
  let listType ← inferType focus
  withLocalDeclD `original listType fun original => withLocalDeclD `suffix listType fun suffix => do
    let args := match candidate.original with
      | some index => args.set! index original
      | none => args
    let args := args.set! candidate.remaining suffix
    let useShape := relate && candidate.original.isSome
    let motive ← withLocalDeclD `out (← inferType initial) fun out => do
      let view ← mkAppM ``Array.toList #[out]
      let call := mkAppN candidate.call.getAppFn (args.set! candidate.buffer out)
      let expected ← prefixAppend view (candidate.output.replaceFVar focus suffix)
      let equation ← mkEq call expected
      let body ← if useShape then
        mkArrow (← mkEq original (← prefixAppend view suffix)) equation
      else pure equation
      mkForallFVars #[out] body
    let witness ← mkFreshExprSyntheticOpaqueMVar motive
    for branch in ← witness.mvarId!.induction suffix.fvarId! ``List.rec do
      let (out, goal) ← branch.mvarId.intro1P
      let (shape, goal) ← if useShape then do
        let (id, goal) ← goal.intro1P
        pure (some (mkFVar id), goal)
      else pure (none, goal)
      let (step, goal) ← goal.withContext do
        let #[item, rest, ih] := branch.fields | return (none, goal)
        let pushed ← mkAppM ``Array.push #[mkFVar out, item]
        let step := mkApp ih pushed
        let step ← match shape with
          | some shape => pure (mkApp step (← advancePrefixShape shape (mkFVar out) item rest))
          | none => pure step
        let (step, goal) ← goal.note `step step
        return (some step, goal)
      setGoals [goal]
      closeBranch step
      unless (← getUnsolvedGoals).isEmpty do throwError "array-prefix induction branch remains open"
    let locals := (if candidate.original.isSome then #[original] else #[]).push suffix
    let proof ← mkLambdaFVars locals (← instantiateMVars witness)
    let inputs := ((if candidate.original.isSome then #[focus] else #[]).push focus).push initial
    let applied := mkAppN proof inputs
    let applied ← if useShape then pure (mkApp applied (← mkEqRefl focus)) else pure applied
    let result ← mkEqTrans candidate.unfoldProof applied
    if candidate.reversed then mkEqSymm result else pure result

private def solveArrayPrefix (focus : Syntax) (rules : Array Syntax) (relate : Bool) :
    TacticM Unit := withMainContext do
  let focus := mkFVar (← getFVarId focus)
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) ← matchEq? target | throwError "expected an equality goal"
  let some candidate ← arrayPrefixCandidate focus lhs rhs
    | throwError "no supported array-prefix wrapper"
  let names ← rules.mapM fun rule => realizeGlobalConstNoOverloadWithInfo rule
  let names := names ++ #[``Array.toList_push, ``List.cons_append, ``List.nil_append,
    ``List.append_nil, ``List.append_assoc, ``Bool.cond_eq_ite]
  let lemmas ← names.mapM fun name => `(Parser.Tactic.simpLemma| $(mkIdent name):ident)
  let cleanup ← `(tactic| simp (config := { maxSteps := 512, failIfUnchanged := false }) only [$lemmas,*, *])
  let guarded ← `(tactic| split <;> simp_all (config := { maxSteps := 512 }) only [$lemmas,*])
  let goals ← getUnsolvedGoals
  let proof ← proveArrayPrefix focus candidate relate fun step => do
    withOptions (fun opts => opts.setBool `linter.unusedSimpArgs false) do
      -- Apply the step before the shape equality rewrites the original argument of the recursive call.
      if let some step := step then
        withMainContext do
          let step := mkIdent (← step.getDecl).userName
          evalTactic (← `(tactic| simp (config := { maxSteps := 512, failIfUnchanged := false }) only
            [$lemmas,*, $step:ident]))
      unless (← getUnsolvedGoals).isEmpty do evalTactic cleanup
      unless (← getUnsolvedGoals).isEmpty do evalTactic guarded
  goal.assign proof
  setGoals goals.tail
  let invariant := if relate && candidate.original.isSome then "relational" else "view"
  logInfo m!"atp_array_prefix: {invariant}"

/-- Infer an array-to-list invariant and relate the original input to the buffer and suffix. -/
elab "equations_array_prefix" focus:ident "[" rules:ident,* "]" : tactic =>
  solveArrayPrefix focus.raw (rules.getElems.map (·.raw)) true

/-- Try the same array-to-list invariant without an input decomposition premise. -/
elab "equations_array_view" focus:ident "[" rules:ident,* "]" : tactic =>
  solveArrayPrefix focus.raw (rules.getElems.map (·.raw)) false

private def screenAccumulator (focus : Syntax) (rules : Array Syntax) (mode : ScreenMode)
    (fallback : Syntax) : TacticM Unit := do
  let work ← IO.mkRef ({} : ScreenWork)
  let saved ← Tactic.saveState
  try
    if (← observing? (solveAccumulator focus rules .hybrid (some (mode, work)))).isNone then
      saved.restore (restoreInfo := true)
      evalTactic fallback
  finally
    let w ← work.get
    logInfo m!"atp_accumulator_screen: {w.instances} {w.refuted} {w.capped} {w.inductionTrials}"
    if let .commutative := mode then logInfo m!"atp_accumulator_transported: {w.transported}"

/-- Screen candidate invariants, then run the supplied fallback on the original goal if needed. -/
elab "equations_accumulator_screened" focus:ident "[" rules:ident,* "]" " with" fallback:tacticSeq :
    tactic => screenAccumulator focus.raw (rules.getElems.map (·.raw)) .full fallback.raw

/-- Try a short screen at an off-identity seed before induction. -/
elab "equations_accumulator_screen_short" focus:ident "[" rules:ident,* "]" " with" fallback:tacticSeq :
    tactic => screenAccumulator focus.raw (rules.getElems.map (·.raw)) .short fallback.raw

/-- Prioritize constructor shapes from equations that erase or test the accumulator. -/
elab "equations_accumulator_screen_directed" focus:ident "[" rules:ident,* "]" " with"
    fallback:tacticSeq : tactic =>
  screenAccumulator focus.raw (rules.getElems.map (·.raw)) .directed fallback.raw

/-- Use one layer of helper equations when a guard can erase the accumulator. -/
elab "equations_accumulator_screen_helper" focus:ident "[" rules:ident,* "]" " with"
    fallback:tacticSeq : tactic =>
  screenAccumulator focus.raw (rules.getElems.map (·.raw)) .helper fallback.raw

/-- Reuse a kernel-checked Nat counterexample for the other accumulator orientation. -/
elab "equations_accumulator_screen_comm" focus:ident "[" rules:ident,* "]" " with"
    fallback:tacticSeq : tactic =>
  screenAccumulator focus.raw (rules.getElems.map (·.raw)) .commutative fallback.raw

private structure OriginalChecks where
  tested : Nat := 0
  reused : Nat := 0
  trueInputs : Array Expr := #[]

private def testOriginal (focus proposition input : Expr) (checks : IO.Ref OriginalChecks)
    (reuse : Bool) : MetaM (Option Expr) := do
  if reuse && (← checks.get).trueInputs.contains input then
    checks.modify fun s => { s with reused := s.reused + 1 }
    return none
  checks.modify fun s => { s with tested := s.tested + 1 }
  let result ← observing? do
    let negation := mkApp (mkConst ``Not) (proposition.replaceFVar focus input)
    let decision ← mkDecide negation
    let reduced ← whnf decision
    if reduced.isConstOf ``Bool.false then
      if reuse then checks.modify fun s => { s with trueInputs := s.trueInputs.push input }
      return none
    unless reduced.isConstOf ``Bool.true do return none
    let proof ← instantiateMVars (mkApp3 (mkConst ``of_decide_eq_true) negation decision.appArg!
      (← mkEqRefl (mkConst ``Bool.true)))
    return if ← checkGroundProof proof negation then some proof else none
  return result.getD none

private def checkOriginal (focus proposition input : Expr) (checks : IO.Ref OriginalChecks)
    (reuse : Bool) : MetaM (Option Expr) := do
  let result ← boundedProbe 16000 <| testOriginal focus proposition input checks reuse
  return result.getD none

private def reusedOriginalWitness (focus proposition : Expr) (candidate : AccumulatorCandidate)
    (work : IO.Ref ScreenWork) (checks : IO.Ref OriginalChecks) (reuse : Bool) (mode : ScreenMode) :
    MetaM (Option (Expr × Expr)) := do
  let (firstSide, secondSide) := accumulatorSides candidate
  let firstMotive ← accumulatorMotive candidate firstSide
  let (first, pending) ← probeFirstOrientation focus.fvarId! candidate mode work firstMotive
  if let some witness := first.witness then
    if let some proof ← checkOriginal focus proposition witness.input checks reuse then
      return some (witness.input, proof)
  let second ← match pending with
    | some result => pure result
    | none => do
      let motive ← accumulatorMotive candidate secondSide
      -- A transported witness would repeat the same original check.
      findCounterexample focus.fvarId! motive candidate mode work none
  let some witness := second.witness | return none
  if (first.witness.map (·.input)) == some witness.input then return none
  let proof ← checkOriginal focus proposition witness.input checks reuse
  return proof.map (witness.input, ·)

private inductive RefutationMode where
  | shallow
  | guided
  | staged
  | resumed
  | forwarding
  | depthTwo

private structure ShallowProgress where
  inputs : Option (Array Expr) := none
  next : Nat := 0

private def scanShallowOriginal (focus domain proposition : Expr) (checks : IO.Ref OriginalChecks)
    (cap stop : Nat) (reuse : Bool) (progress : Option (IO.Ref ShallowProgress)) :
    MetaM (Option (Expr × Expr)) := do
  let found ← boundedProbe cap do
    let saved ← match progress with
      | some ref => ref.get
      | none => pure ({} : ShallowProgress)
    let inputs ← match saved.inputs with
      | some inputs => pure inputs
      | none => do
        let inputs ← shallowSamples domain
        if let some ref := progress then ref.set { saved with inputs := some inputs }
        pure inputs
    for index in [saved.next:min stop inputs.size] do
      if let some ref := progress then
        Core.checkMaxHeartbeats "shallow refutation"
        ref.modify fun state => { state with next := index + 1 }
      let input := inputs[index]!
      if let some proof ← testOriginal focus proposition input checks reuse then
        return some (input, proof)
    return none
  return found.getD none

private def resumeShallowOriginal (focus domain proposition : Expr) (checks : IO.Ref OriginalChecks)
    (progress : IO.Ref ShallowProgress) : TacticM (Option (Expr × Expr)) := do
  let before := (← checks.get).tested
  let start ← IO.getNumHeartbeats
  let witness ← scanShallowOriginal focus domain proposition checks 12000 4 true (some progress)
  let tested := (← checks.get).tested - before
  let spent := (← IO.getNumHeartbeats) - start
  logInfo m!"atp_refutation_tail_work: {tested} {spent}"
  return witness

-- Fill direct recursive fields with nonnullary shallow values. Alternate
-- field choices by position to offer mixed values before repeating a shape.
private def depthTwoSamples (type : Expr) (shallow : Array Expr) : MetaM (Array Expr) := do
  let type ← whnf type
  if type.isConstOf ``Nat then return #[]
  let ctors ← constructorHeads type
  let nullary := ctors.filterMap fun (ctor, fields) => if fields == 0 then some ctor else none
  let children := (shallow.filter fun term => !nullary.contains term).extract 0 2
  if children.isEmpty then return #[]
  let mut groups := #[]
  for (ctor, arity) in ctors do
    if arity == 0 || arity > 6 then continue
    let samples ← forallTelescope (← inferType ctor) fun fields _ => do
      let types ← fields.mapM fun field => do whnf (← inferType field)
      unless types.contains type do return #[]
      let pools ← types.mapM fun field => do
        if field == type then return children
        if field.isConstOf ``Nat then return #[mkNatLit 0, mkNatLit 1]
        return ((← constructorHeads field).filterMap fun (ctor, count) =>
          if count == 0 then some ctor else none).toArray
      if pools.any Array.isEmpty then return #[]
      return (#[0, 1]).map fun variant =>
        mkAppN ctor (pools.mapIdx fun index pool => pool[(variant + index) % pool.size]!)
    groups := groups.push samples
  let mut inputs := #[]
  for variant in [:2] do
    for group in groups do
      let some input := group[variant]? | continue
      unless shallow.contains input || inputs.contains input do
        inputs := inputs.push input
      if inputs.size == 4 then return inputs
  return inputs

private def probeDepthTwo (focus domain proposition : Expr) (checks : IO.Ref OriginalChecks)
    (progress : IO.Ref ShallowProgress) : TacticM (Option (Expr × Expr)) := do
  let before := (← checks.get).tested
  let start ← IO.getNumHeartbeats
  let result ← boundedProbe 18000 do
    let shallow ← match (← progress.get).inputs with
      | some inputs => pure inputs
      | none => shallowSamples domain
    for input in ← depthTwoSamples domain shallow do
      Core.checkMaxHeartbeats "depth-two refutation"
      if let some proof ← testOriginal focus proposition input checks true then
        return some (input, proof)
    return none
  let tested := (← checks.get).tested - before
  let spent := (← IO.getNumHeartbeats) - start
  logInfo m!"atp_refutation_depth_work: {tested} {spent}"
  return result.getD none

private def refuteAccumulator (mode : RefutationMode) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let .forallE _ claim result _ ← whnf target
    | throwError "expected a negated universal statement"
  unless result.isConstOf ``False && !claim.hasFVar && !claim.hasMVar do
    throwError "expected a closed universal statement under negation"
  let .forallE name domain body _ ← whnf claim
    | throwError "expected a universal equality with one input"
  let work ← IO.mkRef ({} : ScreenWork)
  let checks ← IO.mkRef ({} : OriginalChecks)
  let progress ← match mode with
    | .resumed | .forwarding | .depthTwo => some <$> IO.mkRef ({} : ShallowProgress)
    | _ => pure none
  try
    let (input, proof) ← withLocalDeclD name domain fun focus => do
      let proposition := body.instantiate1 focus
      let some (_, lhs, rhs) ← matchEq? proposition
        | throwError "expected a universal equality with one input"
      let shallow ← match mode with
        | .guided => pure none
        | .shallow => scanShallowOriginal focus domain proposition checks 48000 4 false none
        | .staged | .resumed | .forwarding | .depthTwo =>
          scanShallowOriginal focus domain proposition checks 18000 2 true progress
      if let some witness := shallow then
        logInfo "atp_accumulator_refute_route: shallow"
        return witness
      if let .shallow := mode then
        throwError "no checked counterexample to the original statement"
      let reuse := match mode with
        | .staged | .resumed | .forwarding | .depthTwo => true
        | _ => false
      let guided : MetaM (Option (Expr × Expr)) := do
        let some candidate ← accumulatorCandidate focus.fvarId! lhs rhs
          | throwError "no supported accumulator"
        let screen := match mode with
          | .forwarding | .depthTwo => ScreenMode.forwarding
          | _ => ScreenMode.commutative
        reusedOriginalWitness focus proposition candidate work checks reuse screen
      let witness ← if progress.isSome then do
        let attempt ← observing? guided
        pure (attempt.getD none)
      else guided
      if let some witness := witness then
        logInfo "atp_accumulator_refute_route: guided"
        return witness
      if let some ref := progress then
        if let some witness ← resumeShallowOriginal focus domain proposition checks ref then
          logInfo "atp_accumulator_refute_route: shallow-resumed"
          return witness
        if let .depthTwo := mode then
          if let some witness ← probeDepthTwo focus domain proposition checks ref then
            logInfo "atp_accumulator_refute_route: depth-two"
            return witness
      throwError "no checked counterexample to the original statement"
    let refutation ← withLocalDeclD `h claim fun h =>
      mkLambdaFVars #[h] (mkApp proof (mkApp h input))
    unless ← checkGroundProof refutation target do throwError "the refutation did not check"
    goal.assign refutation
    replaceMainGoal []
    let shown := (← ppExpr input).pretty
    logInfo m!"atp_search_witness {(toJson #[shown]).compress}"
  finally
    let original ← checks.get
    logInfo m!"atp_accumulator_refute: {(← work.get).instances} {original.tested}"
    match mode with
    | .staged | .resumed | .forwarding | .depthTwo =>
      logInfo m!"atp_original_probe_reused: {original.reused}"
    | _ => pure ()

/-- Recheck a screened input against the original equality and prove its universal negation. -/
elab "equations_refute_accumulator" : tactic => refuteAccumulator .guided

/-- Check the original equality directly at the shallow constructor samples. -/
elab "equations_refute_shallow" : tactic => refuteAccumulator .shallow

/-- Try a short direct probe before invariant screening, sharing completed ground checks. -/
elab "equations_refute_accumulator_staged" : tactic => refuteAccumulator .staged

/-- Resume the untried shallow inputs under a separate cap if guided search leaves the goal open. -/
elab "equations_refute_accumulator_resumed" : tactic => refuteAccumulator .resumed

/-- Use one forwarding equation to expose a guard's constructor patterns. -/
elab "equations_refute_accumulator_forwarding" : tactic => refuteAccumulator .forwarding

/-- Check a bounded set of depth-two constructor inputs after the forwarding schedule. -/
elab "equations_refute_accumulator_depth_two" : tactic => refuteAccumulator .depthTwo

end ATPResearch.Equations
