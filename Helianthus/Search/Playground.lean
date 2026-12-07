import Lean
import Lean.Meta.Tactic.LibrarySearch
import Lean.Util.CollectAxioms

open Lean Meta Elab Tactic

namespace Helianthus.Playground

open Lean.Elab.Command in
elab "#atp_prepare_prop " input:str : command => do
  let proposition : TSyntax `term ← match Parser.runParserCategory (← getEnv) `term input.getString with
    | .ok parsed => pure ⟨parsed⟩
    | .error message => throwError message
  elabCommand (← `(command| example : Prop := $proposition))

private partial def findWitness (claim : Expr) (arguments : Array Expr) (largest : Nat)
    (remaining : IO.Ref Nat) : MetaM (Option (Expr × Array Expr)) := do
  if (← remaining.get) == 0 then return none
  let proposition ← whnf (← inferType claim)
  if let .forallE _ domain _ _ := proposition then
    let domain ← whnf domain
    let isNat := domain.isConstOf `Nat
    let isBool := domain.isConstOf `Bool
    if isNat || isBool then
      for index in [:if isNat then largest + 1 else 2] do
        if (← remaining.get) == 0 then return none
        let value := if isNat then mkNatLit index else
          mkConst (if index == 0 then `Bool.false else `Bool.true)
        if let some witness ← findWitness (mkApp claim value) (arguments.push value) largest remaining then
          return some witness
      return none
  if arguments.isEmpty || proposition.hasFVar || proposition.hasMVar then return none
  remaining.modify (· - 1)
  let some contradiction ← observing? (do
    let negation := mkApp (mkConst `Not) proposition
    let decision ← mkDecide negation
    unless ← isDefEq decision (mkConst `Bool.true) do
      throwError "the ground instance did not refute the claim"
    mkDecideProof negation) | return none
  return some (mkApp contradiction claim, arguments)

/-- Search a bounded set of ground Nat and Bool instantiations of a universal claim. -/
elab "atp_counterexample " largest:num : tactic => withMainContext do
  let goal ← getMainGoal
  let (claim, contradiction) ← goal.intro1P
  contradiction.withContext do
    unless (← whnf (← contradiction.getType)).isConstOf `False do
      throwError "expected the negation of a universal claim"
    let remaining ← IO.mkRef 256
    let some (proof, arguments) ← findWitness (mkFVar claim) #[] largest.getNat remaining
      | throwError "no counterexample found within the witness bounds"
    contradiction.assign proof
    let shown ← arguments.mapM fun argument => do return (← ppExpr argument).pretty
    logInfo m!"atp_search_witness {(toJson shown).compress}"
  replaceMainGoal []

-- Compare only rigid syntax. Bound variables in the theorem can be instantiated.
private def compatibleConclusion (fuel : Nat) (pattern target : Expr) : Bool :=
  match fuel with
  | 0 => true
  | n + 1 =>
    match pattern.consumeMData, target.consumeMData with
    | .bvar _, _ => true
    | .app f a, .app g b =>
      compatibleConclusion n f g &&
        -- The elaborator can name proofs nested in the instance for the same numeral.
        ((f.isAppOfArity ``OfNat.ofNat 2 && g.isAppOfArity ``OfNat.ofNat 2) ||
          compatibleConclusion n a b)
    | .lam _ a b _, .lam _ c d _ | .forallE _ a b _, .forallE _ c d _ =>
      compatibleConclusion n a c && compatibleConclusion n b d
    | .const a _, .const b _ => a == b
    | .lit a, .lit b => a == b
    | .sort _, .sort _ => true
    | _, _ => false

private def tryLookup (info : ConstantInfo) (attempt : ConstantInfo → MetaM Unit) :
    MetaM Bool := do
  return (← observing? do
    attempt info
    unless (← collectAxioms info.name).all (fun name =>
        name == ``propext || name == ``Classical.choice || name == ``Quot.sound) do
      throwError "the theorem uses an unauthorized axiom").isSome

/-- Scan imported theorem conclusions on demand, retaining at most `limit` ranked candidates. -/
private def scanLookup (limit : Nat) (candidate : ConstantInfo → Bool)
    (attempt : ConstantInfo → MetaM Unit)
    (rank : Option (ConstantInfo → Nat) := none) : MetaM Unit := do
  let modules := (← getEnv).header.moduleData
  let mut visited := 0
  let mut tried := 0
  let mut shortlist : Array (Nat × ConstantInfo) := #[]
  for index in [:modules.size] do
    if visited == 500_000 then break
    -- Later modules include the requested library modules and their recent dependencies.
    for info in modules[modules.size - 1 - index]!.constants do
      if visited == 500_000 then break
      if tried == limit then throwError "direct lookup candidate budget exhausted"
      visited := visited + 1
      if visited % 256 == 0 then Core.checkMaxHeartbeats "direct library lookup"
      -- Lean can export a proved theorem with only its axiom-shaped signature.
      unless info.isTheorem || info.isAxiom do continue
      if info.name.isInternalDetail || !candidate info then continue
      if let some score := rank then
        let rating := score info
        if shortlist.size < limit || rating > shortlist.back!.1 then
          let position := (shortlist.findIdx? (fun entry => rating > entry.1)).getD shortlist.size
          shortlist := shortlist.insertIdxIfInBounds position (rating, info)
          if shortlist.size > limit then shortlist := shortlist.pop
      else
        tried := tried + 1
        if ← tryLookup info attempt then return
  for (_, info) in shortlist do
    if ← tryLookup info attempt then return
  if visited == 500_000 || shortlist.size == limit then
    throwError "direct lookup candidate budget exhausted"
  throwError "no directly matching theorem closed this goal"

private def directLookup (goal : MVarId) : MetaM Unit := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  scanLookup 128 (fun info => compatibleConclusion 12 info.type.getForallBody target) fun info => do
    let [] ← goal.apply (← mkConstWithFreshMVarLevels info.name)
      | throwError "the theorem left premises open"

-- Mathlib's weakening theorem is optional in the imported environment.
private def tryStrictOrder (goal : MVarId) (target : Expr) : MetaM Bool := do
  unless target.isAppOfArity ``LE.le 4 do return false
  let mut tried := 0
  for hyp in ← getLocalHyps do
    let type ← instantiateMVars (← inferType hyp)
    unless type.isAppOfArity ``LT.lt 4 do continue
    if tried == 16 then break
    tried := tried + 1
    if (← observing? do
      let proof ← mkAppM (Name.mkSimple "le_of_lt") #[hyp]
      unless ← isDefEq (← inferType proof) target do
        throwError "strict hypothesis does not imply the requested weak inequality"
      goal.assign proof).isSome then return true
  return false

private def solveLibraryPremise (goal : MVarId) (weakenOrder : Bool) : MetaM Unit := goal.withContext do
  if (← observing? goal.assumption).isSome then return
  if (← observing? goal.refl).isSome then return
  let target ← instantiateMVars (← goal.getType)
  if weakenOrder then
    if ← tryStrictOrder goal target then return
  unless target.hasFVar || target.hasMVar do
    if (← observing? do
      let proof ← withTransparency .all (mkDecideProof target)
      check proof
      goal.assign proof).isSome then return
  let some contradiction ← goal.falseOrByContra | return
  contradiction.withContext do
    Elab.Tactic.Omega.omega (← getLocalHyps).toList contradiction

-- Count matching rigid heads along application paths, ignoring wildcard leaves.
private def operandAgreement (fuel : Nat) (pattern target : Expr) : Nat :=
  match fuel with
  | 0 => 0
  | n + 1 =>
    match pattern.getAppFn.constName?, target.getAppFn.constName? with
    | some left, some right =>
      if left == right then
        1 + ((pattern.getAppArgs.zip target.getAppArgs).foldl
          (fun total (a, b) => total + operandAgreement n a b) 0)
      else 0
    | _, _ => 0

private def hasSupportedBinder (locals : Array Expr) : Expr → Bool
  | .forallE _ domain body _ =>
    locals.any (fun localType =>
      !domain.isBVar && domain.getAppFn.constName? == localType.getAppFn.constName? &&
        compatibleConclusion 10 domain localType) || hasSupportedBinder locals body
  | _ => false

/-- Use a shallow rigid filter and close the premises of one imported bridge. -/
private def premiseLookup (goal : MVarId) (rankEqualities weakenOrder : Bool) : MetaM Unit := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let matchesGoal (pattern : Expr) : Bool :=
    pattern.getAppFn.constName? == target.getAppFn.constName? &&
      pattern.getAppFn.isConst && compatibleConclusion 3 pattern target
  let directions (conclusion : Expr) : List (Option Name) :=
    if matchesGoal conclusion then [none]
    else if conclusion.isAppOfArity ``Iff 2 then
      (if matchesGoal conclusion.appFn!.appArg! then [some ``Iff.mpr] else []) ++
      (if matchesGoal conclusion.appArg! then [some ``Iff.mp] else [])
    else []
  let rank ← if rankEqualities && target.isAppOfArity ``Eq 3 then do
    let mut locals := #[]
    for hyp in ← getLocalHyps do
      let type ← inferType hyp
      if ← isProp type then locals := locals.push type
    let score (conclusion : Expr) : Nat :=
      if conclusion.isAppOfArity ``Eq 3 then
        operandAgreement 3 conclusion.appFn!.appArg! target.appFn!.appArg! +
          operandAgreement 3 conclusion.appArg! target.appArg!
      else 0
    let rank (info : ConstantInfo) : Nat :=
      let conclusion := info.type.getForallBody
      let structureScore := if conclusion.isAppOfArity ``Iff 2 then
        max (score conclusion.appFn!.appArg!) (score conclusion.appArg!)
      else score conclusion
      2 * structureScore + if hasSupportedBinder locals info.type then 1 else 0
    pure (some rank)
  else pure none
  let attempt (info : ConstantInfo) : MetaM Unit := do
    for direction in directions info.type.getForallBody do
      if (← observing? do
        let lemma ← mkConstWithFreshMVarLevels info.name
        let bridge ← match direction with
          | none => pure lemma
          | some projection =>
            forallTelescope (← inferType lemma) fun args _ => do
              mkLambdaFVars args (← mkAppM projection #[mkAppN lemma args])
        let premises ← goal.apply bridge
        unless premises.length ≤ 2 do throwError "too many library premises"
        for premise in premises do
          solveLibraryPremise premise weakenOrder
        let proof ← instantiateMVars (mkMVar goal)
        unless !proof.hasMVar && !proof.hasSorry do throwError "incomplete library bridge").isSome then
        logInfo m!"atp_library_bridge {info.name}"
        return
    throwError "library premises remained open"
  scanLookup 64 (fun info => !(directions info.type.getForallBody).isEmpty) attempt rank

private def runPremiseLookup (rankEqualities weakenOrder : Bool) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let target ← withReducible (whnf (← goal.getType))
  let mut body ← goal.change target
  for _ in [:8] do
    unless (← instantiateMVars (← body.getType)).isForall do break
    let (_, next) ← body.intro1P
    body := next
  let weakenOrder := weakenOrder && (← getEnv).contains (Name.mkSimple "le_of_lt")
  premiseLookup body rankEqualities weakenOrder
  replaceMainGoal []

/-- Try one imported theorem and a small portfolio on its premises. -/
elab "atp_library_premises" : tactic => runPremiseLookup false false

/-- Experimental operand-ranked equality premise search. -/
elab "atp_library_premises_ranked" : tactic => runPremiseLookup true false

/-- Experimental ranked premise search with one-step weakening of local order hypotheses. -/
elab "atp_library_premises_ranked_order" : tactic => runPremiseLookup true true

private def libraryDisjunct (goal : MVarId) : MetaM Unit := do
  unless (← LibrarySearch.librarySearch goal).isNone do
    throwError "no imported theorem closed this disjunct"

private def lookupDisjunct (solve : MVarId → MetaM Unit) (goal : MVarId) (rule : Name) : MetaM Bool := do
  let context ← readThe Core.Context
  let start ← IO.getNumHeartbeats
  let cap := 25_000 * 1000
  let limit := if context.maxHeartbeats == 0 then cap else
    min cap ((context.maxHeartbeats - (start - context.initHeartbeats)) / 4)
  if limit == 0 then return false
  let saved ← saveState
  let found ← tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with initHeartbeats := start, maxHeartbeats := limit }) do
      let result ← observing? do
        let [branch] ← goal.apply (mkConst rule)
          | throwError "expected one disjunct goal"
        let (_, branch) ← branch.intros
        solve branch
        let proof ← instantiateMVars (mkMVar goal)
        unless !proof.hasMVar && !proof.hasSorry do
          throwError "incomplete disjunction proof"
      return result.isSome && (← IO.getNumHeartbeats) - start ≤ limit)
    (fun error => if error.isMaxHeartbeat || error.isMaxRecDepth then pure false else throw error)
  unless found do saved.restore
  return found

private def disjunctionTarget (goal : MVarId) : MetaM (MVarId × Bool) := do
  let (_, goal) ← goal.intros
  goal.withContext do
    return (goal, (← whnf (← goal.getType)).isAppOfArity ``Or 2)

private def disjunctionLookup (solve : MVarId → MetaM Unit) : TacticM Unit := withMainContext do
  let (goal, isDisjunction) ← disjunctionTarget (← getMainGoal)
  goal.withContext do
    unless isDisjunction do throwError "expected a disjunction"
    for rule in [``Or.inl, ``Or.inr] do
      if ← lookupDisjunct solve goal rule then
        replaceMainGoal []
        return
    throwError "bounded library lookup did not close either disjunct"

/-- Try imported theorem lookup on each side of an outer disjunction. -/
elab "atp_disjunction_library" : tactic => disjunctionLookup libraryDisjunct

/-- Try direct application of an imported theorem on each side of an outer disjunction. -/
elab "atp_disjunction_direct" : tactic => disjunctionLookup directLookup

private def solveByLibrary (goal : MVarId) (fuel : Nat) : MetaM Unit := goal.withContext do
  let fuel + 1 := fuel | throwError "library connective depth limit"
  let target ← instantiateMVars (← goal.getType)
  let exposed ← withReducible (whnf target)
  let goal ← if exposed == target then pure goal else goal.change exposed
  goal.withContext do
    if exposed.isForall then
      let (_, body) ← goal.intro1P
      solveByLibrary body fuel
      return
    if exposed.isAppOfArity ``And 2 || exposed.isAppOfArity ``Iff 2 then
      let rule := if exposed.isAppOfArity ``And 2 then ``And.intro else ``Iff.intro
      if (← observing? do
        for branch in ← goal.applyConst rule do
          solveByLibrary branch fuel).isSome then return
    if exposed.isAppOfArity ``Or 2 then
      for rule in [``Or.inl, ``Or.inr] do
        if ← lookupDisjunct (fun branch => solveByLibrary branch fuel) goal rule then return
    if (← observing? goal.assumption).isSome then return
    if (← observing? goal.refl).isSome then return
    if exposed.isConstOf ``True then
      goal.assign (mkConst ``True.intro)
      return
    directLookup goal

/-- Reuse imported theorems on standalone or structurally decomposed goals. -/
elab "atp_library_direct" : tactic => withMainContext do
  let goal ← getMainGoal
  solveByLibrary goal 8
  let proof ← instantiateMVars (mkMVar goal)
  unless !proof.hasMVar && !proof.hasSorry do
    throwError "incomplete library proof"
  replaceMainGoal []

/-- Preserve open conjuncts as obligations after trying direct lookup on each side. -/
elab "atp_library_conjuncts" : tactic => withMainContext do
  let (_, goal) ← (← getMainGoal).intros
  goal.withContext do
    unless (← whnf (← goal.getType)).isAppOfArity ``And 2 do
      throwError "expected a conjunction"
    let branches ← goal.applyConst ``And.intro
    let remaining ← branches.filterM fun branch => do
      return (← observing? (solveByLibrary branch 6)).isNone
    unless remaining.length < branches.length do throwError "no conjunct closed"
    replaceMainGoal remaining

/-- Report a tactic only after it closes every goal in the attempt. -/
elab "atp_attempt " solver:str " => " body:tacticSeq : tactic => do
  evalTactic body
  unless (← getUnsolvedGoals).isEmpty do throwError "the tactic left open goals"
  logInfo m!"atp_search_found {solver.getString}"

private def probeLookupShape : TacticM Unit := do
  let context ← readThe Core.Context
  let start ← IO.getNumHeartbeats
  let cap := 1_000 * 1000
  let limit := if context.maxHeartbeats == 0 then cap else
    min cap (context.maxHeartbeats - (start - context.initHeartbeats))
  if limit == 0 then return
  let result ← tryCatchRuntimeEx
    (withoutModifyingState <| observing? <|
      withTheReader Core.Context (fun c => { c with initHeartbeats := start, maxHeartbeats := limit }) do
        let (_, isDisjunction) ← disjunctionTarget (← getMainGoal)
        pure isDisjunction)
    (fun error => if error.isMaxHeartbeat || error.isMaxRecDepth then pure none else throw error)
  if let some isDisjunction := result then
    if (← IO.getNumHeartbeats) - start ≤ limit then
      logInfo m!"atp_lookup_shape: {if isDisjunction then "disjunction" else "other"}"

elab "atp_try_search " surface:("surface ")? probe:("probe_lookup ")? body:tacticSeq : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← goal.getType
  let exposed ← if surface.isSome then withReducible (whnf target) else whnf target
  if target != exposed then
    replaceMainGoal [← goal.change exposed]
  if (← observing? (evalTactic body)).isNone then
    if probe.isSome then probeLookupShape
    throwError "atp_search_exhausted"

end Helianthus.Playground
