import Lean.Elab.Tactic
import Lean.Meta.RecExt
import Lean.Util.ForEachExpr

open Lean Meta Elab Tactic

namespace ATPResearch.Induction

private inductive Strategy where
  | fixed
  | all
  | guided (abstractTerms : Bool)
  | equations

private structure Call where
  head : Name
  args : Array Expr

private structure Residual where
  target : Expr
  fields : Array Expr

private structure Changes where
  parameters : Array FVarId := #[]
  compound : Option Expr := none

private def calls (type : Expr) : Array Call := runST fun s => do
  let result : ST.Ref s (Array Call) ← ST.mkRef #[]
  type.forEach (ω := s) fun term => do
    if term.isApp then
      if let .const head _ := term.getAppFn then
        result.modify (·.push { head, args := term.getAppArgs })
  result.get

private def candidates (target : Expr) (focus : FVarId) : MetaM (Array FVarId) := do
  let focusDependents ← collectForwardDeps #[mkFVar focus] false
  let mut result := #[]
  for decl in ← getLCtx do
    if !decl.isImplementationDetail && !decl.isLet && target.containsFVar decl.fvarId &&
        !focusDependents.contains decl.toExpr then
      let type ← whnf decl.type
      unless type.isSort || (← isProp type) do
        result := result.push decl.fvarId
  -- Reverting a dependency of the major premise would remove the induction variable.
  if !(← collectForwardDeps (result.map mkFVar) false).contains (mkFVar focus) then
    return result
  result.filterM fun parameter => do
    return !(← collectForwardDeps #[mkFVar parameter] false).contains (mkFVar focus)

private def recordChange (changes : Changes) (before : Expr) (focus : FVarId)
    (parameters : Array FVarId) (abstractTerms : Bool) : Changes :=
  if before.isFVar && parameters.contains before.fvarId! then
    if changes.parameters.contains before.fvarId! then changes
    else { changes with parameters := changes.parameters.push before.fvarId! }
  else if abstractTerms && changes.compound.isNone && before.isApp && !before.hasLooseBVars &&
      !before.hasMVar && !before.containsFVar focus && parameters.any before.containsFVar then
    { changes with compound := some before }
  else
    changes

/-- Follow argument positions in stuck calls whose original call used the induction variable. -/
private def suggested (target : Expr) (focus : FVarId) (parameters : Array FVarId)
    (residuals : Array Residual) (abstractTerms : Bool) : Changes := Id.run do
  let residualCalls := residuals.flatMap fun residual =>
    (calls residual.target).map fun call => (call, residual.fields)
  let mut changes : Changes := {}
  for original in calls target do
    for focusPos in [:original.args.size] do
      if original.args[focusPos]! != mkFVar focus then
        continue
      for (stuck, fields) in residualCalls do
        if stuck.head != original.head || stuck.args.size != original.args.size ||
            !fields.contains stuck.args[focusPos]! then
          continue
        for i in [:original.args.size] do
          let before := original.args[i]!
          if stuck.args[i]! != before then
            changes := recordChange changes before focus parameters abstractTerms
  return { changes with parameters := parameters.filter changes.parameters.contains }

private structure EquationPosition where
  arity : Nat
  major : Nat
  changed : Option Nat := none

private def equationUpdates (head : Name) : MetaM (Array EquationPosition) := do
  unless ← isRecursiveDefinition head do
    return #[]
  let some equations ← getEqnsFor? head | return #[]
  let mut updates := #[]
  for equation in equations do
    let positions ← forallTelescope (← getConstInfo equation).type fun _ body => do
      let some (_, lhs, rhs) := body.eq? | return #[]
      unless lhs.getAppFn.isConstOf head do
        return #[]
      let args := lhs.getAppArgs
      let mut found : Array EquationPosition := #[]
      for recur in calls rhs do
        if recur.head != head || recur.args.size != args.size then continue
        for major in [:args.size] do
          let smaller := recur.args[major]!
          unless smaller.isFVar && args[major]!.getAppArgs.contains smaller do continue
          found := found.push { arity := args.size, major }
          for other in [:args.size] do
            if major != other && args[other]!.isFVar && args[other]! != recur.args[other]! then
              found := found.push { arity := args.size, major, changed := some other }
      return found
    updates := updates ++ positions
  return updates

/-- Predict likely motive changes from direct self-recursive calls in equation theorems. -/
private def equationSuggestions (target : Expr) (focus : FVarId)
    (parameters : Array FVarId) : MetaM Changes := do
  let mut cache : Std.HashMap Name (Array EquationPosition) := {}
  let mut changes : Changes := {}
  for original in calls target do
    unless original.args.contains (mkFVar focus) do continue
    let positions ← match cache[original.head]? with
      | some positions => pure positions
      | none => equationUpdates original.head
    cache := cache.insert original.head positions
    for position in positions do
      if let some other := position.changed then
        if position.arity == original.args.size && original.args[position.major]! == mkFVar focus then
          changes := recordChange changes original.args[other]! focus parameters true
  return { changes with parameters := parameters.filter changes.parameters.contains }

private def trial (goal : MVarId) (focus : FVarId) (recursor : Name)
    (parameters : Array FVarId) (cleanup : Syntax) : TacticM (Array Residual) := do
  let (_, goal) ← goal.revert parameters
  let branches ← goal.induction focus recursor
  let mut remaining := #[]
  for branch in branches do
    if ← branch.mvarId.isAssigned then
      continue
    setGoals [branch.mvarId]
    evalTactic (← `(tactic| intros))
    evalTactic cleanup
    remaining := remaining ++ (← getUnsolvedGoals).toArray.map (·, branch.fields)
  remaining.filterMapM fun (g, fields) => do
    if ← g.isAssigned then
      return none
    return some {
        target := ← instantiateMVars (← g.getType)
        fields
    }

private def abstractTrial (goal : MVarId) (focus : FVarId) (recursor : Name)
    (parameters : Array FVarId) (expr : Expr) (cleanup : Syntax) :
    TacticM (Array FVarId × Array Residual) := do
  let (fresh, expanded) ← goal.generalize #[{ expr }]
  let generalized := parameters ++ fresh
  let remaining ← trial expanded focus recursor generalized cleanup
  return (generalized, remaining)

private def solve (strategy : Strategy) (focus : FVarId) (cleanup : Syntax) : TacticM Unit :=
    withMainContext do
  let goals ← getUnsolvedGoals
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let focusType ← whnf (← focus.getDecl).type
  let recursor ← match focusType.getAppFn with
    | .const `Nat _ => pure `Nat.rec
    | .const `List _ => pure `List.rec
    | _ => throwError "expected a Nat or List induction variable"
  let parameters ← candidates target focus
  let initial ← match strategy with
    | .guided abstractTerms => do pure <| some ((← Tactic.saveState), abstractTerms)
    | .equations => do pure <| some ((← Tactic.saveState), true)
    | _ => pure none
  let mut equationAttempts : Nat := 0
  if let .equations := strategy then
    if let some (saved, _) := initial then
      let changes := (← observing? (equationSuggestions target focus parameters)).getD {}
      if changes.compound.isSome || !changes.parameters.isEmpty then
        equationAttempts := 1
        let result ← observing? do
          if let some expr := changes.compound then
            abstractTrial goal focus recursor changes.parameters expr cleanup
          else
            return (changes.parameters, ← trial goal focus recursor changes.parameters cleanup)
        if let some (chosen, remaining) := result then
          if remaining.isEmpty then
            let abstracted : Nat := if changes.compound.isSome then 1 else 0
            logInfo m!"atp_induction_work: 1 {parameters.size} {changes.parameters.size} {chosen.size} {abstracted} 1"
            setGoals (goals.drop 1)
            return
        saved.restore
  let mut attempts : Nat := 1
  let mut chosen := match strategy with
    | .all => parameters
    | _ => #[]
  let mut hints := #[]
  let mut abstracted : Nat := 0
  let mut residuals ← trial goal focus recursor chosen cleanup
  if let some (initial, abstractTerms) := initial then
    if !residuals.isEmpty then
      let changes := suggested target focus parameters residuals abstractTerms
      hints := changes.parameters
      if !hints.isEmpty then
        initial.restore
        chosen := hints
        attempts := attempts + 1
        residuals ← trial goal focus recursor chosen cleanup
      let triedAll := chosen == parameters
      if !residuals.isEmpty then
        if let some expr := changes.compound then
          initial.restore
          attempts := attempts + 1
          let result ← observing? <| abstractTrial goal focus recursor hints expr cleanup
          if let some (generalized, remaining) := result then
            chosen := generalized
            residuals := remaining
            abstracted := 1
      if !residuals.isEmpty && !triedAll then
        initial.restore
        chosen := parameters
        abstracted := 0
        attempts := attempts + 1
        residuals ← trial goal focus recursor chosen cleanup
  logInfo m!"atp_induction_work: {attempts + equationAttempts} {parameters.size} {hints.size} {chosen.size} {abstracted} {equationAttempts}"
  unless residuals.isEmpty do
    throwError "induction left {residuals.size} unsolved goals"
  setGoals (goals.drop 1)

/-- Structural induction with frozen parameters. -/
elab "induct_fixed " focus:ident " with " cleanup:tacticSeq : tactic =>
  do solve .fixed (← getFVarId focus) cleanup

/-- Structural induction generalizing all eligible parameters. -/
elab "induct_all " focus:ident " with " cleanup:tacticSeq : tactic =>
  do solve .all (← getFVarId focus) cleanup

/-- Retry induction using parameter changes detected in residual goals. -/
elab "induct_guided " focus:ident " with " cleanup:tacticSeq : tactic =>
  do solve (.guided false) (← getFVarId focus) cleanup

/-- Also try abstracting one compound argument that changes in a stuck recursive call. -/
elab "induct_abstract " focus:ident " with " cleanup:tacticSeq : tactic =>
  do solve (.guided true) (← getFVarId focus) cleanup

/-- Try a motive predicted from recursion equations before probing residual goals. -/
elab "induct_equations " focus:ident " with " cleanup:tacticSeq : tactic =>
  do solve .equations (← getFVarId focus) cleanup

private structure FocusCandidate where
  id : FVarId
  index : Nat
  heads : Array Name
  wrappers : Array Name

private structure ForwardingCall where
  arity : Nat
  head : Name
  argumentPositions : Array Nat

/-- Recognize one direct call that only passes through the wrapper's parameters. -/
private def forwardingCall? (name : Name) : MetaM (Option ForwardingCall) := do
  let .defnInfo definition ← getConstInfo name | return none
  lambdaTelescope definition.value fun parameters body => do
    let body := body.consumeMData
    let .const head _ := body.getAppFn | return none
    if head == name || !(← isRecursiveDefinition head) then return none
    let some positions := body.getAppArgs.mapM parameters.idxOf? | return none
    return some { arity := parameters.size, head, argumentPositions := positions }

private def automaticCandidates (target : Expr) (expandWrappers : Bool) :
    MetaM (Array FocusCandidate) := do
  let mut headsByFocus : Std.HashMap FVarId (Array Name) := {}
  let mut wrappersByFocus : Std.HashMap FVarId (Array Name) := {}
  let mut cache : Std.HashMap Name (Array EquationPosition) := {}
  let mut forwarding : Std.HashMap Name (Option ForwardingCall) := {}
  for original in calls target do
    unless original.args.any Expr.isFVar do continue
    let mut call := original
    if expandWrappers then
      let candidate ← match forwarding[original.head]? with
        | some cached => pure cached
        | none => forwardingCall? original.head
      forwarding := forwarding.insert original.head candidate
      if let some wrapper := candidate then
        if wrapper.arity == original.args.size then
          call := { head := wrapper.head, args := wrapper.argumentPositions.map (original.args[·]!) }
    let positions : Array EquationPosition ← match cache[call.head]? with
      | some positions => pure positions
      | none => (fun result => result.getD #[]) <$> observing? (equationUpdates call.head)
    cache := cache.insert call.head positions
    for position in positions do
      if position.changed.isSome || position.arity != call.args.size then continue
      let arg := call.args[position.major]!
      if arg.isFVar then
        let heads := headsByFocus.getD arg.fvarId! #[]
        unless heads.contains call.head do
          headsByFocus := headsByFocus.insert arg.fvarId! (heads.push call.head)
        if call.head != original.head then
          let wrappers := wrappersByFocus.getD arg.fvarId! #[]
          unless wrappers.contains original.head do
            wrappersByFocus := wrappersByFocus.insert arg.fvarId! (wrappers.push original.head)
  let mut result := #[]
  for decl in ← getLCtx do
    unless target.containsFVar decl.fvarId && !decl.isLet do continue
    let type ← whnf decl.type
    if type.getAppFn.isConstOf `Nat || type.getAppFn.isConstOf `List then
      result := result.push {
        id := decl.fvarId, index := result.size + 1,
        heads := headsByFocus.getD decl.fvarId #[],
        wrappers := wrappersByFocus.getD decl.fvarId #[]
      }
  return result

private def secondaryCandidate (goal : MVarId) : MetaM (Option FVarId) := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let mut listCandidate := none
  for decl in ← getLCtx do
    unless !decl.isLet && target.containsFVar decl.fvarId do continue
    let type ← whnf decl.type
    if type.isConstOf `Bool then
      return some decl.fvarId
    if listCandidate.isNone && type.getAppFn.isConstOf `List then
      listCandidate := some decl.fvarId
  return listCandidate

-- Preserve the unsplit residual for motive inference unless all new branches close.
elab "atp_induction_split_once " cleanup:tacticSeq : tactic => do
  evalTactic cleanup
  let residuals ← getUnsolvedGoals
  let mut remaining := []
  for goal in residuals do
    if ← goal.isAssigned then continue
    let some candidate ← secondaryCandidate goal | remaining := goal :: remaining
    let checkpoint ← Tactic.saveState
    let closed ← observing? do
      let branches ← goal.cases candidate
      for branch in branches do
        setGoals [branch.mvarId]
        evalTactic cleanup
        unless (← getUnsolvedGoals).isEmpty do return none
      return some branches.size
    if let some (some count) := closed then
      logInfo m!"atp_induction_secondary_split: {count}"
    else
      checkpoint.restore
      remaining := goal :: remaining
  setGoals remaining.reverse

private def automatic (ranked : Bool) (expandWrappers : Bool) (splitBranches := false) :
    TacticM Unit := withMainContext do
  let target ← instantiateMVars (← (← getMainGoal).getType)
  let eligible ← automaticCandidates target expandWrappers
  let queue := if ranked then eligible.mergeSort (fun a b => a.heads.size ≥ b.heads.size) else eligible
  let mut attempts : Nat := 0
  for focus in queue.toList.take 3 do
    attempts := attempts + 1
    let rules := focus.wrappers ++ focus.heads ++ #[`Nat.succ_eq_add_one, `Nat.add_assoc, `Nat.add_comm,
      `Nat.add_left_comm, `List.reverse_cons, `List.append_assoc]
    let args ← rules.mapM fun rule => `(Parser.Tactic.simpLemma| $(mkIdent rule):ident)
    let simpStep ← `(tacticSeq| simp_all (config := { failIfUnchanged := false }) [$args,*])
    let cleanup ← if splitBranches then
        (·.raw) <$> `(tactic| atp_induction_split_once $simpStep:tacticSeq)
      else pure simpStep.raw
    let result ← observing? <| withOptions (fun o => o.setBool `linter.unusedSimpArgs false) <|
      solve .equations focus.id cleanup
    if result.isSome then
      logInfo m!"atp_induction_auto: {eligible.size} {attempts} {focus.index} {focus.heads.size}"
      return
  logInfo m!"atp_induction_auto: {eligible.size} {attempts} 0 0"
  throwError "automatic induction exhausted its candidates"

/-- Rank Nat/List variables by recursive argument evidence and infer unfolding rules. -/
elab "induct_auto" : tactic => automatic true false

/-- Use the same automatically inferred cleanup with candidates in local-context order. -/
elab "induct_auto_context" : tactic => automatic false false

/-- Recognize a recursive call behind one parameter-forwarding definition. -/
elab "induct_auto_wrappers" : tactic => automatic true true

/-- Add at most one secondary Bool/List split to each stalled induction branch. -/
elab "induct_auto_split" : tactic => automatic true true true

/-- Make one ranked structural induction attempt and keep its unfinished branches. -/
elab "atp_induct_partial " slot:num : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let eligible ← automaticCandidates target true
  let ranked := eligible.mergeSort (fun a b => a.heads.size ≥ b.heads.size)
  let some focus := (ranked.filter fun candidate => !candidate.heads.isEmpty)[slot.getNat]?
    | throwError "no recursive induction candidate"
  let focusType ← whnf (← focus.id.getDecl).type
  let recursor := if focusType.getAppFn.isConstOf `Nat then `Nat.rec else `List.rec
  let parameters ← candidates target focus.id
  let hints ← equationSuggestions target focus.id parameters
  let (_, generalized) ← goal.revert hints.parameters
  let branches ← generalized.induction focus.id recursor
  let rules := focus.wrappers ++ focus.heads ++ #[`Nat.succ_eq_add_one, `List.reverse_cons, `List.append_assoc]
  let args ← rules.mapM fun rule => `(Parser.Tactic.simpLemma| $(mkIdent rule):ident)
  let cleanup ← `(tacticSeq|
    intros
    simp_all (config := { failIfUnchanged := false }) [$args,*]
    all_goals (try omega))
  let siblings := (← getGoals).drop 1
  let mut residuals := #[]
  for branch in branches do
    if ← branch.mvarId.isAssigned then continue
    setGoals [branch.mvarId]
    withOptions (fun options => options.setBool `linter.unusedSimpArgs false) <|
      evalTactic cleanup
    residuals := residuals ++ (← getUnsolvedGoals).toArray
  setGoals (residuals.toList ++ siblings)

end ATPResearch.Induction
