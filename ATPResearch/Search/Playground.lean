import Lean
import Lean.Meta.Tactic.LibrarySearch
import Lean.Util.CollectAxioms

open Lean Meta Elab Tactic

namespace ATPResearch.Playground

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

/-- Scan imported theorem conclusions on demand, retaining no global index. -/
private def directDisjunct (goal : MVarId) : MetaM Unit := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let env ← getEnv
  let modules := env.header.moduleData
  let mut visited := 0
  let mut tried := 0
  for index in [:modules.size] do
    -- Later modules include the requested library modules and their recent dependencies.
    for info in modules[modules.size - 1 - index]!.constants do
      if visited == 500_000 || tried == 128 then
        throwError "direct lookup candidate budget exhausted"
      visited := visited + 1
      if visited % 256 == 0 then Core.checkMaxHeartbeats "direct disjunct lookup"
      -- Lean can export a proved theorem with only its axiom-shaped signature.
      unless info.isTheorem || info.isAxiom do continue
      if info.name.isInternalDetail || !compatibleConclusion 12 info.type.getForallBody target then
        continue
      tried := tried + 1
      let result ← observing? do
        let [] ← goal.apply (← mkConstWithFreshMVarLevels info.name)
          | throwError "the theorem left premises open"
        unless (← collectAxioms info.name).all (fun name =>
            name == ``propext || name == ``Classical.choice || name == ``Quot.sound) do
          throwError "the theorem uses an unauthorized axiom"
      if result.isSome then return
  throwError "no directly matching theorem closed this disjunct"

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
elab "atp_disjunction_direct" : tactic => disjunctionLookup directDisjunct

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

elab "atp_try_search " probe:("probe_lookup ")? body:tacticSeq : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← goal.getType
  let exposed ← whnf target
  if target != exposed then
    replaceMainGoal [← goal.change exposed]
  if (← observing? (evalTactic body)).isNone then
    if probe.isSome then probeLookupShape
    throwError "atp_search_exhausted"

end ATPResearch.Playground
