import Lean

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

/-- Report a tactic only after it closes every goal in the attempt. -/
elab "atp_attempt " solver:str " => " body:tacticSeq : tactic => do
  evalTactic body
  unless (← getUnsolvedGoals).isEmpty do throwError "the tactic left open goals"
  logInfo m!"atp_search_found {solver.getString}"

elab "atp_try_search " body:tacticSeq : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← goal.getType
  let exposed ← whnf target
  if target != exposed then
    replaceMainGoal [← goal.change exposed]
  if (← observing? (evalTactic body)).isNone then
    throwError "atp_search_exhausted"

end ATPResearch.Playground
