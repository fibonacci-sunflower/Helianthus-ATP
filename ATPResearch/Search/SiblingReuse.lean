import Lean.Elab.Tactic.BuiltinTactic

open Lean Meta Elab Tactic

namespace ATPResearch.SiblingReuse

/-- Reduce closed Boolean equality operands before comparing target fingerprints. -/
private def reduceTarget (target : Expr) : MetaM Expr := do
  unless target.isAppOfArity ``Eq 3 do return target
  let args := target.getAppArgs
  unless args[0]!.isConstOf ``Bool do return target
  let left := args[1]!
  let right := args[2]!
  if left.hasFVar || right.hasFVar || left.hasMVar || right.hasMVar then return target
  return mkApp3 target.getAppFn args[0]! (← whnf left) (← whnf right)

/-- Abstract locals in declaration order so dependent types retain their dependencies. -/
private def fingerprint (goal : MVarId) (reduce : Bool) : MetaM (Option (Array Expr × Array Expr)) :=
  goal.withContext do
    let mut locals := #[]
    let mut types := #[]
    for decl in ← getLCtx do
      if decl.isAuxDecl then continue
      if decl.isLet then return none
      let type := (← instantiateMVars decl.type).abstract locals
      if type.hasFVar || type.hasMVar || type.hasLevelMVar then return none
      types := types.push type
      locals := locals.push decl.toExpr
    let target ← instantiateMVars (← goal.getType)
    let target := (← if reduce then reduceTarget target else pure target).abstract locals
    if target.hasFVar || target.hasMVar || target.hasLevelMVar then return none
    return some (types.push target, locals)

private def solve (solver : TSyntax ``Lean.Parser.Tactic.tacticSeq) (reduce : Bool) : TacticM Unit := do
  let mut cache : Std.HashMap (Array Expr) Expr := {}
  let mut hits : Nat := 0
  let mut solved : Nat := 0
  for goal in ← getGoals do
    unless ← goal.isAssigned do
      let snapshot ← fingerprint goal reduce
      if let some (key, locals) := snapshot then
        if let some proof := cache[key]? then
          goal.assign (mkAppN proof locals)
          hits := hits + 1
          continue
      setGoals [goal]
      evalTactic solver
      unless (← goal.isAssigned) && (← getUnsolvedGoals).isEmpty do
        throwError "the sibling solver left goals open"
      solved := solved + 1
      if let some (key, locals) := snapshot then
        let proof ← goal.withContext do
          mkLambdaFVars locals (← instantiateMVars (mkMVar goal))
        if !proof.hasFVar && !proof.hasMVar && !proof.hasLevelMVar then
          cache := cache.insert key proof
  setGoals []
  logInfo m!"atp_sibling_reuse: {hits} {solved}"

syntax "reuse_siblings" " => " tacticSeq : tactic
syntax "reuse_siblings_reduced" " => " tacticSeq : tactic

elab_rules : tactic
  | `(tactic| reuse_siblings => $solver:tacticSeq) => solve solver false
  | `(tactic| reuse_siblings_reduced => $solver:tacticSeq) => solve solver true

end ATPResearch.SiblingReuse
