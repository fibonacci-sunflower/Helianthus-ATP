import ATPResearch.Benchmark.Export
import ATPResearch.Search.Induction
import ATPResearch.Search.ResidueObligation

open Lean Meta Elab Tactic

namespace ATPResearch.Partial

-- A sufficient refutation premise should be independent of the claim being refuted.
private def refuteFrom (specialize : Expr → MetaM Expr) : TacticM Unit := do
  let goal ← getMainGoal
  let (claim, contradiction) ← goal.intro1P
  let (instanceProof, proposition) ← contradiction.withContext do
    unless (← whnf (← contradiction.getType)).isConstOf `False do
      throwError "expected a negated proposition"
    let proof ← specialize (mkFVar claim)
    return (proof, ← inferType proof)
  let premise ← goal.withContext <|
    mkFreshExprSyntheticOpaqueMVar (mkApp (mkConst `Not) proposition)
  contradiction.assign (mkApp premise instanceProof)
  replaceMainGoal [premise.mvarId!]

elab "atp_refute_conjunct " index:num : tactic =>
  refuteFrom fun claim =>
    mkAppM (if index.getNat == 0 then `And.left else `And.right) #[claim]

elab "atp_refute_at " index:num : tactic => refuteFrom fun claim => do
  let .forallE _ domain _ _ ← whnf (← inferType claim)
    | throwError "expected a universally quantified claim"
  let domain ← whnf domain
  if domain.isConstOf `Nat then return mkApp claim (mkNatLit index.getNat)
  if domain.isConstOf `Bool then
    return mkApp claim (mkConst (if index.getNat == 0 then `Bool.false else `Bool.true))
  throwError "expected a Nat or Bool quantifier"

private structure Candidate where
  type : Expr
  value : Expr
  obligations : Array Expr := #[]
  condition : Option Expr := none

private def immediatelyFalse (proposition : Expr) : MetaM Bool := do
  if (← whnf proposition).isConstOf `False then return true
  return (← observing? do
    let decision ← mkDecide proposition
    isDefEq decision (mkConst `Bool.false)).getD false

private def conditionProof (root : Expr) (target : Expr) (goals : List MVarId)
    (discharge : Bool) : MetaM Candidate := do
  if goals.isEmpty then
    return { type := target, value := ← instantiateMVars root }
  if goals.length > 8 then throwError "too many unfinished branches"
  let pending ← goals.eraseDups.toArray.mapM fun goal => goal.revertAll
  let pending ← if discharge then
      pending.filterM fun goal => do
        return (← observing? (ATPResearch.ResidueObligation.discharge goal)).isNone
    else pure pending
  if pending.isEmpty then
    return { type := target, value := ← instantiateMVars root }
  let obligations ← pending.mapM fun goal => do
    let proposition ← instantiateMVars (← goal.getType)
    if proposition.hasFVar || proposition.hasMVar || !(← isProp proposition) then
      throwError "the remaining goal cannot be made a closed proposition"
    if ← isDefEq proposition target then throwError "the remaining goal repeats the original target"
    if ← immediatelyFalse proposition then throwError "the remaining goal is already refutable"
    return proposition
  let condition := obligations.pop.toList.foldr (fun lhs rhs => mkApp2 (mkConst `And) lhs rhs) obligations.back!
  if ← isDefEq condition target then throwError "the condition repeats the original target"
  let value ← withLocalDeclD `conditions condition fun assumptions => do
    let mut remaining := assumptions
    for i in [:pending.size] do
      let proof ← if i + 1 == pending.size then pure remaining else mkAppM `And.left #[remaining]
      -- Fill these private goals before instantiation so delayed assignments under binders can resolve.
      pending[i]!.assign proof
      if i + 1 < pending.size then
        remaining ← mkAppM `And.right #[remaining]
    mkLambdaFVars #[assumptions] (← instantiateMVars root)
  return { type := ← mkArrow condition target, value, obligations, condition := some condition }

open Lean.Elab.Command in
elab "#atp_condition " result:ident file:str method:str residues:("residues")?
    feasibility:("feasibility")? " via " body:tacticSeq : command => do
  let .defnInfo target ← liftCoreM <| getConstInfo `atp_target
    | throwError "expected atp_target"
  let started ← IO.monoNanosNow
  let some (candidate, condition, obligations, nodes, screen) ← liftTermElabM
    (tryCatchRuntimeEx (observing? do
      let root ← mkFreshExprSyntheticOpaqueMVar (← whnf target.value)
      let goals ← Tactic.run root.mvarId! (withRecover false (evalTactic body))
      let candidate ← conditionProof root target.value goals residues.isSome
      if candidate.value.hasMVar || candidate.value.hasFVar || candidate.value.hasLooseBVars then
        throwError "the proof contains unresolved variables"
      let (condition, obligations) ← withOptions (fun options => options.setBool `pp.fullNames true) do
        let condition ← candidate.condition.mapM fun p => do return (← ppExpr p).pretty
        let obligations ← candidate.obligations.mapM fun p => do return (← ppExpr p).pretty
        return (condition, obligations)
      let nodes := candidate.obligations.foldl (fun total p => total + p.sizeWithoutSharing) 0
      let screen ← if feasibility.isSome then
        candidate.condition.mapM fun p => return (← ATPResearch.ResidueObligation.screen p).label
        else pure none
      return (candidate, condition, obligations, nodes, screen))
      (fun error => if error.isMaxHeartbeat || error.isMaxRecDepth then pure none else throw error))
    | return
  liftCoreM <| addDecl (.thmDecl {
    name := result.getId, levelParams := target.levelParams, type := candidate.type, value := candidate.value
  })
  elabCommand (← `(command| #atp_export $result $file))
  let summary := Json.mkObj [
    ("method", toJson method.getString), ("file", toJson file.getString),
    ("condition", toJson condition), ("obligations", toJson obligations), ("residue_feasibility", toJson screen),
    ("obligation_nodes", toJson nodes), ("tactic_ns", toJson ((← IO.monoNanosNow) - started))
  ]
  logInfo m!"atp_partial {summary.compress}"

private def conditionFor (candidate target : Expr) : MetaM Expr := do
  let .forallE _ condition conclusion _ ← whnf (← inferType candidate)
    | throwError "expected a conditional proof"
  unless (← isProp condition) && !conclusion.hasLooseBVars && (← isDefEq conclusion target) do
    throwError "expected a sufficient condition for atp_target"
  return condition

open Lean.Elab.Command in
/-- Join two conditional proofs of the same target with a disjunction of their premises. -/
elab "#atp_join_conditions " result:ident file:str first:ident second:ident : command => do
  let .defnInfo target ← liftCoreM <| getConstInfo `atp_target
    | throwError "expected atp_target"
  let started ← IO.monoNanosNow
  let (type, value, condition) ← liftTermElabM do
    let firstProof ← mkConstWithLevelParams first.getId
    let secondProof ← mkConstWithLevelParams second.getId
    let left ← conditionFor firstProof target.value
    let right ← conditionFor secondProof target.value
    if ← isDefEq left right then throwError "duplicate sufficient condition"
    let joined := mkApp2 (mkConst ``Or) left right
    if ← isDefEq joined target.value then throwError "the joined condition repeats the original target"
    let value ← withLocalDeclD `alternative joined fun alternative => do
      mkLambdaFVars #[alternative] (← mkAppM ``Or.elim #[alternative, firstProof, secondProof])
    let condition ← withOptions (fun options => options.setBool `pp.fullNames true) do
      return (← ppExpr joined).pretty
    return (← mkArrow joined target.value, value, condition)
  liftCoreM <| addDecl (.thmDecl {
    name := result.getId, levelParams := target.levelParams, type, value
  })
  elabCommand (← `(command| #atp_export $result $file))
  let summary := Json.mkObj [
    ("condition", toJson condition),
    ("tactic_ns", toJson ((← IO.monoNanosNow) - started))
  ]
  logInfo m!"atp_joined_condition {summary.compress}"

end ATPResearch.Partial
