import Lean

open Lean Meta Elab Tactic

namespace ATPResearch.AlgebraCountermodel

private inductive Tree where
  | variable (index : Nat)
  | apply (left right : Tree)

private partial def readTree (operation : Expr) (variables : Array Expr) (term : Expr) : MetaM Tree := do
  let term := term.consumeMData
  if let some index := variables.findIdx? (· == term) then return .variable index
  let args := term.getAppArgs
  unless term.getAppFn == operation && args.size == 2 do
    throwError "expected a variable or an application of the binary operation"
  return .apply (← readTree operation variables args[0]!) (← readTree operation variables args[1]!)

-- A sentinel equal to the carrier size marks an unassigned table cell.
private def Tree.eval (valuation table : Array Nat) (size : Nat) : Tree → Except Nat Nat
  | .variable i => .ok valuation[i]!
  | .apply left right => do
    let a ← left.eval valuation table size
    let b ← right.eval valuation table size
    let address := a * size + b
    let value := table[address]!
    if value == size then .error address else .ok value

private structure Problem where
  left : Tree
  right : Tree
  variables : Nat

private structure Witness where
  size : Nat
  valuation : Array Nat
  table : Array Nat
  assigned : Nat

private structure Work where
  visits : Nat := 0
  requests : Nat := 0

private def limit : Nat := 4096

private def checkTable (problem : Problem) (size : Nat) (valuation table : Array Nat) : Except Nat Bool := do
  let left ← problem.left.eval valuation table size
  let right ← problem.right.eval valuation table size
  return left != right

-- In sparse mode the first unevaluated cell determines the next branch.
-- Total mode assigns cells in row order before evaluating either side.
private partial def explore (problem : Problem) (size : Nat) (valuation table : Array Nat)
    (sparse : Bool) (assigned : Nat) : StateM Work (Option Witness) := do
  if (← get).visits >= limit then return none
  modify fun w => { w with visits := w.visits + 1 }
  let next := if !sparse && assigned < table.size then Except.error assigned
    else checkTable problem size valuation table
  match next with
  | .ok true => return some ⟨size, valuation, table.map (fun n => if n == size then 0 else n), assigned⟩
  | .ok false => return none
  | .error address =>
    modify fun w => { w with requests := w.requests + 1 }
    for value in [:size] do
      if (← get).visits >= limit then break
      if let some witness ← explore problem size valuation (table.set! address value) sparse (assigned + 1) then
        return some witness
    return none

private def valuations (size : Nat) : Nat → Array (Array Nat)
  | 0 => #[#[]]
  | n + 1 => (valuations size n).flatMap fun initial => (Array.range size).map (initial.push ·)

private def search (problem : Problem) (sparse : Bool) : StateM Work (Option Witness) := do
  for size in [1:4] do
    let empty := Array.replicate (size * size) size
    for valuation in valuations size problem.variables do
      if (← get).visits >= limit then return none
      if let some witness ← explore problem size valuation empty sparse 0 then return some witness
  return none

private def decode (claim : Expr) : MetaM Problem := forallTelescope claim fun binders body => do
  unless 3 ≤ binders.size && binders.size ≤ 6 do
    throwError "expected a type, a binary operation, and one to four element variables"
  let type := binders[0]!
  unless (← inferType type) == mkSort (.succ .zero) do throwError "expected a quantified Type"
  let op := binders[1]!
  let opType ← mkArrow type (← mkArrow type type)
  unless ← isDefEq (← inferType op) opType do throwError "expected a binary operation on the type"
  let vars := binders.extract 2 binders.size
  for v in vars do
    unless ← isDefEq (← inferType v) type do throwError "expected an element variable"
  let some (ty, left, right) ← matchEq? body | throwError "expected an identity"
  unless ← isDefEq ty type do throwError "expected equality of elements"
  if left.sizeWithoutSharing + right.sizeWithoutSharing > 256 then
    throwError "identity exceeds expression bound"
  if left == right then throwError "identity is reflexive"
  return ⟨← readTree op vars left, ← readTree op vars right, vars.size⟩

private def tableOperation (size : Expr) (table : Array Nat) : MetaM Expr := do
  let carrier := mkApp (mkConst ``Fin) size
  withLocalDeclD `a carrier fun a => withLocalDeclD `b carrier fun b => do
    let row ← mkAppM ``Fin.val #[a]
    let column ← mkAppM ``Fin.val #[b]
    let address := mkApp2 (mkConst ``Nat.add) (mkApp2 (mkConst ``Nat.mul) row size) column
    let mut body ← mkAppM ``Fin.ofNat #[size, mkNatLit 0]
    for i in [:table.size] do
      let value := table[i]!
      if value != 0 then
        let entry ← mkAppM ``Fin.ofNat #[size, mkNatLit value]
        body ← mkAppM ``ite #[← mkEq address (mkNatLit i), entry, body]
    mkLambdaFVars #[a, b] body

private def certify (claim : Expr) (witness : Witness) : MetaM Expr := do
  let size := mkNatLit witness.size
  let carrier := mkApp (mkConst ``Fin) size
  let op ← tableOperation size witness.table
  let values ← witness.valuation.mapM fun value => mkAppM ``Fin.ofNat #[size, mkNatLit value]
  withLocalDeclD `identity claim fun assumed => do
    let instantiated := mkAppN assumed (#[carrier, op] ++ values)
    let inequality := mkApp (mkConst ``Not) (← inferType instantiated)
    let checked ← mkDecideProof inequality
    mkLambdaFVars #[assumed] (mkApp checked instantiated)

private def solve (sparse : Bool) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let .forallE _ claim result _ ← whnf target | throwError "expected a negated universal identity"
  unless result.isConstOf ``False && !claim.hasFVar && !claim.hasMVar do
    throwError "expected a closed universal identity under negation"
  let problem ← decode claim
  let searchStart ← IO.getNumHeartbeats
  let (witness, work) := (search problem sparse).run {}
  let searchEnd ← IO.getNumHeartbeats
  logInfo m!"atp_algebra_work: {work.visits} {work.requests}"
  let some witness := witness | do
    logInfo m!"atp_algebra_cost: {searchEnd - searchStart} 0"
    throwError "bounded table search found no countermodel"
  let certificateStart ← IO.getNumHeartbeats
  let proof ← certify claim witness
  check proof
  let certificateEnd ← IO.getNumHeartbeats
  logInfo m!"atp_algebra_cost: {searchEnd - searchStart} {certificateEnd - certificateStart}"
  goal.assign proof
  replaceMainGoal []
  let data := Json.mkObj [("size", toJson witness.size), ("assigned", toJson witness.assigned),
    ("table", toJson witness.table), ("valuation", toJson witness.valuation)]
  logInfo m!"atp_algebra_countermodel: {data.compress}"

/-- Look for a refutation by assigning only the operation cells requested by the identity. -/
elab "algebra_countermodel" : tactic => solve true

/-- Baseline that fills the whole operation table before evaluating the identity. -/
elab "algebra_countermodel_total" : tactic => solve false

end ATPResearch.AlgebraCountermodel
