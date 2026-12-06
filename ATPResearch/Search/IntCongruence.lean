import Lean.Elab.Tactic.Omega
import Init.Data.Int.Gcd

namespace ATPResearch.IntCongruence

open Lean Meta Elab Tactic

private theorem incompatible (m n x a b : Int)
    (left : m ∣ x - a) (right : n ∣ x - b)
    (witness : ¬ ((Int.gcd m n : Int) ∣ b - a)) : False := by
  apply witness
  have difference := Int.dvd_sub (Int.dvd_trans (Int.gcd_dvd_left m n) left)
    (Int.dvd_trans (Int.gcd_dvd_right m n) right)
  have identity : x - a - (x - b) = b - a := by omega
  rwa [identity] at difference

private theorem dvdOfRemainder {m x a : Int} (h : x % m = a) : m ∣ x - a :=
  Int.dvd_neg.1 (by simpa only [Int.neg_sub] using Int.dvd_sub_self_of_emod_eq h)

private structure Congruence where
  evidence : Expr
  center : Expr
  modulus : Expr
  residue : Expr
  modulusValue : Int
  residueValue : Int
  isRemainder : Bool
  deriving Inhabited

private def recordCongruence (evidence center modulus residue : Expr) (isRemainder : Bool) :
    MetaM (Option Congruence) := do
  let some m ← getIntValue? modulus | return none
  let some a ← getIntValue? residue | return none
  return some ⟨evidence, center, modulus, residue, m, a, isRemainder⟩

private def readCongruence (decl : LocalDecl) (remainders : Bool) : MetaM (Option Congruence) := do
  let type ← instantiateMVars decl.type
  if type.isAppOfArity ``Dvd.dvd 4 then
    let args := type.getAppArgs
    let difference := args[3]!
    unless args[0]!.isConstOf ``Int && difference.isAppOfArity ``HSub.hSub 6 do return none
    let operands := difference.getAppArgs
    return ← recordCongruence decl.toExpr operands[4]! args[2]! operands[5]! false
  if remainders && type.isAppOfArity ``Eq 3 then
    let args := type.getAppArgs
    unless args[0]!.isConstOf ``Int do return none
    for reverse in [false, true] do
      let remainder := args[if reverse then 2 else 1]!
      if remainder.isAppOfArity ``HMod.hMod 6 then
        let operands := remainder.getAppArgs
        let evidence ← if reverse then mkAppM ``Eq.symm #[decl.toExpr] else pure decl.toExpr
        return ← recordCongruence evidence operands[4]! operands[5]! args[if reverse then 1 else 2]! true
  return none

private def divisibilityProof (congruence : Congruence) : MetaM Expr :=
  if congruence.isRemainder then mkAppM ``dvdOfRemainder #[congruence.evidence]
  else pure congruence.evidence

private theorem invalidRemainder {x m r : Int} (equation : x % m = r)
    (nonzero : m ≠ 0) (outside : ¬ (0 ≤ r ∧ r < (m.natAbs : Int))) : False := by
  obtain ⟨lower, upper, _⟩ := (Int.emod_eq_iff nonzero).mp equation
  exact outside ⟨lower, upper⟩

private def rangeCertificate (congruence : Congruence) : MetaM (Option Expr) := do
  let modulus := congruence.modulusValue
  let residue := congruence.residueValue
  unless congruence.isRemainder && modulus != 0 &&
      (residue < 0 || residue >= Int.ofNat modulus.natAbs) do return none
  let proof ← mkAppM' (mkConst ``invalidRemainder) #[congruence.evidence]
  let .forallE _ nonzero (.forallE _ outside _ _) _ ← inferType proof
    | throwError "expected a remainder range certificate check"
  let certificate := mkApp2 proof (← mkDecideProof nonzero) (← mkDecideProof outside)
  check certificate
  return some certificate

private def conflict (left right : Congruence) : Option Nat :=
  let common := Int.gcd left.modulusValue right.modulusValue
  if (right.residueValue - left.residueValue) % Int.ofNat common != 0 then some common else none

private def closeConflict (goal : MVarId) (left right : Congruence) (rightProof : Expr) : TacticM Unit := do
  let proof := mkAppN (mkConst ``incompatible) #[
    left.modulus, right.modulus, left.center, left.residue, right.residue,
    ← divisibilityProof left, rightProof]
  let .forallE _ condition _ _ ← inferType proof
    | throwError "expected a congruence certificate check"
  let certificate := mkApp proof (← mkDecideProof condition)
  check certificate
  goal.assign certificate
  replaceMainGoal []

private def solveCongruences (remainders : Bool) (rangeCheck := false) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  unless (← whnf (← goal.getType)).isConstOf ``False do
    throwError "expected a contradiction goal"
  let mut prior : Array Congruence := #[]
  let mut pairs : Nat := 0
  for decl in ← getLCtx do
    if let some right ← readCongruence decl remainders then
      if rangeCheck then
        if let some certificate ← rangeCertificate right then
          goal.assign certificate
          replaceMainGoal []
          logInfo "atp_congruence_range"
          return
      for left in prior do
        if left.center == right.center then
          pairs := pairs + 1
          if let some common := conflict left right then
            closeConflict goal left right (← divisibilityProof right)
            logInfo m!"atp_congruence_witness {pairs} {common}"
            return
      prior := prior.push right
  throwError "no incompatible pair of integer congruences"

/-- Refute a pair of literal-modulus divisibility hypotheses on the same center. -/
elab "int_congruence_contradiction" : tactic => solveCongruences false

/-- Also convert remainder equations to divisibility for a selected conflicting pair. -/
elab "int_remainder_contradiction" : tactic => solveCongruences true

/-- Check the range of each nonzero-modulus remainder before looking for a conflicting pair. -/
elab "int_remainder_range_contradiction" : tactic => solveCongruences true true

private theorem transportDivisibility {m source target residue : Int}
    (same : source = target) (proof : m ∣ source - residue) : m ∣ target - residue :=
  same ▸ proof

private structure EqualityEdge where
  source : Expr
  target : Expr
  proof : Expr

private def equalityPath (edges : Array EqualityEdge) (source target : Expr) :
    MetaM (Option (Expr × Nat)) := do
  let mut queue := #[(source, ← mkEqRefl source, 0)]
  let mut seen : Std.HashSet Expr := ({} : Std.HashSet Expr).insert source
  let mut cursor := 0
  while cursor < queue.size do
    let (current, proof, depth) := queue[cursor]!
    cursor := cursor + 1
    if depth < 4 then
      for edge in edges do
        if edge.source == current && !seen.contains edge.target then
          let extended ← mkAppM ``Eq.trans #[proof, edge.proof]
          if edge.target == target then return some (extended, depth + 1)
          seen := seen.insert edge.target
          queue := queue.push (edge.target, extended, depth + 1)
  return none

private def solveTransport : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  unless (← whnf (← goal.getType)).isConstOf ``False do
    throwError "expected a contradiction goal"
  let mut congruences := #[]
  let mut edges := #[]
  for decl in ← getLCtx do
    if let some congruence ← readCongruence decl true then
      congruences := congruences.push congruence
    let type ← instantiateMVars decl.type
    if type.isAppOfArity ``Eq 3 then
      let args := type.getAppArgs
      if args[0]!.isConstOf ``Int then
        let forward := decl.toExpr
        let reverse ← mkAppM ``Eq.symm #[forward]
        edges := (edges.push ⟨args[1]!, args[2]!, forward⟩).push ⟨args[2]!, args[1]!, reverse⟩
  for i in [:congruences.size] do
    let right := congruences[i]!
    for j in [:i] do
      let left := congruences[j]!
      if let some common := conflict left right then
        if let some (same, length) ← equalityPath edges right.center left.center then
          let transported ← mkAppM ``transportDivisibility #[same, ← divisibilityProof right]
          closeConflict goal left right transported
          logInfo m!"atp_congruence_transport {length} {common}"
          return
  throwError "no incompatible pair connected by local integer equalities"

elab "int_congruence_transport" : tactic => solveTransport

/-- Try the direct range and gcd rules before bounded local equality transport. -/
macro "int_congruence_with_equalities" : tactic =>
  `(tactic| first | int_remainder_range_contradiction | int_congruence_transport)

end ATPResearch.IntCongruence
