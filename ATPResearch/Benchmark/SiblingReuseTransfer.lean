import ATPResearch.Search.SiblingReuse
import Lean.Elab.Tactic.Omega

open Lean Elab Tactic in
elab "measure_transfer" name:ident " => " solver:tacticSeq : tactic => do
  let start ← IO.getNumHeartbeats
  evalTactic solver
  logInfo m!"transfer {name.getId}: {(← IO.getNumHeartbeats) - start}"

set_option maxHeartbeats 200000

-- Use constructor cases before either sibling-solving block.

theorem appendAssocIndependent : ∀ (xs ys zs : List Nat), (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  intro xs ys zs
  induction xs
  measure_transfer appendAssocIndependent =>
    all_goals
      simp only [List.nil_append, List.cons_append, *]

theorem appendAssocReuse : ∀ (xs ys zs : List Nat), (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  intro xs ys zs
  induction xs
  measure_transfer appendAssocReuse =>
    reuse_siblings =>
      simp only [List.nil_append, List.cons_append, *]

#print axioms appendAssocIndependent
#print axioms appendAssocReuse

theorem lengthAppendIndependent : ∀ (xs ys : List Nat), (xs ++ ys).length = xs.length + ys.length := by
  intro xs ys
  induction xs
  measure_transfer lengthAppendIndependent =>
    all_goals
      simp only [List.nil_append, List.cons_append, List.length_nil, List.length_cons, *]
      omega

theorem lengthAppendReuse : ∀ (xs ys : List Nat), (xs ++ ys).length = xs.length + ys.length := by
  intro xs ys
  induction xs
  measure_transfer lengthAppendReuse =>
    reuse_siblings =>
      simp only [List.nil_append, List.cons_append, List.length_nil, List.length_cons, *]
      omega

#print axioms lengthAppendIndependent
#print axioms lengthAppendReuse

theorem addCommIndependent : ∀ (x y : Nat), x + y = y + x := by
  intro x y
  induction x
  measure_transfer addCommIndependent =>
    all_goals
      omega

theorem addCommReuse : ∀ (x y : Nat), x + y = y + x := by
  intro x y
  induction x
  measure_transfer addCommReuse =>
    reuse_siblings =>
      omega

#print axioms addCommIndependent
#print axioms addCommReuse

theorem deMorganIndependent : ∀ (a b : Bool), !(a && b) = (!a || !b) := by
  intro a b
  cases a <;> cases b
  measure_transfer deMorganIndependent =>
    all_goals
      decide

theorem deMorganReuse : ∀ (a b : Bool), !(a && b) = (!a || !b) := by
  intro a b
  cases a <;> cases b
  measure_transfer deMorganReuse =>
    reuse_siblings =>
      decide

#print axioms deMorganIndependent
#print axioms deMorganReuse

theorem maxCommIndependent : ∀ (a b : Nat), max a b = max b a := by
  intro a b
  rcases Nat.le_total a b with h | h
  measure_transfer maxCommIndependent =>
    all_goals
      omega

theorem maxCommReuse : ∀ (a b : Nat), max a b = max b a := by
  intro a b
  rcases Nat.le_total a b with h | h
  measure_transfer maxCommReuse =>
    reuse_siblings =>
      omega

#print axioms maxCommIndependent
#print axioms maxCommReuse

-- Constructed control with equal targets and different dependent premises.
private def DependentNearMatch :=
  (∀ n (i : Fin n), i.val = 0 → 0 < n) ∧
  (∀ n (i : Fin n), i.val = 1 → 0 < n)

theorem dependentNearMatchIndependent : DependentNearMatch := by
  unfold DependentNearMatch
  constructor <;> intro n i h
  measure_transfer dependentNearMatchIndependent =>
    all_goals exact Fin.pos i

theorem dependentNearMatchReuse : DependentNearMatch := by
  unfold DependentNearMatch
  constructor <;> intro n i h
  measure_transfer dependentNearMatchReuse =>
    reuse_siblings => exact Fin.pos i

#print axioms dependentNearMatchIndependent
#print axioms dependentNearMatchReuse
