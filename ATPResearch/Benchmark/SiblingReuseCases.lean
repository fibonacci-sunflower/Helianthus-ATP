import ATPResearch.Search.SiblingReuse
import Lean.Elab.Tactic.Omega

private def ArithmeticGoal := ∀ x y z : Nat, x ≤ y → y ≤ z → 3 * x + 2 ≤ 3 * z + 2

open Lean Elab Tactic in
elab "measure_siblings" " => " solver:tacticSeq : tactic => do
  let start ← IO.getNumHeartbeats
  evalTactic solver
  logInfo m!"raw heartbeats: {(← IO.getNumHeartbeats) - start}"

theorem independent : ArithmeticGoal ∧ ArithmeticGoal ∧ ArithmeticGoal ∧ ArithmeticGoal := by
  refine ⟨?first, ?_, ?_, ?_⟩
  all_goals unfold ArithmeticGoal
  case' first => intro x y z h k
  all_goals try intro a b c h₁ h₂
  measure_siblings => all_goals omega

theorem reused : ArithmeticGoal ∧ ArithmeticGoal ∧ ArithmeticGoal ∧ ArithmeticGoal := by
  refine ⟨?first, ?_, ?_, ?_⟩
  all_goals unfold ArithmeticGoal
  case' first => intro x y z h k
  all_goals try intro a b c h₁ h₂
  measure_siblings => reuse_siblings => omega

example : (∀ x : Nat, x = 0 → x = 0) ∧ (∀ y : Nat, y = 1 → y = 0) → False := by
  intro bad
  exact (by decide : (1 : Nat) ≠ 0) (bad.2 1 rfl)

example : True := by
  fail_if_success
    have : (∀ x : Nat, x = 0 → x = 0) ∧ (∀ y : Nat, y = 1 → y = 0) := by
      refine ⟨?_, ?_⟩
      all_goals intro x h
      reuse_siblings => assumption
  trivial

theorem dependent : (∀ n (i : Fin n), i.val < n) ∧ (∀ m (j : Fin m), j.val < m) := by
  constructor
  case' left => intro n i
  case' right => intro m j
  reuse_siblings => exact Fin.isLt _

private def DistinctGoals :=
  (∀ x : Nat, x = 0 → x = 0) ∧ (∀ y : Nat, y = 1 → y = 1)

theorem independentDistinct : DistinctGoals := by
  unfold DistinctGoals
  constructor <;> intros
  measure_siblings => all_goals assumption

theorem reusedDistinct : DistinctGoals := by
  unfold DistinctGoals
  constructor <;> intros
  measure_siblings => reuse_siblings => assumption

#print axioms independent
#print axioms reused
#print axioms dependent
