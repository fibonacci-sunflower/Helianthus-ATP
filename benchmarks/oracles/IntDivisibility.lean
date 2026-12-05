import Lean

namespace IntDivisibilityOracle

theorem affine_cancellation (x : Int) : (6 : Int) ∣ 14 * x + 4 * x - 12 := by
  refine ⟨3 * x - 2, ?_⟩
  omega

theorem commuted_products (x y z : Int) : (7 : Int) ∣ x * y + 6 * y * x + 14 * z * z := by
  refine ⟨x * y + 2 * z^2, ?_⟩
  grind only

theorem square_difference (x y : Int) : (3 : Int) ∣ (x + y)^2 - (x - y)^2 + 2 * x * y := by
  refine ⟨2 * x * y, ?_⟩
  grind only

theorem negative_divisor (x y : Int) : (-5 : Int) ∣ (x - y)^2 - (x^2 + y^2) - 3 * x * y := by
  refine ⟨x * y, ?_⟩
  grind only

theorem zero_polynomial (x y : Int) : (11 : Int) ∣ x * y - y * x := by
  rw [Int.mul_comm x y, Int.sub_self]
  exact Int.dvd_zero _

theorem false_linear : ¬ (∀ x : Int, (6 : Int) ∣ 8 * x + 12) := by
  intro h
  exact (by decide : ¬ (6 : Int) ∣ 20) (h 1)

theorem consecutive_product (x : Int) : (2 : Int) ∣ x * (x - 1) := by
  have either : (2 : Int) ∣ x ∨ (2 : Int) ∣ x - 1 := by omega
  exact either.elim Int.dvd_mul_of_dvd_left Int.dvd_mul_of_dvd_right

theorem local_premise (x : Int) (h : (6 : Int) ∣ x) : (6 : Int) ∣ x * x :=
  Int.dvd_mul_of_dvd_left h

end IntDivisibilityOracle
