import Init.Data.Int.Gcd
import Lean.Elab.Tactic.Omega

namespace ATPResearch.Theory.IntCongruence

private theorem gcd_remainder (a b : Int) : Int.gcd b (a % b) = Int.gcd a b := by
  calc
    Int.gcd b (a % b) = Int.gcd b (a % b + (a / b) * b) :=
      (Int.gcd_add_mul_right_right b (a % b) (a / b)).symm
    _ = Int.gcd b a := congrArg (Int.gcd b) (Int.emod_add_ediv_mul a b)
    _ = Int.gcd a b := Int.gcd_comm b a

/-- Bézout coefficients for signed integers, including the zero case. -/
theorem bezout (a b : Int) : ∃ u v : Int, (Int.gcd a b : Int) = a * u + b * v := by
  by_cases zero : b = 0
  · subst b
    by_cases nonneg : 0 ≤ a
    · exact ⟨1, 0, by simp [Int.natAbs_of_nonneg nonneg]⟩
    · have nonpos : a ≤ 0 := by omega
      exact ⟨-1, 0, by simp [Int.ofNat_natAbs_of_nonpos nonpos]⟩
  · have decrease : (a % b).natAbs < b.natAbs := by
      have bound := Int.emod_lt a zero
      rw [← Int.natAbs_of_nonneg (Int.emod_nonneg a zero)] at bound
      exact Int.ofNat_lt.mp bound
    obtain ⟨u, v, combination⟩ := bezout b (a % b)
    refine ⟨v, u - (a / b) * v, ?_⟩
    rw [← gcd_remainder a b, combination]
    have remainder : a % b = a - b * (a / b) := by
      have := Int.emod_add_mul_ediv a b
      omega
    rw [remainder, Int.sub_mul, Int.mul_sub, Int.mul_assoc]
    omega
termination_by b.natAbs
decreasing_by exact decrease

theorem pair_compatible_iff (m n a b : Int) :
    (∃ x : Int, m ∣ x - a ∧ n ∣ x - b) ↔ (Int.gcd m n : Int) ∣ b - a := by
  constructor
  · intro exists_x
    obtain ⟨x, left, right⟩ := exists_x
    have difference := Int.dvd_sub (Int.dvd_trans (Int.gcd_dvd_left m n) left)
      (Int.dvd_trans (Int.gcd_dvd_right m n) right)
    rwa [show x - a - (x - b) = b - a by omega] at difference
  · intro divides
    obtain ⟨k, difference⟩ := divides
    obtain ⟨u, v, combination⟩ := bezout m n
    refine ⟨a + m * (u * k), ⟨u * k, by omega⟩, ⟨-(v * k), ?_⟩⟩
    rw [combination, Int.add_mul, Int.mul_assoc, Int.mul_assoc] at difference
    rw [Int.mul_neg]
    omega

theorem zero_modulus_iff (x a : Int) : (0 : Int) ∣ x - a ↔ x = a := by
  simp [Int.sub_eq_zero]

theorem pair_incompatible_iff (m n a b : Int) :
    (¬ ∃ x : Int, m ∣ x - a ∧ n ∣ x - b) ↔
      (b - a) % (Int.gcd m n : Int) ≠ 0 := by
  rw [pair_compatible_iff, Int.dvd_iff_emod_eq_zero]

/-- In a system with a zero modulus, compatibility with its fixed value suffices. -/
theorem fixed_value_system_iff (constraints : List (Int × Int)) (a : Int)
    (fixed : (0, a) ∈ constraints) :
    (∃ x : Int, ∀ c ∈ constraints, c.1 ∣ x - c.2) ↔
      ∀ c ∈ constraints, (Int.gcd 0 c.1 : Int) ∣ c.2 - a := by
  constructor
  · intro solution c member
    obtain ⟨x, satisfies⟩ := solution
    exact (pair_compatible_iff 0 c.1 a c.2).mp ⟨x, satisfies (0, a) fixed, satisfies c member⟩
  · intro compatible
    refine ⟨a, ?_⟩
    intro c member
    obtain ⟨x, zero, divides⟩ := (pair_compatible_iff 0 c.1 a c.2).mpr (compatible c member)
    have same := (zero_modulus_iff x a).mp zero
    simpa only [same] using divides

theorem zero_remainder_iff (x a : Int) : x % 0 = a ↔ x = a := by simp

theorem remainder_iff (x m a : Int) (nonzero : m ≠ 0) :
    x % m = a ↔ 0 ≤ a ∧ a < (m.natAbs : Int) ∧ m ∣ x - a := by
  rw [Int.emod_eq_iff nonzero, ← Int.dvd_neg (a := m) (b := x - a), Int.neg_sub]

/-- The edge relation here contains only equalities for which a proof is available. -/
inductive EqualityRoute (edge : Int → Int → Prop) : Int → Int → Nat → Prop where
  | here : EqualityRoute edge x x 0
  | step : edge x y → EqualityRoute edge y z length → EqualityRoute edge x z (length + 1)

theorem EqualityRoute.same {edge : Int → Int → Prop} {x y : Int} {length : Nat}
    (route : EqualityRoute edge x y length) (sound : ∀ p q, edge p q → p = q) : x = y := by
  induction route with
  | here => rfl
  | step first _ ih => exact (sound _ _ first).trans ih

theorem EqualityRoute.transport {edge : Int → Int → Prop} {x y m a : Int} {length : Nat}
    (route : EqualityRoute edge x y length) (sound : ∀ p q, edge p q → p = q)
    (proof : m ∣ x - a) : m ∣ y - a :=
  route.same sound ▸ proof

end ATPResearch.Theory.IntCongruence
