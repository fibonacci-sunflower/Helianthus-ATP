import Lean

namespace IntDivisibilityTransferOracle

theorem germain (a b : Int) :
    (4 : Int) ∣ (a^2 + 2 * a * b + 2 * b^2) * (a^2 - 2 * a * b + 2 * b^2) - a^4 := by
  refine ⟨b^4, ?_⟩
  grind only

theorem multinomial_cube (a b c : Int) : (3 : Int) ∣ (a + b + c)^3 - a^3 - b^3 - c^3 := by
  refine ⟨a * b * (a + b) + b * c * (b + c) + c * a * (c + a) + 2 * a * b * c, ?_⟩
  grind only

theorem multinomial_quartic (a b c : Int) :
    (12 : Int) ∣ (a + b + c)^4 - (a + b)^4 - (a + c)^4 - (b + c)^4 + a^4 + b^4 + c^4 := by
  refine ⟨a * b * c * (a + b + c), ?_⟩
  grind only

theorem fourth_difference (x : Int) :
    (24 : Int) ∣ (x + 4)^4 - 4 * (x + 3)^4 + 6 * (x + 2)^4 - 4 * (x + 1)^4 + x^4 := by
  refine ⟨1, ?_⟩
  grind only

theorem false_modulus : ¬ (∀ a b c : Int, (9 : Int) ∣ (a + b + c)^3 - a^3 - b^3 - c^3) := by
  intro h
  exact (by decide : ¬ (9 : Int) ∣ 24) (h 1 1 1)

theorem fermat_cube (x : Int) : (3 : Int) ∣ x^3 - x := by
  let q := x / 3
  have casesMod : x = 3 * q ∨ x = 3 * q + 1 ∨ x = 3 * q + 2 := by
    dsimp [q]
    omega
  have zero (k : Int) : (3 : Int) ∣ (3 * k)^3 - 3 * k := by
    refine ⟨9 * k^3 - k, ?_⟩
    grind only
  have one (k : Int) : (3 : Int) ∣ (3 * k + 1)^3 - (3 * k + 1) := by
    refine ⟨9 * k^3 + 9 * k^2 + 2 * k, ?_⟩
    grind only
  have two (k : Int) : (3 : Int) ∣ (3 * k + 2)^3 - (3 * k + 2) := by
    refine ⟨9 * k^3 + 18 * k^2 + 11 * k + 2, ?_⟩
    grind only
  rcases casesMod with h | h | h
  · exact h ▸ zero q
  · exact h ▸ one q
  · exact h ▸ two q

theorem cube_congruence (d x y : Int) (h : d ∣ x - y) : d ∣ x^3 - y^3 := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k * (x*x + x*y + y*y), ?_⟩
  calc
    x^3 - y^3 = (x - y) * (x*x + x*y + y*y) := by grind only
    _ = d * (k * (x*x + x*y + y*y)) := by rw [hk, Int.mul_assoc]

end IntDivisibilityTransferOracle
