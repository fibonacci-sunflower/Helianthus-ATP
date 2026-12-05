import ATPResearch.Benchmark.EquationalOptionOffsetCases

open ATPResearch.EquationalOptionOffsetCases

namespace OptionOffsetOracle

private theorem slot_aux (keep : α → Bool) (xs : List α) (offset : Nat) :
    slotAux keep offset xs = (slotSpec keep xs).map (offset + ·) := by
  induction xs generalizing offset with
  | nil => rfl
  | cons x xs ih =>
    cases found : keep x with
    | true => simp [slotAux, slotSpec, found]
    | false =>
      cases tail : slotSpec keep xs <;>
        simp [slotAux, slotSpec, found, ih, tail, Nat.add_comm, Nat.add_left_comm]

theorem slot_eq : ∀ (elem : Type) (keep : elem → Bool) (xs : List elem),
    slotSpec keep xs = slot keep xs := by
  intro elem keep xs
  simpa [slot] using (slot_aux keep xs 0).symm

private theorem first_false_aux (xs : List Bool) (offset : Nat) :
    firstFalseAux xs offset = (firstFalse xs).map (offset + ·) := by
  induction xs generalizing offset with
  | nil => rfl
  | cons flag xs ih =>
    cases flag with
    | false => rfl
    | true =>
      cases tail : firstFalse xs <;>
        simp [firstFalseAux, firstFalse, ih, tail, Nat.succ_eq_add_one, Nat.add_assoc]

theorem first_false_eq : ∀ xs : List Bool, firstFalseAux xs 0 = firstFalse xs := by
  intro xs
  simpa using first_false_aux xs 0

theorem first_false_ne_succ : ¬ (∀ xs : List Bool, firstFalseAux xs 0 = (firstFalse xs).map Nat.succ) := by
  intro h
  have different : firstFalseAux [false] 0 ≠ (firstFalse [false]).map Nat.succ := by decide
  exact different (h [false])

end OptionOffsetOracle
