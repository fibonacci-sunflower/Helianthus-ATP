import Init.Data.Array.Lemmas
import Init.Data.List.Nat.Basic
import Init.Data.List.TakeDrop
import Init.Data.Option.Lemmas

namespace ATPResearch.Theory.Equational

/-- Associativity supplies the strengthened induction hypothesis for a list fold. -/
theorem accumulator_of_equations {α : Type u} {β : Type v}
    (combine : β → β → β) (identity : β) (contribution : α → β)
    (loop : List α → β → β) (spec : List α → β)
    (associate : ∀ a b c, combine (combine a b) c = combine a (combine b c))
    (rightIdentity : ∀ a, combine a identity = a)
    (loopNil : ∀ acc, loop [] acc = acc)
    (loopCons : ∀ x xs acc, loop (x :: xs) acc = loop xs (combine acc (contribution x)))
    (specNil : spec [] = identity)
    (specCons : ∀ x xs, spec (x :: xs) = combine (contribution x) (spec xs)) :
    ∀ xs acc, loop xs acc = combine acc (spec xs) := by
  intro xs
  induction xs with
  | nil =>
    intro acc
    rw [loopNil, specNil, rightIdentity]
  | cons x xs ih =>
    intro acc
    rw [loopCons, ih, specCons, associate]

/-- The decomposition premise survives consuming a head and pushing it onto the buffer. -/
theorem array_shape_push {α : Type u} {original xs : List α} {out : Array α} {x : α}
    (shape : original = out.toList ++ x :: xs) : original = (out.push x).toList ++ xs := by
  simpa only [Array.toList_push, List.append_assoc, List.singleton_append] using shape

/-- The same invariant covers returning the buffer or returning the original list on exhaustion. -/
theorem array_prefix_of_equations {α : Type u} (keep : α → Bool) (original : List α)
    (loop : List α → Array α → List α)
    (loopNil : ∀ out, original = out.toList → loop [] out = out.toList)
    (loopCons : ∀ x xs out,
      loop (x :: xs) out = if keep x then loop xs (out.push x) else out.toList) :
    ∀ xs out, original = out.toList ++ xs → loop xs out = out.toList ++ xs.takeWhile keep := by
  intro xs
  induction xs with
  | nil =>
    intro out shape
    simpa only [List.takeWhile_nil, List.append_nil] using
      (loopNil out (by simpa only [List.append_nil] using shape))
  | cons x xs ih =>
    intro out shape
    by_cases retained : keep x = true
    · rw [loopCons, ite_eq_left retained, ih _ (array_shape_push shape), List.takeWhile_cons_of_pos retained]
      simp only [Array.toList_push, List.append_assoc, List.singleton_append]
    · rw [loopCons, ite_eq_right retained, List.takeWhile_cons_of_neg retained, List.append_nil]

/-- A loop that returns the buffer on exhaustion needs no original-list premise. -/
theorem array_view_of_equations {α : Type u} (keep : α → Bool)
    (loop : List α → Array α → List α)
    (loopNil : ∀ out, loop [] out = out.toList)
    (loopCons : ∀ x xs out,
      loop (x :: xs) out = if keep x then loop xs (out.push x) else out.toList)
    (xs : List α) (out : Array α) : loop xs out = out.toList ++ xs.takeWhile keep :=
  array_prefix_of_equations keep (out.toList ++ xs) loop (fun out _ => loopNil out)
    loopCons xs out rfl

/-- Starting with the original input and an empty buffer discharges the premise. -/
theorem array_prefix_at_empty {α : Type u} (keep : α → Bool) (xs : List α)
    (loop : List α → Array α → List α)
    (invariant : ∀ suffix out, xs = out.toList ++ suffix →
      loop suffix out = out.toList ++ suffix.takeWhile keep) :
    loop xs #[] = xs.takeWhile keep := by
  simpa using invariant xs #[] (by simp)

/-- Shifting by the step and then by the current offset composes for every tail result. -/
theorem option_shift_compose (result : Option Nat) (offset step : Nat) :
    (result.map (step + ·)).map (offset + ·) = result.map ((offset + step) + ·) := by
  rw [Option.map_map]
  simp only [Function.comp_def, Nat.add_assoc]

/-- A guarded optional-index loop whose test and step depend on the element. -/
theorem option_offset_of_equations {α : Type u} (hit : α → Bool) (base stride : α → Nat)
    (loop : List α → Nat → Option Nat) (spec : List α → Option Nat)
    (loopNil : ∀ offset, loop [] offset = none)
    (loopCons : ∀ x xs offset, loop (x :: xs) offset =
      if hit x then some (offset + base x) else loop xs (offset + stride x))
    (specNil : spec [] = none)
    (specCons : ∀ x xs, spec (x :: xs) =
      if hit x then some (base x) else (spec xs).map (stride x + ·)) :
    ∀ xs offset, loop xs offset = (spec xs).map (offset + ·) := by
  intro xs
  induction xs with
  | nil =>
    intro offset
    rw [loopNil, specNil, Option.map_none]
  | cons x xs ih =>
    intro offset
    rw [loopCons, specCons]
    by_cases found : hit x = true
    · simp only [ite_eq_left found, Option.map_some]
    · simp only [ite_eq_right found, ih, option_shift_compose]

/-- An optional shift invariant proves the original zero-seeded goal. -/
theorem option_offset_at_zero {α : Type u} (loop : List α → Nat → Option Nat)
    (spec : List α → Option Nat)
    (invariant : ∀ xs offset, loop xs offset = (spec xs).map (offset + ·)) (xs : List α) :
    loop xs 0 = spec xs := by
  simpa only [Nat.zero_add, Option.map_id_apply'] using invariant xs 0

/-- A refutation needs a disequality at the original seed. -/
theorem refute_of_instance {α : Type u} {β : Type v} {lhs rhs : α → β} (input : α)
    (different : lhs input ≠ rhs input) : ¬ (∀ x, lhs x = rhs x) :=
  fun claim => different (claim input)

/-- A bounded set of probes can miss an exceptional input to a Nat equation. -/
theorem finite_probes_can_miss (probes : List Nat) :
    ∃ missed : Nat, (∀ n ∈ probes, (if n = missed then 1 else 0 : Nat) = 0) ∧
      ¬ (∀ n, (if n = missed then 1 else 0 : Nat) = 0) := by
  let missed := probes.max?.getD 0 + 1
  refine ⟨missed, ?_, ?_⟩
  · intro n seen
    have below : n < missed := Nat.lt_succ_of_le (List.le_max?_getD_of_mem seen)
    exact ite_eq_right (Nat.ne_of_lt below)
  · intro claim
    simpa using claim missed

end ATPResearch.Theory.Equational
