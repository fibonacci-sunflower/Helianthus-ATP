import ATPResearch.Benchmark.EquationalExternalRefutationCases

open ATPResearch.EquationalExternalRefutationCases

namespace ExternalRefutationOracle

private theorem length_aux (xs : List Nat) (n : Nat) :
    lengthAux xs n = n + xs.length := by
  induction xs generalizing n with
  | nil => simp [lengthAux]
  | cons x xs ih =>
    simp only [lengthAux, ih, List.length_cons]
    omega

theorem length_eq : ∀ xs : List Nat, lengthAux xs 0 = xs.length := by
  intro xs
  simpa using length_aux xs 0

theorem length_ne_sum : ¬ (∀ xs : List Nat, lengthAux xs 0 = xs.sum) := by
  intro h
  have bad : lengthAux [0] 0 ≠ ([0] : List Nat).sum := by decide
  exact bad (h [0])

private theorem index_aux (xs : List Nat) (i : Nat) :
    firstIndexAux xs i = (firstIndex xs).map (i + ·) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    by_cases one : isOne x = true
    · simp [firstIndexAux, firstIndex, one]
    · cases rest : firstIndex xs <;>
        simp [firstIndexAux, firstIndex, one, ih, rest, Nat.succ_eq_add_one,
          Nat.add_comm, Nat.add_left_comm]

theorem index_eq : ∀ xs : List Nat, firstIndexAux xs 0 = firstIndex xs := by
  intro xs
  simpa using index_aux xs 0

theorem index_ne_value : ¬ (∀ xs : List Nat, firstIndexAux xs 0 = xs.find? isOne) := by
  intro h
  have bad : firstIndexAux [1] 0 ≠ ([1] : List Nat).find? isOne := by decide
  exact bad (h [1])

private theorem prefix_aux (original xs : List Nat) (out : Array Nat)
    (shape : original = out.toList ++ xs) :
    takePositiveAux original xs out = out.toList ++ xs.takeWhile positive := by
  induction xs generalizing out with
  | nil => simpa [takePositiveAux] using shape
  | cons x xs ih =>
    by_cases keep : positive x = true
    · have pushed : original = (out.push x).toList ++ xs := by
        simpa [Array.toList_push, List.append_assoc] using shape
      simp [takePositiveAux, keep, ih _ pushed, Array.toList_push, List.append_assoc]
    · simp [takePositiveAux, keep]

theorem prefix_eq : ∀ xs : List Nat, takePositive xs = xs.takeWhile positive := by
  intro xs
  simpa [takePositive] using prefix_aux xs xs #[] (by simp)

theorem prefix_ne_filter : ¬ (∀ xs : List Nat, takePositive xs = xs.filter positive) := by
  intro h
  have bad : takePositive [0, 1] ≠ ([0, 1] : List Nat).filter positive := by decide
  exact bad (h [0, 1])

theorem leaves_eq : ∀ t : SExp, countLeaves t = (fringe t).length := by
  intro t
  induction t <;> simp [countLeaves, fringe, *]

theorem fringe_ne_reverse : ¬ (∀ t : SExp, fringe t = (fringe t).reverse) := by
  intro h
  have bad : fringe (.pair (.atom 0) (.atom 1)) ≠
      (fringe (.pair (.atom 0) (.atom 1))).reverse := by decide
  exact bad (h (.pair (.atom 0) (.atom 1)))

end ExternalRefutationOracle
