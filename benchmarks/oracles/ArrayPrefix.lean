import ATPResearch.Benchmark.EquationalArrayPrefixCases

open ATPResearch.EquationalArrayPrefixCases

namespace ArrayPrefixOracle

private theorem copyAux_returns_original (original xs : List α) (out : Array α) :
    copyAux original out xs = original := by
  induction xs generalizing out with
  | nil => rfl
  | cons x xs ih => exact ih (out.push x)

theorem copy_eq : ∀ (α : Type) (xs : List α), copied xs = xs := by
  intro α xs
  exact copyAux_returns_original xs xs #[]

private theorem takeSmallAux_spec (xs : List Nat) (out : Array Nat) :
    takeSmallAux out xs = out.toList ++ xs.takeWhile small := by
  induction xs generalizing out with
  | nil => simp [takeSmallAux]
  | cons x xs ih =>
    by_cases keep : small x = true <;>
      simp [takeSmallAux, keep, ih, Array.toList_push, List.append_assoc]

theorem prefix_eq : ∀ xs : List Nat, xs.takeWhile small = takeSmall xs := by
  intro xs
  simpa [takeSmall] using (takeSmallAux_spec xs #[]).symm

theorem prefix_ne_filter : ¬ (∀ xs : List Nat, takeSmall xs = xs.filter small) := by
  intro h
  have different : takeSmall [3, 1] ≠ ([3, 1] : List Nat).filter small := by decide
  exact different (h [3, 1])

end ArrayPrefixOracle
