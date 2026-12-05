import ATPResearch.Benchmark.ListIndexDecompositionCases

open Lean Elab Tactic in
elab "compare_offsets" : tactic => do
  evalTactic (← `(tactic| probe_index "canonical" => list_index_decomposition))
  evalTactic (← `(tactic| probe_index "arithmetic" => list_index_decomposition_arith))

set_option maxHeartbeats 200000

theorem canonicalOffset {α : Type} (xs ys : List α) (j : Nat) (h : j < ys.length) :
    ∃ pre suf : List α, pre.length = xs.length + j ∧ xs ++ ys = pre ++ ys[j] :: suf := by
  compare_offsets
  list_index_decomposition_arith

theorem canonicalLeftOffset {α : Type} (xs ys : List α) (j : Nat) (h : j < xs.length) :
    ∃ pre suf : List α, pre.length = j ∧ xs ++ ys = pre ++ xs[j] :: suf := by
  compare_offsets
  list_index_decomposition_arith

theorem canonicalPlainOffset {α : Type} (xs : List α) (j : Nat) (h : j < xs.length) :
    ∃ pre suf : List α, pre.length = j ∧ xs = pre ++ xs[j] :: suf := by
  compare_offsets
  list_index_decomposition_arith

theorem reversedOffset {α : Type} (xs ys : List α) (j : Nat) (h : j < ys.length) :
    ∃ pre suf : List α, pre.length = j + xs.length ∧ xs ++ ys = pre ++ ys[j] :: suf := by
  compare_offsets
  list_index_decomposition_arith

theorem flattenedOffset {α : Type} (xs ys zs : List α) (j : Nat) (h : j < zs.length) :
    ∃ pre suf : List α,
      pre.length = (xs.length + ys.length) + j ∧ xs ++ (ys ++ zs) = pre ++ zs[j] :: suf := by
  compare_offsets
  list_index_decomposition_arith

theorem nestedOffset {α : Type} (xs ys zs : List α) (j : Nat) (h : j < ys.length) :
    ∃ pre suf : List α,
      pre.length = j + xs.length ∧ (xs ++ ys) ++ zs = pre ++ ys[j] :: suf := by
  compare_offsets
  list_index_decomposition_arith

-- The same element expression can name several occurrences.
theorem repeatedOperand {α : Type} (xs : List α) (j : Nat) (h : j < xs.length) :
    ∃ pre suf : List α,
      pre.length = j + (xs.length + xs.length) ∧ (xs ++ xs) ++ xs = pre ++ xs[j] :: suf := by
  compare_offsets
  fail_if_success list_index_decomposition_arith
  simpa only [List.length_append, Nat.add_comm] using rightAppend (xs ++ xs) xs j h

-- The arithmetic route must reject the off-by-one prefix on this concrete list.
example : ¬ (∃ pre suf : List Nat, pre.length = 2 ∧ [10] ++ ([20] ++ []) = pre ++ ([20] : List Nat)[0] :: suf) := by
  fail_if_success
    have : ∃ pre suf : List Nat,
        pre.length = 2 ∧ [10] ++ ([20] ++ []) = pre ++ ([20] : List Nat)[0] :: suf := by
      compare_offsets
      list_index_decomposition_arith
  rintro ⟨pre, suf, len, split⟩
  have lengths := congrArg List.length split
  simp only [List.length_append, List.length_cons, List.length_nil] at lengths
  omega

#print axioms canonicalOffset
#print axioms reversedOffset
#print axioms flattenedOffset
#print axioms nestedOffset
#print axioms canonicalLeftOffset
#print axioms canonicalPlainOffset
#print axioms repeatedOperand
