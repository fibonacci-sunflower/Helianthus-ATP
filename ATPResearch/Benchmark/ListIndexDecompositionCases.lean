import ATPResearch.Search.ListDecomposition

open Lean Elab Tactic in
elab "probe_index" label:str " => " solver:tacticSeq : tactic => do
  let original ← getMainGoal
  let saved ← saveState
  let start ← IO.getNumHeartbeats
  let closed ← withCurrHeartbeats <| withoutRecover do
    try
      evalTactic solver
      pure (← getUnsolvedGoals).isEmpty
    catch _ => pure false
  let work := (← IO.getNumHeartbeats) - start
  let proof ← instantiateMVars (mkMVar original)
  saved.restore
  logInfo m!"{label.getString}: closed={closed && !proof.hasMVar && !proof.hasSorry} raw heartbeats={work}"

open Lean Elab Tactic in
elab "compare_index" " => " direct:tacticSeq : tactic => do
  evalTactic (← `(tactic| probe_index "frozen" => list_decomposition))
  evalTactic (← `(tactic| probe_index "membership" => apply List.append_of_mem))
  evalTactic (← `(tactic| probe_index "direct" => $direct))
  evalTactic (← `(tactic| probe_index "transport" => list_index_decomposition))

set_option maxHeartbeats 200000

private theorem takeDrop {α : Type u} (xs : List α) (i : Nat) (h : i < xs.length) :
    ∃ pre suf : List α, pre.length = i ∧ xs = pre ++ xs[i] :: suf := by
  refine ⟨xs.take i, xs.drop (i + 1), List.length_take_of_le (Nat.le_of_lt h), ?_⟩
  rw [← List.drop_eq_getElem_cons h, List.take_append_drop]

theorem alias {α : Type} (xs : List α) (i j : Nat) (h : j < xs.length) (same : i = j) :
    ∃ pre suf : List α, pre.length = i ∧ xs = pre ++ xs[j] :: suf := by
  compare_index =>
    subst i
    exact takeDrop xs j h
  list_index_decomposition

theorem arithmeticAlias {α : Type} (xs : List α) (i j : Nat)
    (h : j < xs.length) (same : j + 1 = i + 1) :
    ∃ pre suf : List α, pre.length = i ∧ xs = pre ++ xs[j] :: suf := by
  compare_index =>
    have eq : i = j := by omega
    subst i
    exact takeDrop xs j h
  list_index_decomposition

theorem leftAppend {α : Type} (xs ys : List α) (i : Nat) (h : i < xs.length) :
    ∃ pre suf : List α, pre.length = i ∧ xs ++ ys = pre ++ xs[i] :: suf := by
  compare_index =>
    have bound : i < (xs ++ ys).length := by rw [List.length_append]; omega
    simpa only [List.getElem_append_left h] using takeDrop (xs ++ ys) i bound
  list_index_decomposition

theorem rightAppend {α : Type} (xs ys : List α) (j : Nat) (h : j < ys.length) :
    ∃ pre suf : List α, pre.length = xs.length + j ∧ xs ++ ys = pre ++ ys[j] :: suf := by
  compare_index =>
    have bound : xs.length + j < (xs ++ ys).length := by rw [List.length_append]; omega
    have side : xs.length ≤ xs.length + j := by omega
    simpa only [List.getElem_append_right side, Nat.add_sub_cancel_left] using
      takeDrop (xs ++ ys) (xs.length + j) bound
  list_index_decomposition

theorem plainIndex {α : Type} (xs : List α) (i : Nat) (h : i < xs.length) :
    ∃ pre suf : List α, pre.length = i ∧ xs = pre ++ xs[i] :: suf := by
  compare_index => exact takeDrop xs i h
  list_index_decomposition

-- Same index as rightAppend, expressed with the opposite addition order.
theorem reorderedOffset {α : Type} (xs ys : List α) (j : Nat) (h : j < ys.length) :
    ∃ pre suf : List α, pre.length = j + xs.length ∧ xs ++ ys = pre ++ ys[j] :: suf := by
  compare_index =>
    have bound : j + xs.length < (xs ++ ys).length := by rw [List.length_append]; omega
    simpa only [← List.getElem_append_right' xs h] using takeDrop (xs ++ ys) (j + xs.length) bound
  fail_if_success list_index_decomposition
  simpa only [Nat.add_comm] using rightAppend xs ys j h

-- A bound on the index alone does not establish the requested prefix length.
example : True := by
  fail_if_success
    have : ∃ pre suf : List Nat, pre.length = 1 ∧ [7] = pre ++ [7][0] :: suf := by
      list_index_decomposition
  trivial

example : ¬ (∃ pre suf : List Nat, pre.length = 1 ∧ [7] = pre ++ [7][0] :: suf) := by
  rintro ⟨pre, suf, len, split⟩
  have lengths := congrArg List.length split
  simp only [List.length_cons, List.length_nil, List.length_append] at lengths
  omega

#print axioms alias
#print axioms arithmeticAlias
#print axioms leftAppend
#print axioms rightAppend
#print axioms plainIndex
