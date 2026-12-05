import Aesop
import Lean.Elab.Tactic.Grind
import ATPResearch.Search.ListDecomposition

open Lean Elab Tactic in
elab "probe_decomposition" label:str " => " solver:tacticSeq : tactic => do
  let original ← getMainGoal
  let saved ← saveState
  let start ← IO.getNumHeartbeats
  let closed ← withCurrHeartbeats do
    try
      evalTactic solver
      pure (← getUnsolvedGoals).isEmpty
    catch _ => pure false
  let work := (← IO.getNumHeartbeats) - start
  let proof ← instantiateMVars (mkMVar original)
  let closed := closed && !proof.hasMVar
  saved.restore
  logInfo m!"{label.getString}: closed={closed} raw heartbeats={work}"

open Lean Elab Tactic in
elab "compare_decomposition" : tactic => do
  evalTactic (← `(tactic| probe_decomposition "aesop" => aesop))
  evalTactic (← `(tactic| probe_decomposition "grind" => grind))
  evalTactic (← `(tactic| probe_decomposition "direct" => apply List.append_of_mem; assumption))
  evalTactic (← `(tactic| probe_decomposition "membership" =>
    apply List.append_of_mem
    solve_by_elim (maxDepth := 8)
      [List.mem_cons_self, List.mem_cons_of_mem, List.mem_append_left, List.mem_append_right]))
  evalTactic (← `(tactic| probe_decomposition "structural" => list_decomposition))

set_option maxHeartbeats 200000

theorem directMembership {α : Type} {x : α} {xs : List α} (h : x ∈ xs) :
    ∃ pre suf : List α, xs = pre ++ x :: suf := by
  compare_decomposition
  list_decomposition

theorem occurrenceOnLeft {α : Type} {x : α} {xs ys zs : List α} (h : x ∈ xs) :
    ∃ pre suf : List α, (xs ++ ys) ++ zs = pre ++ x :: suf := by
  compare_decomposition
  list_decomposition

theorem occurrenceOnRight {α : Type} {x y : α} {xs ys zs : List α} (h : x ∈ ys) :
    ∃ pre suf : List α, xs ++ (y :: ys) ++ zs = pre ++ x :: suf := by
  compare_decomposition
  list_decomposition

theorem occurrenceAtHead {α : Type} (x : α) (xs ys : List α) :
    ∃ pre suf : List α, xs ++ (x :: ys) = pre ++ x :: suf := by
  compare_decomposition
  list_decomposition

theorem occurrenceAtIndex {α : Type} {xs : List α} {i : Nat} (h : i < xs.length) :
    ∃ pre suf : List α, pre.length = i ∧ xs = pre ++ xs[i] :: suf := by
  compare_decomposition
  list_decomposition

-- Published boundary: choose a prefix that does not contain a duplicate of x.
example {α : Type} [DecidableEq α] {x : α} {xs : List α} (h : x ∈ xs) :
    ∃ pre suf : List α, x ∉ pre ∧ xs = pre ++ x :: suf := by
  compare_decomposition
  fail_if_success list_decomposition
  obtain ⟨pre, suf, hsplit, hpre⟩ := List.eq_append_cons_of_mem h
  exact ⟨pre, suf, hpre, hsplit⟩

-- A membership premise about a different list supplies no split.
example : ¬ (∃ pre suf : List Nat, [] = pre ++ 1 :: suf) := by
  intro h
  obtain ⟨pre, suf, split⟩ := h
  cases pre <;> simp at split

example (xs : List Nat) (_h : 1 ∈ xs) : True := by
  fail_if_success
    have : ∃ pre suf : List Nat, [] = pre ++ 1 :: suf := by list_decomposition
  trivial

#print axioms directMembership
#print axioms occurrenceOnLeft
#print axioms occurrenceOnRight
#print axioms occurrenceAtHead
#print axioms occurrenceAtIndex
