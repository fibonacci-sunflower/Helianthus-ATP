import ATPResearch.Benchmark.ListIndexDecompositionCases

open Lean Meta Elab Tactic in
elab "compare_routes" : tactic => do
  evalTactic (← `(tactic| probe_index "two-stage" => list_index_decomposition_arith))
  evalTactic (← `(tactic| probe_index "routed" => list_index_decomposition_routed))

open Lean Meta Elab Tactic in
elab "compare_route_claim" claim:term : tactic => do
  let goals ← getGoals
  let type ← elabTerm claim (some (mkSort .zero))
  let target ← mkFreshExprSyntheticOpaqueMVar type
  setGoals [target.mvarId!]
  evalTactic (← `(tactic| compare_routes))
  setGoals goals

set_option maxHeartbeats 200000

theorem routedCanonical {α : Type} (xs ys : List α) (j : Nat) (h : j < ys.length) :
    ∃ pre suf : List α, pre.length = xs.length + j ∧ xs ++ ys = pre ++ ys[j] :: suf := by
  compare_routes
  list_index_decomposition_routed

theorem routedRepeatedLast {α : Type} (xs : List α) (j : Nat) (h : j < xs.length) :
    ∃ pre suf : List α,
      pre.length = j + (xs.length + xs.length) ∧ (xs ++ xs) ++ xs = pre ++ xs[j] :: suf := by
  compare_routes
  list_index_decomposition_routed

theorem routedRepeatedMiddle {α : Type} (xs : List α) (j : Nat) (h : j < xs.length) :
    ∃ pre suf : List α,
      pre.length = j + xs.length ∧ xs ++ (xs ++ xs) = pre ++ xs[j] :: suf := by
  compare_routes
  list_index_decomposition_routed

theorem routedNested {α : Type} (ws xs ys zs : List α) (j : Nat) (h : j < ys.length) :
    ∃ pre suf : List α, pre.length = j + ws.length ∧ ws ++ ((ys ++ xs) ++ zs) = pre ++ ys[j] :: suf := by
  compare_routes
  list_index_decomposition_routed

-- Offset 2 exceeds every possible prefix before an element of this two-element list.
example : ¬ (∃ pre suf : List Nat, pre.length = 2 ∧ [10] ++ ([20] ++ []) = pre ++ ([20] : List Nat)[0] :: suf) := by
  compare_route_claim (∃ pre suf : List Nat,
    pre.length = 2 ∧ [10] ++ ([20] ++ []) = pre ++ ([20] : List Nat)[0] :: suf)
  fail_if_success
    have : ∃ pre suf : List Nat, pre.length = 2 ∧ [10] ++ ([20] ++ []) = pre ++ ([20] : List Nat)[0] :: suf := by
      list_index_decomposition_routed
  rintro ⟨pre, suf, len, split⟩
  have lengths := congrArg List.length split
  simp only [List.length_append, List.length_cons, List.length_nil] at lengths
  omega

#print axioms routedCanonical
#print axioms routedRepeatedLast
#print axioms routedRepeatedMiddle
#print axioms routedNested
