import Init.Data.List.TakeDrop
import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.SolveByElim

namespace ATPResearch.ListDecomposition

private theorem indexed {α : Type u} {xs : List α} {i : Nat} (inBounds : i < xs.length) :
    ∃ pre suf : List α, pre.length = i ∧ xs = pre ++ xs[i] :: suf := by
  refine ⟨xs.take i, xs.drop (i + 1), List.length_take_of_le (Nat.le_of_lt inBounds), ?_⟩
  rw [← List.drop_eq_getElem_cons inBounds, List.take_append_drop]

private theorem appendLeft {α : Type u} {x : α} {xs ys : List α}
    (split : ∃ pre suf : List α, xs = pre ++ x :: suf) :
    ∃ pre suf : List α, xs ++ ys = pre ++ x :: suf := by
  obtain ⟨pre, suf, rfl⟩ := split
  exact ⟨pre, suf ++ ys, by rw [List.append_assoc, List.cons_append]⟩

private theorem appendRight {α : Type u} {x : α} {xs ys : List α}
    (split : ∃ pre suf : List α, ys = pre ++ x :: suf) :
    ∃ pre suf : List α, xs ++ ys = pre ++ x :: suf := by
  obtain ⟨pre, suf, rfl⟩ := split
  exact ⟨xs ++ pre, suf, by rw [List.append_assoc]⟩

private theorem consTail {α : Type u} {x y : α} {xs : List α}
    (split : ∃ pre suf : List α, xs = pre ++ x :: suf) :
    ∃ pre suf : List α, y :: xs = pre ++ x :: suf := by
  obtain ⟨pre, suf, rfl⟩ := split
  exact ⟨y :: pre, suf, rfl⟩

private theorem consHead {α : Type u} {x : α} {xs : List α} :
    ∃ pre suf : List α, x :: xs = pre ++ x :: suf :=
  ⟨[], xs, rfl⟩

/-- Search for a split at a known occurrence or an in-bounds index. -/
macro "list_decomposition" : tactic =>
  `(tactic| first
    | apply indexed <;> assumption
    | solve_by_elim (maxDepth := 8) [List.append_of_mem, consHead, consTail, appendLeft, appendRight])

private theorem indexedAlias {α : Type u} {xs : List α} {i j : Nat}
    (inBounds : j < xs.length) (same : i = j) :
    ∃ pre suf : List α, pre.length = i ∧ xs = pre ++ xs[j] :: suf := by
  subst i
  exact indexed inBounds

private theorem indexedLiftLeft {α : Type u} {xs ys : List α} {x : α} {i : Nat}
    (witness : ∃ pre suf : List α, pre.length = i ∧ xs = pre ++ x :: suf) :
    ∃ pre suf : List α, pre.length = i ∧ xs ++ ys = pre ++ x :: suf := by
  obtain ⟨pre, suf, length, split⟩ := witness
  refine ⟨pre, suf ++ ys, length, ?_⟩
  exact (congrArg (· ++ ys) split).trans (by rw [List.append_assoc, List.cons_append])

private theorem indexedLiftRight {α : Type u} {xs ys : List α} {x : α} {j : Nat}
    (witness : ∃ pre suf : List α, pre.length = j ∧ ys = pre ++ x :: suf) :
    ∃ pre suf : List α, pre.length = xs.length + j ∧ xs ++ ys = pre ++ x :: suf := by
  obtain ⟨pre, suf, length, split⟩ := witness
  refine ⟨xs ++ pre, suf, by rw [List.length_append, length], ?_⟩
  exact (congrArg (xs ++ ·) split).trans (List.append_assoc ..).symm

private theorem indexedAppendLeft {α : Type u} {xs ys : List α} {i : Nat}
    (inBounds : i < xs.length) :
    ∃ pre suf : List α, pre.length = i ∧ xs ++ ys = pre ++ xs[i] :: suf :=
  indexedLiftLeft (indexed inBounds)

private theorem indexedAppendRight {α : Type u} {xs ys : List α} {j : Nat}
    (inBounds : j < ys.length) :
    ∃ pre suf : List α, pre.length = xs.length + j ∧ xs ++ ys = pre ++ ys[j] :: suf :=
  indexedLiftRight (indexed inBounds)

/-- Transport an indexed split through an index equality or either side of an append. -/
macro "list_index_decomposition" : tactic =>
  `(tactic| first
    | apply indexed <;> assumption
    | apply indexedAlias <;> first | assumption | omega
    | apply indexedAppendLeft <;> assumption
    | apply indexedAppendRight <;> assumption)

private theorem indexedReposition {α : Type u} {xs : List α} {x : α} {position requested : Nat}
    (witness : ∃ pre suf : List α, pre.length = position ∧ xs = pre ++ x :: suf)
    (same : position = requested) :
    ∃ pre suf : List α, pre.length = requested ∧ xs = pre ++ x :: suf := by
  subst requested
  exact witness

/-- Try the canonical rules first, then check the position of a nested split arithmetically. -/
macro "list_index_decomposition_arith" : tactic =>
  `(tactic| first
    | list_index_decomposition
    | apply indexedReposition
      · solve_by_elim (maxDepth := 8) only [*, indexed, indexedLiftLeft, indexedLiftRight]
      · try simp only [List.length_append]
        omega)

/-- The first goal is the witness, and the second checks the selected occurrence. -/
syntax "search_list_offset" num : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| search_list_offset $fuel:num) => withoutRecover do
    let finish ← `(tacticSeq|
      apply indexed
      all_goals first
        | assumption
        | try simp only [List.length_append]
          omega)
    if fuel.getNat == 0 then
      evalTactic finish
    else
      let next := Syntax.mkNumLit (toString (fuel.getNat - 1))
      evalTactic (← `(tacticSeq| first
        | $finish
        | apply indexedLiftLeft
          search_list_offset $next:num
        | apply indexedLiftRight
          search_list_offset $next:num))

/-- Backtrack over append routes when the requested offset rejects an occurrence. -/
macro "list_index_decomposition_routed" : tactic =>
  `(tactic| first
    | list_index_decomposition
    | focus
        apply indexedReposition
        search_list_offset 7)

end ATPResearch.ListDecomposition
