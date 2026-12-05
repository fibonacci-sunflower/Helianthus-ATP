import Init.Data.List.TakeDrop
import Lean.Elab.Tactic.Omega

namespace ATPResearch.Theory.ListDecomposition

/-- The append structure is preserved even when two operands denote the same list. -/
inductive Tree (α : Type u) where
  | leaf (values : List α)
  | append (left right : Tree α)

def Tree.values : Tree α → List α
  | .leaf xs => xs
  | .append left right => left.values ++ right.values

/-- An occurrence of an operand, with its starting offset and a bound on append steps. -/
inductive Route : Tree α → Nat → List α → Nat → Prop where
  | here : Route tree fuel tree.values 0
  | left : Route left fuel operand offset → Route (.append left right) (fuel + 1) operand offset
  | right : Route right fuel operand offset →
      Route (.append left right) (fuel + 1) operand (left.values.length + offset)

/-- Offsets are kept even when multiple candidates have equal operand lists. -/
def candidates (tree : Tree α) (fuel : Nat) : List (List α × Nat) :=
  (tree.values, 0) :: match fuel, tree with
    | n + 1, .append left right =>
      candidates left n ++ (candidates right n).map (fun (xs, offset) => (xs, left.values.length + offset))
    | _, _ => []

theorem Route.mem_candidates (route : Route tree fuel operand offset) :
    (operand, offset) ∈ candidates tree fuel := by
  induction route with
  | @here tree fuel => cases tree <;> cases fuel <;> simp [candidates]
  | left route ih =>
    rw [candidates]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ ih)
  | right route ih =>
    rw [candidates]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩))

theorem route_of_mem_candidates {tree : Tree α} {fuel offset : Nat} {operand : List α}
    (member : (operand, offset) ∈ candidates tree fuel) : Route tree fuel operand offset := by
  induction fuel generalizing tree operand offset with
  | zero =>
    simp [candidates] at member
    obtain ⟨rfl, rfl⟩ := member
    exact .here
  | succ n ih =>
    cases tree with
    | leaf xs =>
      simp [candidates] at member
      obtain ⟨rfl, rfl⟩ := member
      exact .here
    | append left right =>
      rw [candidates, List.mem_cons, List.mem_append] at member
      rcases member with h | h | h
      · cases h
        exact .here
      · exact .left (ih h)
      · obtain ⟨⟨xs, position⟩, inRight, h⟩ := List.mem_map.mp h
        cases h
        exact .right (ih inRight)

theorem mem_candidates_iff :
    (operand, offset) ∈ candidates tree fuel ↔ Route tree fuel operand offset :=
  ⟨route_of_mem_candidates, Route.mem_candidates⟩

theorem Route.split {tree : Tree α} {fuel offset : Nat} {operand : List α}
    (route : Route tree fuel operand offset) {i : Nat} (bound : i < operand.length) :
    ∃ pre suf : List α, pre.length = offset + i ∧ tree.values = pre ++ operand[i] :: suf := by
  induction route with
  | @here tree fuel =>
    refine ⟨tree.values.take i, tree.values.drop (i + 1), ?_, ?_⟩
    · simpa only [Nat.zero_add] using List.length_take_of_le (Nat.le_of_lt bound)
    · rw [← List.drop_eq_getElem_cons bound, List.take_append_drop]
  | @left left fuel operand offset right route ih =>
    obtain ⟨pre, suf, length, split⟩ := ih bound
    refine ⟨pre, suf ++ right.values, length, ?_⟩
    exact (congrArg (· ++ right.values) split).trans
      (by rw [List.append_assoc, List.cons_append])
  | @right right fuel operand offset left route ih =>
    obtain ⟨pre, suf, length, split⟩ := ih bound
    refine ⟨left.values ++ pre, suf, by rw [List.length_append, length, Nat.add_assoc], ?_⟩
    exact (congrArg (left.values ++ ·) split).trans (List.append_assoc ..).symm

theorem Route.split_at {tree : Tree α} {fuel offset : Nat} {operand : List α}
    (route : Route tree fuel operand offset) {i requested : Nat} (bound : i < operand.length)
    (position : offset + i = requested) :
    ∃ pre suf : List α, pre.length = requested ∧ tree.values = pre ++ operand[i] :: suf := by
  subst requested
  exact route.split bound

theorem Route.position_lt_length {tree : Tree α} {fuel offset : Nat} {operand : List α}
    (route : Route tree fuel operand offset) {i : Nat} (bound : i < operand.length) :
    offset + i < tree.values.length := by
  obtain ⟨pre, suf, length, split⟩ := route.split bound
  have totalLength := congrArg List.length split
  simp only [List.length_append, List.length_cons, length] at totalLength
  omega

/-- A depth bound of zero permits only the root candidate. -/
theorem candidates_count (tree : Tree α) (fuel : Nat) :
    (candidates tree fuel).length < 2 ^ (fuel + 1) := by
  induction fuel generalizing tree with
  | zero => simp [candidates]
  | succ n ih =>
    cases tree with
    | leaf xs =>
      simp [candidates, Nat.pow_succ]
      have positive : 0 < 2 ^ n := Nat.pow_pos (by decide)
      omega
    | append left right =>
      have leftBound := ih left
      have rightBound := ih right
      rw [candidates, List.length_cons, List.length_append, List.length_map, Nat.pow_succ]
      omega

end ATPResearch.Theory.ListDecomposition
