import Helianthus.Theory.DisjunctionLookup

namespace Helianthus.Theory.LibraryPremises

variable {Candidate Premise Hypothesis : Type}

/-- At most two instantiated subgoals, each accepted by the terminal premise checker. -/
def closes (premises : Candidate → List Premise) (discharge : Premise → Bool)
    (candidate : Candidate) : Bool :=
  let goals := premises candidate
  decide (goals.length ≤ 2) && goals.all discharge

/-- Analyze the attempt list after ranking and any declaration-visit filtering.
Each candidate represents a declaration with a fixed successful application direction. -/
def search (premises : Candidate → List Premise) (discharge : Premise → Bool)
    (attempts : Nat) (ordered : List Candidate) : Option Candidate :=
  (ordered.take attempts).find? (closes premises discharge)

theorem success_iff (premises : Candidate → List Premise) (discharge : Premise → Bool)
    (attempts : Nat) (ordered : List Candidate) :
    (search premises discharge attempts ordered).isSome ↔
      ∃ candidate, candidate ∈ ordered.take attempts ∧
        (premises candidate).length ≤ 2 ∧
        ∀ p ∈ premises candidate, discharge p = true := by
  unfold search
  rw [List.find?_isSome]
  simp only [closes, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]

/-- Kernel-checked proofs for each terminal premise compose with the imported implication. -/
theorem sound {premises : Candidate → List Premise} {discharge : Premise → Bool}
    {attempts : Nat} {ordered : List Candidate} {candidate : Candidate}
    {meaning : Premise → Prop} {goal : Prop}
    (found : search premises discharge attempts ordered = some candidate)
    (check : ∀ p, discharge p = true → meaning p)
    (bridge : (∀ p ∈ premises candidate, meaning p) → goal) : goal := by
  have accepted := List.find?_some found
  simp only [closes, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at accepted
  exact bridge fun p member => check p (accepted.2 p member)

/-- The order discharger's local window, after dropping non-strict hypotheses. -/
def orderWitness (strict fits : Hypothesis → Bool) (limit : Nat)
    (locals : List Hypothesis) : Option Hypothesis :=
  DisjunctionLookup.firstMatch strict fits locals.length limit locals

theorem order_success_iff (strict fits : Hypothesis → Bool) (limit : Nat)
    (locals : List Hypothesis) :
    (orderWitness strict fits limit locals).isSome ↔
      ∃ h, h ∈ (locals.filter strict).take limit ∧ fits h = true := by
  simpa [orderWitness, DisjunctionLookup.eligiblePrefix] using
    DisjunctionLookup.success_iff strict fits locals.length limit locals

/-- This law models the imported theorem and the type check after instantiation.
The checked weak relation may be used as either premise of the bridge. -/
theorem order_sound {α : Type} {strict weak : α → α → Prop}
    (weaken : ∀ {a b}, strict a b → weak a b)
    {a b c d : α} (localProof : strict a b) (endpoints : a = c ∧ b = d) : weak c d :=
  endpoints.1 ▸ endpoints.2 ▸ weaken localProof

-- All local premises can be decidable and available while the width limit excludes the bridge.
example : search (fun (_ : Unit) => [true, true, true]) id 64 [()] = none := by decide
-- Even a bridge with zero premises can fall beyond the ranked candidate window.
example : search (fun good : Bool => if good then [] else [false]) id 64
    (List.replicate 64 false ++ [true]) = none := by decide
-- A local strict proof at position 17 is unreachable under the actual weakening cap.
example : orderWitness (fun _ => true) id 16 (List.replicate 16 false ++ [true]) = none := by decide

end Helianthus.Theory.LibraryPremises
