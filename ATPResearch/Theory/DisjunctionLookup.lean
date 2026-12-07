import ATPResearch.Search.Playground
import ATPResearch.Benchmark.LibraryLookupCases

namespace ATPResearch.Theory.DisjunctionLookup

variable {α : Type}

/-- The candidates reachable before either counter runs out, ignoring external resource limits. -/
def eligiblePrefix (admit : α → Bool) (visits attempts : Nat) (declarations : List α) : List α :=
  ((declarations.take visits).filter admit).take attempts

def firstMatch (admit closes : α → Bool) (visits attempts : Nat) (declarations : List α) :
    Option α :=
  (eligiblePrefix admit visits attempts declarations).find? closes

theorem success_iff (admit closes : α → Bool) (visits attempts : Nat) (declarations : List α) :
    (firstMatch admit closes visits attempts declarations).isSome ↔
      ∃ candidate, candidate ∈ eligiblePrefix admit visits attempts declarations ∧ closes candidate :=
  List.find?_isSome

theorem attempts_bound (admit : α → Bool) (visits attempts : Nat) (declarations : List α) :
    (eligiblePrefix admit visits attempts declarations).length ≤
      min attempts (min visits declarations.length) := by
  unfold eligiblePrefix
  rw [List.length_take]
  refine Nat.le_min.mpr ⟨Nat.min_le_left .., Nat.le_trans (Nat.min_le_right ..) ?_⟩
  simpa only [List.length_take] using List.length_filter_le admit (declarations.take visits)

/-- A checked application on either branch lifts to a proof of the disjunction. -/
theorem sound {admit closes : α → Bool} {visits attempts : Nat} {declarations : List α}
    {candidate : α} {branch other : Prop}
    (found : firstMatch admit closes visits attempts declarations = some candidate)
    (check : closes candidate = true → branch) : (branch ∨ other) ∧ (other ∨ branch) := by
  have proof := check (List.find?_some found)
  exact ⟨Or.inl proof, Or.inr proof⟩

-- A decoy can consume the visit counter even when it never reaches application.
example : firstMatch id id 1 128 [false, true] = none := by decide
-- The first 128 compatible declarations can all fail application.
example : firstMatch (fun _ => true) id 500_000 128 (List.replicate 128 false ++ [true]) = none :=
  by decide
example : firstMatch (fun _ => true) id 500_000 129 (List.replicate 128 false ++ [true]) = some true :=
  by decide

open ATPResearch.LibraryLookupCases

example : Other ∨ Known := by atp_disjunction_direct

-- Even a definitional alias can fail the syntactic filter.
private abbrev Alias := Known

example : Other ∨ Alias := by
  fail_if_success atp_disjunction_direct
  exact Or.inr untagged

-- An available local premise does not imply that a direct application can close the branch.
example (p : Prop) (h : p) : False ∨ p := by
  fail_if_success atp_disjunction_direct
  exact Or.inr h

end ATPResearch.Theory.DisjunctionLookup
