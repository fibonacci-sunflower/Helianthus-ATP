import Lean.Elab.Tactic.Omega

namespace ATPResearch.Theory.PartialConditions

theorem preserve_coverage {incumbent alternative goal : Prop}
    (weaker : incumbent → alternative) (sufficient : alternative → goal) :
    incumbent → goal :=
  fun premise => sufficient (weaker premise)

theorem replacement_equivalent_iff {incumbent alternative : Prop}
    (forward : incumbent → alternative) :
    (incumbent ↔ alternative) ↔ (alternative → incumbent) :=
  ⟨fun equivalent => equivalent.mpr, fun reverse => ⟨forward, reverse⟩⟩

/-- A weaker premise needs its own proof of the goal. -/
theorem weakening_alone_not_sufficient :
    ∃ incumbent alternative goal : Prop,
      (incumbent → goal) ∧ (incumbent → alternative) ∧ ¬ (alternative → goal) :=
  ⟨False, True, False, id, False.elim, fun impossible => impossible trivial⟩

theorem join_sufficient {left right goal : Prop}
    (first : left → goal) (second : right → goal) : (left ∨ right) → goal :=
  fun premise => premise.elim first second

theorem restatement_iff {condition goal : Prop} (sufficient : condition → goal) :
    (condition ↔ goal) ↔ (goal → condition) :=
  ⟨fun equivalent => equivalent.mpr, fun reverse => ⟨sufficient, reverse⟩⟩

/-- A counterexample to the reverse implication distinguishes two conditions over inputs. -/
theorem reverse_fails_iff {ι : Sort u} (incumbent alternative : ι → Prop) :
    (¬ ∀ i, alternative i → incumbent i) ↔ ∃ i, alternative i ∧ ¬ incumbent i := by
  classical
  constructor
  · intro fails
    apply Classical.byContradiction
    intro noCounterexample
    apply fails
    intro i hAlternative
    apply Classical.byContradiction
    intro hIncumbent
    exact noCounterexample ⟨i, hAlternative, hIncumbent⟩
  · intro counterexample reverse
    obtain ⟨i, hAlternative, hIncumbent⟩ := counterexample
    exact hIncumbent (reverse i hAlternative)

/-- A failed search carries no evidence against the implication. -/
inductive Probe (premise conclusion : Prop) where
  | miss
  | proved (implication : premise → conclusion)

def accepts (forward : Probe incumbent alternative) (reverse : Probe alternative incumbent)
    (restatement : Probe goal alternative) : Bool :=
  match forward, reverse, restatement with
  | .proved _, .miss, .miss => true
  | _, _, _ => false

theorem accepts_preserves_coverage {incumbent alternative goal : Prop}
    (forward : Probe incumbent alternative) (reverse : Probe alternative incumbent)
    (restatement : Probe goal alternative) (accepted : accepts forward reverse restatement = true)
    (sufficient : alternative → goal) : incumbent → goal := by
  cases forward with
  | miss => simp [accepts] at accepted
  | proved implication => exact preserve_coverage implication sufficient

/-- An incomplete probe can accept even an equivalent condition that restates the goal. -/
theorem misses_allow_restatement (p : Prop) :
    accepts (incumbent := p) (alternative := p) (goal := p)
      (.proved id) .miss .miss = true :=
  rfl

/-- Each alternative gives three primary checks and at most three fallbacks. -/
theorem total_checks_le (candidates fallbacks : Nat)
    (bounded : fallbacks ≤ 3 * (candidates - 1)) :
    3 * (candidates - 1) + fallbacks ≤ 6 * (candidates - 1) := by
  omega

/-- Sum of the assigned heartbeat limits in the frozen experiment. -/
theorem assigned_limits_le (candidates fallbacks : Nat)
    (bounded : fallbacks ≤ 3 * (candidates - 1)) :
    2000 * (3 * (candidates - 1)) + 1000 * fallbacks ≤ 9000 * (candidates - 1) := by
  omega

end ATPResearch.Theory.PartialConditions
