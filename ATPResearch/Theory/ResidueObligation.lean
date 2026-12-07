import ATPResearch.Search.ResidueObligation

namespace ATPResearch.Theory.ResidueObligation

open ATPResearch.ResidueObligation (addMod mulMod powMod)

inductive Polynomial where
  | input
  | literal (value : Nat)
  | add (left right : Polynomial)
  | mul (left right : Polynomial)
  | pow (base : Polynomial) (exponent : Nat)

def Polynomial.eval (x : Nat) : Polynomial → Nat
  | .input => x
  | .literal k => k
  | .add l r => l.eval x + r.eval x
  | .mul l r => l.eval x * r.eval x
  | .pow p k => p.eval x ^ k

/-- Reduce intermediates to residues throughout evaluation. -/
def Polynomial.evalMod (m x : Nat) : Polynomial → Nat
  | .input => x % m
  | .literal k => k % m
  | .add l r => (l.evalMod m x + r.evalMod m x) % m
  | .mul l r => (l.evalMod m x * r.evalMod m x) % m
  | .pow p k => p.evalMod m x ^ k % m

theorem evalMod_correct (p : Polynomial) (m x : Nat) :
    p.evalMod m x = p.eval x % m := by
  induction p with
  | input => rfl
  | literal => rfl
  | add l r ih₁ ih₂ =>
    simp only [Polynomial.evalMod, Polynomial.eval, ih₁, ih₂]
    exact (Nat.add_mod _ _ _).symm
  | mul l r ih₁ ih₂ =>
    simp only [Polynomial.evalMod, Polynomial.eval, ih₁, ih₂]
    exact (Nat.mul_mod _ _ _).symm
  | pow p k ih =>
    simp only [Polynomial.evalMod, Polynomial.eval, ih]
    exact (Nat.pow_mod _ _ _).symm

theorem residue_transport (p : Polynomial) (m x : Nat) :
    p.eval x % m = p.eval (x % m) % m := by
  induction p with
  | input => exact (Nat.mod_mod x m).symm
  | literal => rfl
  | add l r ih₁ ih₂ => exact addMod ih₁ ih₂
  | mul l r ih₁ ih₂ => exact mulMod ih₁ ih₂
  | pow p k ih => exact powMod k ih

theorem universal_iff (p : Polynomial) {m : Nat} (positive : 0 < m) (test : Nat → Prop) :
    (∀ x : Nat, test (p.eval x % m)) ↔ ∀ r : Fin m, test (p.evalMod m r.val) := by
  constructor
  · intro full r
    rw [evalMod_correct]
    exact full r.val
  · intro finite x
    let r : Fin m := ⟨x % m, Nat.mod_lt x positive⟩
    rw [residue_transport p m x, ← evalMod_correct]
    exact finite r

theorem existential_iff (p : Polynomial) {m : Nat} (positive : 0 < m) (test : Nat → Prop) :
    (∃ x : Nat, test (p.eval x % m)) ↔ ∃ r : Fin m, test (p.evalMod m r.val) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨⟨x % m, Nat.mod_lt x positive⟩, ?_⟩
    rwa [evalMod_correct, ← residue_transport]
  · rintro ⟨r, hr⟩
    exact ⟨r.val, evalMod_correct p m r.val ▸ hr⟩

theorem exists_from_scan (p : Polynomial) {m : Nat} (positive : 0 < m) (test : Nat → Bool) :
    ((List.finRange m).any fun r => test (p.evalMod m r.val)) = true ↔
      ∃ x : Nat, test (p.eval x % m) = true := by
  rw [existential_iff p positive (fun n => test n = true)]
  simp only [List.any_eq_true, List.mem_finRange, true_and]

theorem forall_from_scan (p : Polynomial) {m : Nat} (positive : 0 < m) (test : Nat → Bool) :
    ((List.finRange m).all fun r => test (p.evalMod m r.val)) = true ↔
      ∀ x : Nat, test (p.eval x % m) = true := by
  rw [universal_iff p positive (fun n => test n = true)]
  simp only [List.all_eq_true, List.mem_finRange, true_implies]

theorem discharge_conjunction {left right target : Prop}
    (conditional : left ∧ right → target) (h₁ : left) (h₂ : right) : target :=
  conditional ⟨h₁, h₂⟩

/-- A screen can skip candidates only when their checked closure would fail. -/
theorem feasibility_preserves_hits {α : Type} (candidates : List α) (feasible closes : α → Bool)
    (safe : ∀ x, closes x = true → feasible x = true) :
    ((candidates.filter feasible).find? closes).isSome ↔ (candidates.find? closes).isSome := by
  simp only [List.find?_isSome, List.mem_filter]
  constructor
  · rintro ⟨x, ⟨member, _⟩, closed⟩
    exact ⟨x, member, closed⟩
  · rintro ⟨x, member, closed⟩
    exact ⟨x, ⟨member, safe x closed⟩, closed⟩

/-- A bounded policy can miss a closing candidate outside its prefix. -/
example : ([false, false, true].take 2).find? id = none ∧
    [false, false, true].find? id = some true := by decide

end ATPResearch.Theory.ResidueObligation
