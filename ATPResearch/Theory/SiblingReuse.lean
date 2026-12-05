namespace ATPResearch.Theory.SiblingReuse

universe u

/-- The type of each local may depend on all the preceding locals. -/
inductive Telescope : Type (u + 1) where
  | empty
  | bind (α : Sort u) (rest : α → Telescope)

def Telescope.Values : Telescope.{u} → Type u
  | .empty => PUnit
  | .bind α rest => PSigma fun x : α => (rest x).Values

/-- A proof curried over the locals in declaration order. -/
def Telescope.Proof (context : Telescope.{u}) (target : context.Values → Prop) : Prop :=
  match context with
  | .empty => target PUnit.unit
  | .bind α rest => ∀ x : α, (rest x).Proof (fun xs => target ⟨x, xs⟩)

theorem Telescope.applyProof (context : Telescope.{u}) (target : context.Values → Prop)
    (proof : context.Proof target) (locals : context.Values) : target locals := by
  induction context with
  | empty => cases locals; exact proof
  | bind α rest ih =>
    obtain ⟨x, xs⟩ := locals
    exact ih x _ (proof x) xs

theorem reuse_of_same_normal_form (context : Telescope.{u})
    (source destination normal : context.Values → Prop)
    (sourceForm : ∀ locals, source locals = normal locals)
    (destinationForm : ∀ locals, destination locals = normal locals)
    (proof : context.Proof source) (locals : context.Values) : destination locals :=
  (destinationForm locals).mpr ((sourceForm locals).mp (context.applyProof source proof locals))

/-- Equal targets can have different provability when a premise changes. -/
theorem different_premises :
    (false = true → false = true) ∧ ¬ (true = true → false = true) :=
  ⟨fun h => h, fun h => Bool.noConfusion (h rfl)⟩

/-- Shared closure work cancels in the paired additive cost model. -/
theorem reuse_faster_iff (sharedClosure avoidedClosure matching : Nat) :
    sharedClosure + matching < sharedClosure + avoidedClosure ↔ matching < avoidedClosure :=
  Nat.add_lt_add_iff_left

/-- Paying a per-goal lookup cost can erase the saving from repeated goals. -/
theorem uniform_reuse_faster_iff (representatives repeats closure lookup : Nat) :
    representatives * closure + (representatives + repeats) * lookup <
      representatives * closure + repeats * closure ↔
    (representatives + repeats) * lookup < repeats * closure :=
  reuse_faster_iff _ _ _

end ATPResearch.Theory.SiblingReuse
