import Lean

namespace ATPResearch.Theory.Horn

structure Clause (Atom : Type u) where
  premises : List Atom
  head : Atom

/-- A finite forward derivation in the extracted propositional Horn program. -/
inductive Derives (program : List (Clause Atom)) : Atom → Prop where
  | fire (rule : Clause Atom) (available : rule ∈ program)
      (ready : ∀ a ∈ rule.premises, Derives program a) : Derives program rule.head

def Models (program : List (Clause Atom)) (holds : Atom → Prop) : Prop :=
  ∀ rule ∈ program, (∀ a ∈ rule.premises, holds a) → holds rule.head

theorem Derives.sound (valid : Models program holds) (proof : Derives program target) :
    holds target := by
  induction proof with
  | fire rule available _ ih => exact valid rule available ih

/-- Derivability is entailment for the clause language with independent atoms. -/
theorem derives_iff_entails (program : List (Clause Atom)) (target : Atom) :
    Derives program target ↔ ∀ holds, Models program holds → holds target := by
  constructor
  · intro proof holds valid
    exact proof.sound valid
  · intro entails
    exact entails (Derives program) Derives.fire

/-- At exhaustion, each producer of a demanded head has accounted for all premises.
    Its premises were either demanded or already had witnesses at activation. -/
theorem demandComplete (program : List (Clause Atom)) (demanded published : Atom → Prop)
    (dependencies : ∀ rule ∈ program, demanded rule.head →
      ∀ a ∈ rule.premises, demanded a ∨ published a)
    (settled : ∀ rule ∈ program, demanded rule.head →
      (∀ a ∈ rule.premises, published a) → published rule.head)
    (proof : Derives program target) (wanted : demanded target) : published target := by
  induction proof with
  | fire rule available _ ih =>
    apply settled rule available wanted
    intro a premise
    exact (dependencies rule available wanted a premise).elim (ih a premise) id

end ATPResearch.Theory.Horn
