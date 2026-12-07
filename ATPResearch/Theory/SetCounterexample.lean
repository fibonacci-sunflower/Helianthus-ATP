import Lean

namespace ATPResearch.Theory.SetCounterexample

inductive Term where
  | atom (index : Nat)
  | union (left right : Term)
  | inter (left right : Term)
  | image (index : Nat) (argument : Term)

/-- Membership view of the bit-mask model. -/
def evaluate {n : Nat} (sets : Nat → Fin n → Bool) (maps : Nat → Fin n → Fin n) :
    Term → Fin n → Bool
  | .atom i, x => sets i x
  | .union l r, x => evaluate sets maps l x || evaluate sets maps r x
  | .inter l r, x => evaluate sets maps l x && evaluate sets maps r x
  | .image i s, x => (List.finRange n).any fun y => evaluate sets maps s y && decide (maps i y = x)

/-- Usual set operations on predicates over Nat. -/
def denote (sets : Nat → Nat → Prop) (maps : Nat → Nat → Nat) : Term → Nat → Prop
  | .atom i, x => sets i x
  | .union l r, x => denote sets maps l x ∨ denote sets maps r x
  | .inter l r, x => denote sets maps l x ∧ denote sets maps r x
  | .image i s, x => ∃ y, denote sets maps s y ∧ maps i y = x

def realize {n : Nat} (membership : Fin n → Bool) (x : Nat) : Prop :=
  ∃ i : Fin n, i.val = x ∧ membership i = true

/-- Arbitrary behavior of the Nat maps outside the carrier is irrelevant. -/
theorem denote_realize {n : Nat} (sets : Nat → Fin n → Bool) (maps : Nat → Fin n → Fin n)
    (extensions : Nat → Nat → Nat)
    (agrees : ∀ i (x : Fin n), extensions i x.val = (maps i x).val)
    (term : Term) (x : Nat) :
    denote (fun i => realize (sets i)) extensions term x ↔ realize (evaluate sets maps term) x := by
  induction term generalizing x with
  | atom => rfl
  | union l r ihL ihR =>
    simp only [denote, evaluate, ihL, ihR, realize, Bool.or_eq_true]
    constructor
    · rintro (⟨i, hi, hp⟩ | ⟨i, hi, hp⟩)
      · exact ⟨i, hi, Or.inl hp⟩
      · exact ⟨i, hi, Or.inr hp⟩
    · rintro ⟨i, hi, hp | hp⟩
      · exact Or.inl ⟨i, hi, hp⟩
      · exact Or.inr ⟨i, hi, hp⟩
  | inter l r ihL ihR =>
    simp only [denote, evaluate, ihL, ihR, realize, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨i, hi, hp⟩, ⟨j, hj, hq⟩⟩
      obtain rfl : i = j := Fin.ext (hi.trans hj.symm)
      exact ⟨i, hi, hp, hq⟩
    · rintro ⟨i, hi, hp, hq⟩
      exact ⟨⟨i, hi, hp⟩, ⟨i, hi, hq⟩⟩
  | image i s ih =>
    simp only [denote, evaluate, ih, realize, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨j, rfl, member⟩, imageEq⟩
      exact ⟨maps i j, (agrees i j).symm.trans imageEq, j, member, rfl⟩
    · rintro ⟨_, hx, j, member, rfl⟩
      exact ⟨j.val, ⟨j, rfl, member⟩, (agrees i j).trans hx⟩

theorem realize_at {n : Nat} (bits : Fin n → Bool) (x : Fin n) :
    realize bits x.val ↔ bits x = true := by
  constructor
  · rintro ⟨y, hy, hm⟩
    obtain rfl : y = x := Fin.ext hy
    exact hm
  · exact fun h => ⟨x, rfl, h⟩

theorem inclusion_counterexample {n : Nat} {sets : Nat → Fin n → Bool}
    {maps : Nat → Fin n → Fin n} {extensions : Nat → Nat → Nat}
    (agrees : ∀ i (x : Fin n), extensions i x.val = (maps i x).val)
    {l r : Term} (point : Fin n)
    (hit : evaluate sets maps l point = true) (miss : evaluate sets maps r point = false) :
    ¬ ∀ x, denote (fun i => realize (sets i)) extensions l x →
      denote (fun i => realize (sets i)) extensions r x := by
  intro subset
  have left := (denote_realize sets maps extensions agrees l _).mpr ((realize_at _ point).mpr hit)
  have right := (denote_realize sets maps extensions agrees r _).mp (subset point.val left)
  exact Bool.noConfusion (miss.symm.trans ((realize_at _ point).mp right))

theorem equality_counterexample {n : Nat} {sets : Nat → Fin n → Bool}
    {maps : Nat → Fin n → Fin n} {extensions : Nat → Nat → Nat}
    (agrees : ∀ i (x : Fin n), extensions i x.val = (maps i x).val)
    {l r : Term} (point : Fin n)
    (hit : evaluate sets maps l point = true) (miss : evaluate sets maps r point = false) :
    denote (fun i => realize (sets i)) extensions l ≠
      denote (fun i => realize (sets i)) extensions r := by
  intro eq
  exact inclusion_counterexample agrees point hit miss (fun x h => eq ▸ h)

/-- The optimized two-point cases agree with direct image membership. -/
theorem twoPointImageBits : ∀ (mask mapping : Fin 4) (x : Fin 2),
    let table := fun i : Fin 2 =>
      if mapping = 0 then i else if mapping = 1 then 0
      else if mapping = 2 then 1 else if i = 0 then 1 else 0
    let image := if mask.val == 0 || mapping.val == 0 then mask.val
      else if mapping.val == 3 then 2 * (mask.val % 2) + mask.val / 2
      else 1 <<< (mapping.val - 1)
    image.testBit x.val =
      (List.finRange 2).any (fun i => mask.val.testBit i.val && decide (table i = x)) := by
  decide

/-- Every three-point table and input mask agrees with the membership evaluator. -/
theorem threePointImageBits : ∀ (mask : Fin 8) (a b c x : Fin 3),
    let table := fun i : Fin 3 => if i = 0 then a else if i = 1 then b else c
    let image := (List.finRange 3).foldl (fun acc i =>
      if mask.val.testBit i.val then acc ||| (1 <<< (table i).val) else acc) 0
    image.testBit x.val =
      (List.finRange 3).any (fun i => mask.val.testBit i.val && decide (table i = x)) := by
  decide

/-- Each stage uses only the visit budget left after the preceding stage. -/
theorem staged_prefix {α : Type} (two three : List α) (visits : Nat) :
    two.take visits ++ three.take (visits - two.length) = (two ++ three).take visits :=
  List.take_append.symm

/-- The visit cap applies before screening and the replay cap applies after it. -/
def eligible {α : Type} (two three : List α) (predict : α → Bool) (visits replays : Nat) : List α :=
  (((two ++ three).take visits).filter predict).take replays

theorem eligible_length {α : Type} (two three : List α) (predict : α → Bool) (visits replays : Nat) :
    (eligible two three predict visits replays).length ≤ min visits replays := by
  unfold eligible
  exact Nat.le_min.mpr
    ⟨Nat.le_trans (List.length_take_le' _ _) (Nat.le_trans (List.length_filter_le _ _) (List.length_take_le _ _)),
     List.length_take_le _ _⟩

theorem succeeds_iff {α : Type} (two three : List α) (predict replay : α → Bool) (visits replays : Nat) :
    ((eligible two three predict visits replays).find? replay).isSome ↔
    ∃ x, x ∈ eligible two three predict visits replays ∧ replay x :=
  List.find?_isSome

/-- The eighth-versus-second control holds for every map on three points. -/
theorem threePointIterate (f : Fin 3 → Fin 3) (x : Fin 3) :
    f (f (f (f (f (f (f (f x))))))) = f (f x) := by
  have check : ∀ a b c y : Fin 3,
      let g := fun i : Fin 3 => if i = 0 then a else if i = 1 then b else c
      g (g (g (g (g (g (g (g y))))))) = g (g y) := by decide
  have eq : f = fun i => if i = 0 then f 0 else if i = 1 then f 1 else f 2 := by
    funext i
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by
      revert i
      decide
    rcases cases with rfl | rfl | rfl <;> simp
  exact eq ▸ check (f 0) (f 1) (f 2) x

end ATPResearch.Theory.SetCounterexample
