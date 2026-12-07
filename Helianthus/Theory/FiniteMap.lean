import Std.Data.HashMap.Lemmas
import Lean.Elab.Tactic

namespace Helianthus.Theory.FiniteMap

variable {Key Value : Type}

/-- The newest update is at the head. A `none` payload represents erasure. -/
def applyUpdates [BEq Key] [Hashable Key] (base : Std.HashMap Key Value) :
    List (Key × Option Value) → Std.HashMap Key Value
  | [] => base
  | (key, some value) :: tail => (applyUpdates base tail).insert key value
  | (key, none) :: tail => (applyUpdates base tail).erase key

/-- Read the newest matching update, falling back to the original lookup. -/
def lookup (test : Key → Bool) (base : Option Value) :
    List (Key × Option Value) → Option Value
  | [] => base
  | (key, result) :: tail => if test key then result else lookup test base tail

theorem getElem?_applyUpdates [BEq Key] [Hashable Key] [EquivBEq Key] [LawfulHashable Key]
    (base : Std.HashMap Key Value) (query : Key) (updates : List (Key × Option Value)) :
    (applyUpdates base updates)[query]? = lookup (fun key => key == query) base[query]? updates := by
  induction updates with
  | nil => rfl
  | cons entry tail ih =>
    rcases entry with ⟨key, value⟩
    cases value <;>
      simp only [applyUpdates, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_erase, lookup, ih]

/-- Collapse a contiguous run of identical payloads into one query test. -/
theorem lookup_run (test : Key → Bool) (base hit : Option Value) (keys : List Key)
    (tail : List (Key × Option Value)) :
    lookup test base (keys.map (fun key => (key, hit)) ++ tail) =
      if keys.any test then hit else lookup test base tail := by
  induction keys with
  | nil => rfl
  | cons key keys ih =>
    cases hk : test key <;> simp [lookup, ih, hk]

/-- Keys within a single same-result run can be reordered. -/
theorem lookup_permute_run (test : Key → Bool) (base hit : Option Value)
    {keys keys' : List Key} (reorder : keys.Perm keys')
    (tail : List (Key × Option Value)) :
    lookup test base (keys.map (fun key => (key, hit)) ++ tail) =
      lookup test base (keys'.map (fun key => (key, hit)) ++ tail) := by
  rw [lookup_run, lookup_run, reorder.any_eq]

/-- An unsuccessful group rules out every member of the run. -/
theorem groupMiss_iff (test : Key → Bool) (keys : List Key) :
    keys.any test = false ↔ ∀ key ∈ keys, test key = false := by
  induction keys with
  | nil => simp
  | cons key keys ih =>
    simp [List.any_cons, Bool.or_eq_false_iff, ih]

/-- A miss makes older writes or erases at any ruled-out key irrelevant. -/
theorem lookup_skip (test : Key → Bool) (base : Option Value) (key : Key) (value : Option Value)
    (before after : List (Key × Option Value)) (miss : test key = false) :
    lookup test base (before ++ (key, value) :: after) = lookup test base (before ++ after) := by
  induction before with
  | nil => simp [lookup, miss]
  | cons entry tail ih =>
    rcases entry with ⟨_, _⟩
    simp only [List.cons_append, lookup, ih]

/-- Exhaustive reference splitter for a finite set of query-bit tests. -/
def allAssignments : (n : Nat) → ((Fin n → Bool) → Bool) → Bool
  | 0, check => check Fin.elim0
  | n + 1, check =>
    allAssignments n (fun tail => check (Fin.cases true tail)) &&
    allAssignments n (fun tail => check (Fin.cases false tail))

theorem allAssignments_iff (n : Nat) (check : (Fin n → Bool) → Bool) :
    allAssignments n check = true ↔ ∀ test, check test = true := by
  induction n with
  | zero =>
    constructor
    · intro accepted test
      have unique : test = (Fin.elim0 : Fin 0 → Bool) := by
        funext i
        exact Fin.elim0 i
      simpa only [allAssignments, unique] using accepted
    · exact fun accepted => accepted Fin.elim0
  | succ n ih =>
    simp only [allAssignments, Bool.and_eq_true, ih]
    constructor
    · intro ⟨hit, miss⟩ test
      have decompose : Fin.cases (test 0) (fun i => test i.succ) = test := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      rw [← decompose]
      cases first : test 0 with
      | false => exact miss _
      | true => exact hit _
    · exact fun accepted => ⟨fun tail => accepted _, fun tail => accepted _⟩

/-- Number of internal nodes in the full reference splitting tree. -/
def fullSplits : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + fullSplits n + fullSplits n

theorem fullSplits_add_one (n : Nat) : fullSplits n + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, ← ih]
    simp only [fullSplits]
    omega

/-- Complete for equality of finite lookup chains under all abstract query-bit assignments. -/
theorem checkLookup_iff {n : Nat} [DecidableEq Value]
    (baseLeft baseRight : Option Value) (left right : List (Fin n × Option Value)) :
    allAssignments n (fun test => decide (lookup test baseLeft left = lookup test baseRight right))
      = true ↔ ∀ test, lookup test baseLeft left = lookup test baseRight right := by
  simp only [allAssignments_iff, decide_eq_true_eq]

private theorem lookup_map {Index : Type} (realize : Index → Key) (test : Key → Bool)
    (base : Option Value) (updates : List (Index × Option Value)) :
    lookup test base (updates.map (fun entry => (realize entry.1, entry.2))) =
      lookup (fun index => test (realize index)) base updates := by
  induction updates with
  | nil => rfl
  | cons entry tail ih =>
    rcases entry with ⟨_, _⟩
    simp only [List.map_cons, lookup, ih]

/-- Abstract success implies concrete equality even when several key symbols denote the same key. -/
theorem concrete_of_check {n : Nat} [DecidableEq Value]
    [BEq Key] [Hashable Key] [EquivBEq Key] [LawfulHashable Key]
    (realize : Fin n → Key) (query : Key) (baseLeft baseRight : Std.HashMap Key Value)
    (left right : List (Fin n × Option Value))
    (accepted : allAssignments n (fun test =>
      decide (lookup test baseLeft[query]? left = lookup test baseRight[query]? right)) = true) :
    (applyUpdates baseLeft (left.map (fun entry => (realize entry.1, entry.2))))[query]? =
      (applyUpdates baseRight (right.map (fun entry => (realize entry.1, entry.2))))[query]? := by
  rw [getElem?_applyUpdates, getElem?_applyUpdates, lookup_map, lookup_map]
  exact (checkLookup_iff _ _ _ _).mp accepted (fun i => realize i == query)

example : fullSplits 6 = 63 ∧ fullSplits 7 = 127 := by decide

-- Distinct abstract bits can disagree even if their concrete key expressions coincide.
example : allAssignments 2 (fun test =>
    decide (lookup test none [(0, some 1)] = lookup test none [(1, some 1)])) = false :=
  by decide

example (key query : Nat) :
    lookup (fun _ : Fin 2 => key == query) none [(0, some 1)] =
      lookup (fun _ : Fin 2 => key == query) none [(1, some 1)] := rfl

end Helianthus.Theory.FiniteMap
