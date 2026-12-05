import Lean

namespace ATPResearch.Theory.AlgebraCountermodel

inductive Term (Variable : Type u) where
  | var (index : Variable)
  | apply (left right : Term Variable)

abbrev Cell (α : Type v) := α × α
abbrev Table (α : Type v) := Cell α → Option α

variable {Variable : Type u} {α : Type v}

def total (op : α → α → α) : Table α := fun cell => some (op cell.1 cell.2)

def Extends (old new : Table α) : Prop :=
  ∀ {cell value}, old cell = some value → new cell = some value

def complete (table : Table α) (default : α) (a b : α) : α := (table (a, b)).getD default

theorem extends_complete (table : Table α) (default : α) : Extends table (total (complete table default)) := by
  intro cell value h
  simp [total, complete, h]

def Term.eval (valuation : Variable → α) (op : α → α → α) : Term Variable → α
  | .var i => valuation i
  | .apply left right => op (left.eval valuation op) (right.eval valuation op)

def Term.evalPartial (valuation : Variable → α) (table : Table α) : Term Variable → Except (Cell α) α
  | .var i => .ok (valuation i)
  | .apply left right =>
    match left.evalPartial valuation table with
    | .error cell => .error cell
    | .ok a =>
      match right.evalPartial valuation table with
      | .error cell => .error cell
      | .ok b =>
        match table (a, b) with
        | none => .error (a, b)
        | some value => .ok value

theorem Term.evalPartial_total (term : Term Variable) (valuation : Variable → α) (op : α → α → α) :
    term.evalPartial valuation (total op) = .ok (term.eval valuation op) := by
  induction term with
  | var => rfl
  | apply left right ihLeft ihRight => simp [evalPartial, eval, ihLeft, ihRight, total]

/-- Any extension preserves a completed partial evaluation. -/
theorem Term.evalPartial_stable (term : Term Variable) (valuation : Variable → α)
    {old new : Table α} {value : α} (extension : Extends old new)
    (evaluated : term.evalPartial valuation old = .ok value) :
    term.evalPartial valuation new = .ok value := by
  induction term generalizing value with
  | var => exact evaluated
  | apply left right ihLeft ihRight =>
    cases hleft : left.evalPartial valuation old with
    | error => simp [evalPartial, hleft] at evaluated
    | ok a =>
      cases hright : right.evalPartial valuation old with
      | error => simp [evalPartial, hleft, hright] at evaluated
      | ok b =>
        cases answer : old (a, b) with
        | none => simp [evalPartial, hleft, hright, answer] at evaluated
        | some c =>
          simpa [evalPartial, ihLeft hleft, ihRight hright, extension answer, hleft, hright, answer]
            using evaluated

/-- Evaluation branches only on a cell that is currently unset. -/
theorem Term.request_unset (term : Term Variable) (valuation : Variable → α) (table : Table α)
    {cell : Cell α} (requested : term.evalPartial valuation table = .error cell) : table cell = none := by
  induction term generalizing cell with
  | var => simp [evalPartial] at requested
  | apply left right ihLeft ihRight =>
    cases hleft : left.evalPartial valuation table with
    | error requestedLeft =>
      have same : requestedLeft = cell := by simpa [evalPartial, hleft] using requested
      exact same ▸ ihLeft hleft
    | ok a =>
      cases hright : right.evalPartial valuation table with
      | error requestedRight =>
        have same : requestedRight = cell := by simpa [evalPartial, hleft, hright] using requested
        exact same ▸ ihRight hright
      | ok b =>
        cases answer : table (a, b) with
        | none =>
          have same : (a, b) = cell := by simpa [evalPartial, hleft, hright, answer] using requested
          exact same ▸ answer
        | some => simp [evalPartial, hleft, hright, answer] at requested

def compare [DecidableEq α] (left right : Term Variable) (valuation : Variable → α)
    (table : Table α) : Except (Cell α) Bool :=
  match left.evalPartial valuation table with
  | .error cell => .error cell
  | .ok a =>
    match right.evalPartial valuation table with
    | .error cell => .error cell
    | .ok b => .ok (decide (a ≠ b))

theorem compare_total [DecidableEq α] (left right : Term Variable) (valuation : Variable → α)
    (op : α → α → α) :
    compare left right valuation (total op) = .ok (decide (left.eval valuation op ≠ right.eval valuation op)) := by
  simp [compare, Term.evalPartial_total]

theorem compare_stable [DecidableEq α] (left right : Term Variable) (valuation : Variable → α)
    {old new : Table α} {different : Bool} (extension : Extends old new)
    (compared : compare left right valuation old = .ok different) :
    compare left right valuation new = .ok different := by
  cases hleft : left.evalPartial valuation old with
  | error => simp [compare, hleft] at compared
  | ok a =>
    cases hright : right.evalPartial valuation old with
    | error => simp [compare, hleft, hright] at compared
    | ok b =>
      simpa [compare, left.evalPartial_stable valuation extension hleft,
        right.evalPartial_stable valuation extension hright, hleft, hright] using compared

theorem compare_request_unset [DecidableEq α] (left right : Term Variable) (valuation : Variable → α)
    (table : Table α) {cell : Cell α} (requested : compare left right valuation table = .error cell) :
    table cell = none := by
  cases hleft : left.evalPartial valuation table with
  | error requestedLeft =>
    have same : requestedLeft = cell := by simpa [compare, hleft] using requested
    exact same ▸ left.request_unset valuation table hleft
  | ok a =>
    cases hright : right.evalPartial valuation table with
    | error requestedRight =>
      have same : requestedRight = cell := by simpa [compare, hleft, hright] using requested
      exact same ▸ right.request_unset valuation table hright
    | ok => simp [compare, hleft, hright] at requested

/-- In particular, zero-filling on `Fin n` preserves a discovered disequality. -/
theorem complete_refutes [DecidableEq α] (left right : Term Variable) (valuation : Variable → α)
    (table : Table α) (default : α) (different : compare left right valuation table = .ok true) :
    left.eval valuation (complete table default) ≠ right.eval valuation (complete table default) := by
  simpa [compare_total] using compare_stable left right valuation (extends_complete table default) different

def assign [DecidableEq α] (table : Table α) (cell : Cell α) (value : α) : Table α :=
  fun address => if address = cell then some value else table address

theorem extends_assign [DecidableEq α] (table : Table α) (cell : Cell α) (value : α)
    (unset : table cell = none) : Extends table (assign table cell value) := by
  intro address old h
  by_cases same : address = cell
  · subst address
    simp [unset] at h
  · simp [assign, same, h]

theorem extends_assign_total [DecidableEq α] {table : Table α} {op : α → α → α}
    (extension : Extends table (total op)) (cell : Cell α) :
    Extends (assign table cell (op cell.1 cell.2)) (total op) := by
  intro address value h
  by_cases same : address = cell
  · subst address
    simpa [assign, total] using h
  · exact extension (by simpa [assign, same] using h)

/-- Ordinary exhaustion closes an equal branch or visits every value of a requested cell. -/
inductive Exhausted [DecidableEq α] (left right : Term Variable) (valuation : Variable → α) : Table α → Prop where
  | equal (done : compare left right valuation table = .ok false) : Exhausted left right valuation table
  | split (requested : compare left right valuation table = .error cell)
      (branches : ∀ value, Exhausted left right valuation (assign table cell value)) :
      Exhausted left right valuation table

theorem Exhausted.valid [DecidableEq α] {left right : Term Variable} {valuation : Variable → α}
    {table : Table α} (exhausted : Exhausted left right valuation table)
    (op : α → α → α) (extension : Extends table (total op)) :
    left.eval valuation op = right.eval valuation op := by
  induction exhausted with
  | equal done => simpa [compare_total] using compare_stable left right valuation extension done
  | @split _ cell _ _ ih => exact ih _ (extends_assign_total extension cell)

def missing (table : Table α) : List (Cell α) → Nat
  | [] => 0
  | cell :: cells => missing table cells + if (table cell).isNone then 1 else 0

private theorem missing_assign_le [DecidableEq α] (table : Table α) (cell : Cell α) (value : α)
    (cells : List (Cell α)) : missing (assign table cell value) cells ≤ missing table cells := by
  induction cells with
  | nil => exact Nat.le_refl _
  | cons head tail ih =>
    by_cases same : head = cell
    · simp [missing, assign, same]
      omega
    · simpa [missing, assign, same] using Nat.add_le_add_right ih (if (table head).isNone then 1 else 0)

/-- Assigning an unset listed cell strictly decreases the number of missing slots. -/
theorem missing_assign_lt [DecidableEq α] (table : Table α) (cell : Cell α) (value : α)
    (cells : List (Cell α)) (listed : cell ∈ cells) (unset : table cell = none) :
    missing (assign table cell value) cells < missing table cells := by
  induction cells with
  | nil => simp at listed
  | cons head tail ih =>
    by_cases same : head = cell
    · subst head
      have bound := missing_assign_le table cell value tail
      simp [missing, assign, unset]
      omega
    · have inTail := (List.mem_cons.mp listed).resolve_left (Ne.symm same)
      simpa [missing, assign, same] using Nat.add_lt_add_right (ih inTail) (if (table head).isNone then 1 else 0)

theorem exhausted_of_valid [DecidableEq α] (left right : Term Variable) (valuation : Variable → α)
    (cells : List (Cell α)) (covers : ∀ cell, cell ∈ cells) (default : α) (table : Table α)
    (valid : ∀ op : α → α → α, Extends table (total op) → left.eval valuation op = right.eval valuation op) :
    Exhausted left right valuation table := by
  cases step : compare left right valuation table with
  | ok different =>
    cases different
    · exact .equal step
    · exact (complete_refutes left right valuation table default step
        (valid _ (extends_complete table default))).elim
  | error cell =>
    have unset := compare_request_unset left right valuation table step
    refine .split step fun value => ?_
    apply exhausted_of_valid left right valuation cells covers default (assign table cell value)
    intro op extension
    apply valid op
    intro address previous h
    exact extension (extends_assign table cell value unset h)
termination_by missing table cells
decreasing_by exact missing_assign_lt table cell value cells (covers cell) unset

/-- With a finite list of all cells, the uncapped search exhausts exactly when every completion agrees. -/
theorem exhausted_iff_valid [DecidableEq α] (left right : Term Variable) (valuation : Variable → α)
    (cells : List (Cell α)) (covers : ∀ cell, cell ∈ cells) (default : α) (table : Table α) :
    Exhausted left right valuation table ↔
      ∀ op : α → α → α, Extends table (total op) → left.eval valuation op = right.eval valuation op :=
  ⟨fun exhausted => exhausted.valid, exhausted_of_valid left right valuation cells covers default table⟩

theorem missing_le_length (table : Table α) (cells : List (Cell α)) : missing table cells ≤ cells.length := by
  induction cells with
  | nil => exact Nat.le_refl _
  | cons cell cells ih =>
    simp only [missing, List.length_cons]
    split <;> omega

def finCells (size : Nat) : List (Cell (Fin size)) :=
  (List.finRange size).flatMap fun a => (List.finRange size).map fun b => (a, b)

theorem mem_finCells (size : Nat) (cell : Cell (Fin size)) : cell ∈ finCells size := by
  obtain ⟨a, b⟩ := cell
  exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩

theorem missing_finCells_le (size : Nat) (table : Table (Fin size)) :
    missing table (finCells size) ≤ size * size := by
  have count : (finCells size).length = size * size := by
    simp only [finCells, List.length_flatMap, List.length_map, List.length_finRange,
      List.map_const', List.sum_replicate_nat]
  exact count ▸ missing_le_length table (finCells size)

theorem exhausted_fin_iff (size : Nat) [NeZero size] (left right : Term Variable)
    (valuation : Variable → Fin size) (table : Table (Fin size)) :
    Exhausted left right valuation table ↔
      ∀ op, Extends table (total op) → left.eval valuation op = right.eval valuation op :=
  exhausted_iff_valid left right valuation (finCells size) (mem_finCells size) (Fin.ofNat size 0) table

/-- Exhausting all valuations from an empty table is equivalent to validity at that carrier size. -/
theorem exhausted_carrier_iff (size : Nat) [NeZero size] (left right : Term Variable) :
    (∀ valuation : Variable → Fin size, Exhausted left right valuation (fun _ => none)) ↔
      ∀ (valuation : Variable → Fin size) op, left.eval valuation op = right.eval valuation op := by
  constructor
  · intro exhausted valuation op
    apply (exhausted_fin_iff size left right valuation _).mp (exhausted valuation) op
    intro cell value h
    simp at h
  · intro valid valuation
    exact (exhausted_fin_iff size left right valuation _).mpr (fun op _ => valid valuation op)

def Term.relabel (valuation : Variable → α) : Term Variable → Term α
  | .var i => .var (valuation i)
  | .apply left right => .apply (left.relabel valuation) (right.relabel valuation)

theorem Term.eval_relabel (term : Term Variable) (valuation : Variable → α) (op : α → α → α) :
    (term.relabel valuation).eval id op = term.eval valuation op := by
  induction term with
  | var => rfl
  | apply left right ihLeft ihRight => simp [relabel, eval, ihLeft, ihRight]

/-- Equal trees after substituting a valuation agree for every operation table. -/
theorem agrees_under_same_relabeling (left right : Term Variable) (valuation : Variable → α)
    (same : left.relabel valuation = right.relabel valuation) (op : α → α → α) :
    left.eval valuation op = right.eval valuation op := by
  rw [← left.eval_relabel valuation op, ← right.eval_relabel valuation op, same]

def Term.subterms : Term Variable → List (Term Variable)
  | .var i => [.var i]
  | .apply left right => .apply left right :: (left.subterms ++ right.subterms)

theorem Term.mem_subterms (term : Term Variable) : term ∈ term.subterms := by
  cases term <;> simp [subterms]

/-- Distinct syntax has a finite countermodel formed from its subterms, with every
    off-tree application sent to a fixed element. The enumeration may repeat subterms. -/
theorem finite_countermodel_of_distinct (left right : Term Variable) (distinct : left ≠ right) :
    ∃ (Carrier : Type u) (elements : List Carrier) (op : Carrier → Carrier → Carrier)
      (valuation : Variable → Carrier),
      elements.length ≤ left.subterms.length + right.subterms.length ∧
      (∀ a, a ∈ elements) ∧ left.eval valuation op ≠ right.eval valuation op := by
  classical
  let terms := left.subterms ++ right.subterms
  let Carrier := {t // t ∈ terms}
  let default : Carrier := ⟨left, List.mem_append_left _ left.mem_subterms⟩
  let valuation (i : Variable) : Carrier :=
    if mem : Term.var i ∈ terms then ⟨Term.var i, mem⟩ else default
  let op (a b : Carrier) : Carrier :=
    if mem : Term.apply a.val b.val ∈ terms then ⟨Term.apply a.val b.val, mem⟩ else default
  have evaluates (term : Term Variable) (tracked : term.subterms ⊆ terms) :
      (term.eval valuation op).val = term := by
    induction term with
    | var i => simp [Term.eval, valuation, tracked (Term.mem_subterms (.var i))]
    | apply a b ihA ihB =>
      have leftValue := ihA (by
        intro sub mem
        exact tracked (List.mem_cons_of_mem _ (List.mem_append_left _ mem)))
      have rightValue := ihB (by
        intro sub mem
        exact tracked (List.mem_cons_of_mem _ (List.mem_append_right _ mem)))
      simp [Term.eval, op, leftValue, rightValue, tracked (Term.mem_subterms (.apply a b))]
  refine ⟨Carrier, terms.attach, op, valuation, ?_, List.mem_attach terms, ?_⟩
  · simp [terms]
  · intro equal
    apply distinct
    have projected := congrArg Subtype.val equal
    rw [evaluates left (fun {sub} mem => List.mem_append_left right.subterms mem),
      evaluates right (fun {sub} mem => List.mem_append_right left.subterms mem)] at projected
    exact projected

end ATPResearch.Theory.AlgebraCountermodel
