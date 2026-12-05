import Init.Data.List.Sublist
import Init.Data.List.Nat.Sum
import Init.Data.List.Perm

namespace ATPResearch.Theory.FiniteSet

variable {Vertex : Type u} {α : Type v}

/-- Recognized inclusion premises and append nodes. Append records the whole first. -/
structure Graph (Vertex : Type u) where
  empty : Vertex
  premise : Vertex → Vertex → Prop
  append : Vertex → Vertex → Vertex → Prop

variable {g : Graph Vertex} {source target : Vertex} {known member : Vertex → Prop}

/-- The rules for discovering which vertices are included in a fixed target. -/
inductive Derives (g : Graph Vertex) (target : Vertex) : Vertex → Prop where
  | target : Derives g target target
  | empty : Derives g target g.empty
  | predecessor : g.premise a b → Derives g target b → Derives g target a
  | left : g.append whole a b → Derives g target whole → Derives g target a
  | right : g.append whole a b → Derives g target whole → Derives g target b
  | join : g.append whole a b → Derives g target a → Derives g target b → Derives g target whole

/-- The closure conditions after all discovered vertices have been processed. -/
structure Closed (g : Graph Vertex) (target : Vertex) (known : Vertex → Prop) : Prop where
  target_mem : known target
  empty_mem : known g.empty
  predecessor : ∀ {a b}, g.premise a b → known b → known a
  append_iff : ∀ {whole a b}, g.append whole a b → (known whole ↔ known a ∧ known b)

theorem Derives.in_closed (proof : Derives g target source) (closed : Closed g target known) :
    known source := by
  induction proof with
  | target => exact closed.target_mem
  | empty => exact closed.empty_mem
  | predecessor edge _ ih => exact closed.predecessor edge ih
  | left append _ ih => exact ((closed.append_iff append).mp ih).1
  | right append _ ih => exact ((closed.append_iff append).mp ih).2
  | join append _ _ left right => exact (closed.append_iff append).mpr ⟨left, right⟩

theorem derives_closed (g : Graph Vertex) (target : Vertex) : Closed g target (Derives g target) where
  target_mem := .target
  empty_mem := .empty
  predecessor := Derives.predecessor
  append_iff := fun shape => ⟨fun whole => ⟨.left shape whole, .right shape whole⟩,
    fun parts => .join shape parts.1 parts.2⟩

/-- A closed set with a derivation for each publication is exactly the rule closure. -/
theorem at_exhaustion_iff (closed : Closed g target known)
    (witnessed : ∀ v, known v → Derives g target v) : known source ↔ Derives g target source :=
  ⟨witnessed source, fun proof => proof.in_closed closed⟩

/-- A single element's membership satisfies the premises and the union facts. -/
structure PointModel (g : Graph Vertex) (member : Vertex → Prop) : Prop where
  empty_absent : ¬member g.empty
  premise : ∀ {a b}, g.premise a b → member a → member b
  append_iff : ∀ {whole a b}, g.append whole a b → (member whole ↔ member a ∨ member b)

theorem PointModel.inclusion_closed (valid : PointModel g member) (target : Vertex) :
    Closed g target (fun v => member v → member target) where
  target_mem := id
  empty_mem := fun h => (valid.empty_absent h).elim
  predecessor := fun edge known h => known (valid.premise edge h)
  append_iff := fun shape => ⟨
    fun whole => ⟨fun h => whole ((valid.append_iff shape).mpr (.inl h)),
      fun h => whole ((valid.append_iff shape).mpr (.inr h))⟩,
    fun ⟨left, right⟩ h => ((valid.append_iff shape).mp h).elim left right⟩

/-- The complement of a closed set is a membership model on one element. -/
theorem Closed.complement_model (closed : Closed g target known) :
    PointModel g (fun v => ¬known v) where
  empty_absent := fun h => h closed.empty_mem
  premise := fun edge absent reached => absent (closed.predecessor edge reached)
  append_iff := by
    intro whole a b shape
    rw [closed.append_iff shape]
    classical
    constructor
    · intro absent
      by_cases left : known a
      · exact .inr (fun right => absent ⟨left, right⟩)
      · exact .inl left
    · intro absent ⟨left, right⟩
      exact absent.elim (fun h => h left) (fun h => h right)

/-- The closure is complete for the pointwise meaning of exactly the extracted graph. -/
theorem derives_iff_entails (g : Graph Vertex) (source target : Vertex) :
    Derives g target source ↔ ∀ member, PointModel g member → member source → member target := by
  constructor
  · intro proof member model
    exact proof.in_closed (model.inclusion_closed target)
  · intro entails
    apply Classical.byContradiction
    intro absent
    exact entails _ (derives_closed g target).complement_model absent Derives.target

/-- Two directions suffice for membership equivalence in the extracted graph. -/
theorem mutual_derives_iff_equivalent (g : Graph Vertex) (a b : Vertex) :
    (Derives g b a ∧ Derives g a b) ↔ ∀ member, PointModel g member → (member a ↔ member b) := by
  constructor
  · intro ⟨forward, backward⟩ member model
    exact ⟨(derives_iff_entails g a b).mp forward member model,
      (derives_iff_entails g b a).mp backward member model⟩
  · intro equivalent
    exact ⟨(derives_iff_entails g a b).mpr (fun member model => (equivalent member model).mp),
      (derives_iff_entails g b a).mpr (fun member model => (equivalent member model).mpr)⟩

/-- An unvisited source at ordinary exhaustion has a countermodel to the extracted graph. -/
theorem countermodel_at_exhaustion (closed : Closed g target known) (missing : ¬known source) :
    ∃ member, PointModel g member ∧ member source ∧ ¬member target :=
  ⟨_, closed.complement_model, missing, fun h => h closed.target_mem⟩

/-- Interpreting vertices by lists and append records by actual appends gives sound inclusion. -/
theorem Derives.list_subset (proof : Derives g target source) (contents : Vertex → List α)
    (empty : contents g.empty = [])
    (premises : ∀ {a b}, g.premise a b → contents a ⊆ contents b)
    (appends : ∀ {whole a b}, g.append whole a b → contents whole = contents a ++ contents b) :
    contents source ⊆ contents target := by
  intro x mem
  have model : PointModel g (fun v => x ∈ contents v) := by
    refine ⟨?_, fun edge h => premises edge h, ?_⟩
    · rw [empty]
      exact List.not_mem_nil
    · intro whole a b shape
      rw [appends shape, List.mem_append]
  exact (proof.in_closed (model.inclusion_closed target)) mem

/-- Each discovered vertex is popped at most once from a finite universe. -/
theorem pop_count_le (popped vertices : List Vertex) (unique : popped.Nodup)
    (contained : popped ⊆ vertices) : popped.length ≤ vertices.length :=
  unique.length_le_of_subset contained

private theorem sum_add (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_assoc, Nat.add_left_comm]

private theorem sum_indicators (xs : List α) (p : α → Bool) :
    (xs.map (fun x => if p x then 1 else 0)).sum = xs.countP p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
    split <;> simp [Nat.add_comm]

private theorem sum_count_swap [BEq Vertex] [LawfulBEq Vertex] (xs ys : List Vertex) :
    (xs.map (fun x => ys.count x)).sum = (ys.map (fun y => xs.count y)).sum := by
  induction ys with
  | nil => simpa using sum_indicators xs (fun _ => false)
  | cons y ys ih =>
    simp only [List.count_cons, List.map_cons, List.sum_cons]
    rw [sum_add, ih, Nat.add_comm]
    congr 1
    rw [sum_indicators, List.count_eq_countP]
    apply List.countP_congr
    intro x _
    simp only [beq_iff_eq]
    exact eq_comm

/-- Bucket visits count exactly the indexed entries whose destination was popped.
    Each entry contributes separately even when several entries share a destination. -/
theorem visits_eq_count [BEq Vertex] [LawfulBEq Vertex] (popped destinations : List Vertex)
    (unique : popped.Nodup) :
    (popped.map (fun v => destinations.count v)).sum = destinations.countP popped.contains := by
  rw [sum_count_swap, ← sum_indicators]
  congr 1
  apply List.map_congr_left
  intro v _
  simp [unique.count]

theorem visits_le_indexed [BEq Vertex] [LawfulBEq Vertex] (popped destinations : List Vertex)
    (unique : popped.Nodup) : (popped.map (fun v => destinations.count v)).sum ≤ destinations.length := by
  rw [visits_eq_count popped destinations unique]
  exact List.countP_le_length

end ATPResearch.Theory.FiniteSet
