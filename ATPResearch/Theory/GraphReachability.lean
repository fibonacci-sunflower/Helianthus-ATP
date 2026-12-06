import ATPResearch.Search.GraphReachability
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.List.Perm
import Lean.Elab.Tactic.Omega

namespace ATPResearch.Theory.GraphReachability

open ATPResearch.GraphReachability

def pack (vertices : List Nat) : Nat :=
  vertices.foldl (fun bits vertex => bits ||| (1 <<< vertex)) 0

private theorem fold_testBit (vertices : List Nat) (bits vertex : Nat) :
    (vertices.foldl (fun bits next => bits ||| (1 <<< next)) bits).testBit vertex =
      (bits.testBit vertex || decide (vertex ∈ vertices)) := by
  induction vertices generalizing bits with
  | nil => simp
  | cons head tail ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [List.mem_cons, eq_comm, Bool.or_assoc]

theorem testBit_pack (vertices : List Nat) (vertex : Nat) :
    (pack vertices).testBit vertex = decide (vertex ∈ vertices) := by
  simp [pack, fold_testBit]

theorem packed_checker_eq (edges : Edges) (start target : Nat) (vertices : List Nat) :
    bitBarrierCheck edges start target (pack vertices) = barrierCheck edges start target vertices := by
  simp [bitBarrierCheck, barrierCheck, testBit_pack]

theorem pack_lt_two_pow (vertices : List Nat) (width : Nat)
    (bounded : ∀ v ∈ vertices, v < width) : pack vertices < 2 ^ width := by
  apply Nat.lt_pow_two_of_testBit
  intro v high
  rw [testBit_pack]
  exact decide_eq_false (fun member => Nat.not_lt_of_ge high (bounded v member))

/-- Discovery through an outgoing edge preserves the path invariant. -/
theorem reachable_extend {edges : Edges} {start source target : Nat}
    (path : Reachable edges start source) (edge : (source, target) ∈ edges) :
    Reachable edges start target := by
  induction path with
  | refl => exact .step edge .refl
  | step first _ ih => exact .step first (ih edge)

private theorem reachable_mem_of_closed {edges : Edges} {start target : Nat} {vertices : List Nat}
    (route : Reachable edges start target) (initial : start ∈ vertices)
    (closed : ∀ edge ∈ edges, edge.1 ∈ vertices → edge.2 ∈ vertices) : target ∈ vertices := by
  induction route with
  | refl => exact initial
  | @step u v w edge _ ih => exact ih (closed (u, v) edge initial)

theorem exhaustive_coverage (edges : Edges) (start : Nat) (discovered processed : List Nat)
    (initial : start ∈ discovered)
    (witnessed : ∀ v ∈ discovered, Reachable edges start v)
    (scanned : discovered ⊆ processed)
    (successors : ∀ edge ∈ edges, edge.1 ∈ processed → edge.2 ∈ discovered)
    (target : Nat) : Reachable edges start target ↔ target ∈ discovered :=
  ⟨fun route => reachable_mem_of_closed route initial (fun edge member source => successors edge member (scanned source)),
    fun member => witnessed target member⟩

theorem discovered_count (edges : Edges) (start : Nat) (discovered : List Nat)
    (unique : discovered.Nodup)
    (destinations : discovered ⊆ start :: edges.map Prod.snd) :
    discovered.length ≤ edges.length + 1 := by
  simpa using unique.length_le_of_subset destinations

theorem enough_queue_checks (edges : Edges) (start : Nat) (discovered : List Nat)
    (unique : discovered.Nodup)
    (destinations : discovered ⊆ start :: edges.map Prod.snd) :
    discovered.length + 1 ≤ edges.length + 2 := by
  have bound := discovered_count edges start discovered unique destinations
  omega

end ATPResearch.Theory.GraphReachability
