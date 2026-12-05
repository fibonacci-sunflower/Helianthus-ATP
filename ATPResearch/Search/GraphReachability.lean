import Lean.Meta.Reduce
import Lean.Meta.LitValues
import Lean.Elab.Tactic.BuiltinTactic

namespace ATPResearch.GraphReachability

abbrev Edges := List (Nat × Nat)

inductive Reachable (edges : Edges) : Nat → Nat → Prop where
  | refl : Reachable edges v v
  | step : (u, v) ∈ edges → Reachable edges v w → Reachable edges u w

def pathCheck (edges : Edges) (start target : Nat) : List Nat → Bool
  | [] => start == target
  | next :: tail => decide ((start, next) ∈ edges) && pathCheck edges next target tail

theorem reachableOfPath (edges : Edges) (start target : Nat) (path : List Nat)
    (valid : pathCheck edges start target path = true) : Reachable edges start target := by
  induction path generalizing start with
  | nil =>
    simp [pathCheck] at valid
    subst target
    exact .refl
  | cons next tail ih =>
    simp only [pathCheck, Bool.and_eq_true, decide_eq_true_eq] at valid
    exact .step valid.1 (ih next valid.2)

def barrierCheck (edges : Edges) (start target : Nat) (vertices : List Nat) : Bool :=
  decide (start ∈ vertices) && !decide (target ∈ vertices) &&
    edges.all (fun (a, b) => !decide (a ∈ vertices) || decide (b ∈ vertices))

private theorem unreachableOfClosed (edges : Edges) (start target : Nat) (inside : Nat → Prop)
    (inStart : inside start) (notTarget : ¬ inside target)
    (closed : ∀ edge ∈ edges, inside edge.1 → inside edge.2) :
    ¬ Reachable edges start target := by
  intro route
  apply notTarget
  clear notTarget
  induction route with
  | refl => exact inStart
  | @step u v w edge _ ih => exact ih (closed (u, v) edge inStart)

theorem unreachableOfBarrier (edges : Edges) (start target : Nat) (vertices : List Nat)
    (valid : barrierCheck edges start target vertices = true) : ¬ Reachable edges start target := by
  simp only [barrierCheck, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true] at valid
  obtain ⟨⟨inStart, notTarget⟩, closed⟩ := valid
  apply unreachableOfClosed edges start target (· ∈ vertices) inStart notTarget
  intro edge member inside
  have preserved := closed edge member
  simpa [inside] using preserved

/-- Vertex labels are bit positions in the separating set. -/
def bitBarrierCheck (edges : Edges) (start target mask : Nat) : Bool :=
  mask.testBit start && !mask.testBit target &&
    edges.all (fun (a, b) => !mask.testBit a || mask.testBit b)

theorem unreachableOfBitBarrier (edges : Edges) (start target mask : Nat)
    (valid : bitBarrierCheck edges start target mask = true) : ¬ Reachable edges start target := by
  simp only [bitBarrierCheck, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at valid
  obtain ⟨⟨inStart, notTarget⟩, closed⟩ := valid
  apply unreachableOfClosed edges start target (fun v => mask.testBit v = true) inStart
  · simp [notTarget]
  · intro edge member inside
    have preserved := closed edge member
    simpa [inside] using preserved

inductive Evidence where
  | path (vertices : List Nat)
  | barrier (vertices : List Nat)
  | exhaustedBudget

private def explore (outgoing : Nat → Edges) (target : Nat) :
    Nat → Array (Nat × List Nat) → Nat → List Nat → Evidence
  | 0, _, _, _ => .exhaustedBudget
  | fuel + 1, queue, cursor, seen =>
    match queue[cursor]? with
    | none => .barrier seen
    | some (vertex, reversePath) =>
      if vertex == target then .path reversePath.reverse
      else
        let (queue, seen) := (outgoing vertex).foldl (fun (pending, known) (source, next) =>
          if source == vertex && !known.contains next then
            (pending.push (next, next :: reversePath), next :: known)
          else (pending, known)) (queue, seen)
        explore outgoing target fuel queue (cursor + 1) seen

/-- Search in input edge order. The path omits the initial vertex. -/
def search (edges : Edges) (start target : Nat) : Evidence :=
  explore (fun _ => edges) target (edges.length + 2) #[(start, [])] 0 [start]

/-- Build outgoing buckets in input order. Sparse labels use the edge-list route. -/
def searchIndexed (edges : Edges) (start target : Nat) : Evidence :=
  let width := edges.foldl (fun width edge => max width (edge.1 + 1)) 0
  if width > 4096 then search edges start target
  else
    let buckets := edges.foldr (fun edge buckets =>
      buckets.modify edge.1 (edge :: ·)) (Array.replicate width ([] : Edges))
    explore (fun vertex => buckets[vertex]?.getD []) target
      (edges.length + 2) #[(start, [])] 0 [start]

open Lean Meta Elab Tactic
private def decodeVertex (term : Expr) : MetaM Nat := do
  let some value ← getNatValue? (← whnf term)
    | throwError "expected a concrete vertex label"
  return value

private partial def decodeEdges (term : Expr) (reversed : Edges := []) : MetaM Edges :=
  withIncRecDepth do
    let term ← whnf term
    if term.isAppOfArity ``List.nil 1 then return reversed.reverse
    unless term.isAppOfArity ``List.cons 3 do
      throwError "expected a concrete edge list"
    let args := term.getAppArgs
    let pair ← whnf args[1]!
    unless pair.isAppOfArity ``Prod.mk 4 do
      throwError "expected a concrete edge pair"
    let fields := pair.getAppArgs
    let edge := (← decodeVertex fields[2]!, ← decodeVertex fields[3]!)
    decodeEdges args[2]! (edge :: reversed)

private def runtimeWitness (algorithm : Edges → Nat → Nat → Evidence)
    (args : Array Expr) (positive : Bool) : TacticM (List Nat) := do
  let start ← IO.monoNanosNow
  let edges ← decodeEdges args[0]!
  let source ← decodeVertex args[1]!
  let target ← decodeVertex args[2]!
  let decoded ← IO.monoNanosNow
  let result := algorithm edges source target
  let searched ← IO.monoNanosNow
  logInfo m!"atp_graph_runtime {decoded - start} {searched - decoded}"
  match result, positive with
  | .path vertices, true | .barrier vertices, false => return vertices
  | _, _ => throwError "search did not produce evidence for this polarity"

/-- Search for a concrete path or a forward-closed separating set, then check it. -/
private def solveGraph (algorithm : Name)
    (runtime : Option (Edges → Nat → Nat → Evidence) := none) (packBarrier := false) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let target ← whnf (← goal.getType)
  let (claim, positive) ←
    if let .forallE _ claim result _ := target then
      if result.isConstOf ``False then pure (claim, false)
      else throwError "expected negated graph reachability"
    else pure (target, true)
  unless claim.isAppOfArity ``Reachable 3 && !claim.hasFVar && !claim.hasMVar do
    throwError "expected a closed graph reachability claim"
  let args := claim.getAppArgs
  let start ← IO.getNumHeartbeats
  let (witness, mask) ← match runtime with
    | some execute =>
      let vertices ← runtimeWitness execute args positive
      let mask := if packBarrier && !positive && vertices.all (· < 4096) then
        some (vertices.foldl (fun bits vertex => bits ||| (1 <<< vertex)) 0)
        else none
      pure (← mkListLit (mkConst ``Nat) (vertices.map mkNatLit), mask)
    | none =>
      let result ← whnf (mkAppN (mkConst algorithm) args)
      let expected := if positive then ``Evidence.path else ``Evidence.barrier
      unless result.isAppOfArity expected 1 do
        throwError "search did not produce evidence for this polarity"
      pure (← reduce result.appArg!, none)
  let searched ← IO.getNumHeartbeats
  let certificateStart ← IO.monoNanosNow
  let checker := if positive then ``reachableOfPath else ``unreachableOfBarrier
  let proof := match mask with
    | some bits => mkAppN (mkConst ``unreachableOfBitBarrier) (args.push (mkNatLit bits))
    | none => mkAppN (mkConst checker) (args.push witness)
  logInfo m!"atp_graph_encoding {if mask.isSome then "bits" else "list"}"
  let .forallE _ condition _ _ ← inferType proof
    | throwError "expected a graph certificate check"
  goal.assign (mkApp proof (← mkDecideProof condition))
  replaceMainGoal []
  let certificateEnd ← IO.monoNanosNow
  let certified ← IO.getNumHeartbeats
  logInfo m!"atp_graph_checker_ns {certificateEnd - certificateStart}"
  logInfo m!"atp_graph_cost {searched - start} {certified - searched}"
  let size ← whnf (← mkAppM ``List.length #[witness])
  logInfo m!"atp_graph_evidence {if positive then "path" else "barrier"} {size}"

elab "graph_reachability" : tactic => solveGraph ``search
elab "graph_reachability_indexed" : tactic => solveGraph ``searchIndexed

elab "graph_reachability_runtime" : tactic => solveGraph ``search (some search)
elab "graph_reachability_runtime_indexed" : tactic => solveGraph ``searchIndexed (some searchIndexed)

elab "graph_reachability_bit_barrier" : tactic => solveGraph ``search (some search) true

end ATPResearch.GraphReachability
