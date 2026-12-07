import Lean
import Std.Data.HashMap.Lemmas

open Lean Meta Elab Tactic

namespace Helianthus.FiniteMap

private theorem mergeHits {α : Type} (p q : Prop) [Decidable p] [Decidable q]
    (hit miss : α) :
    (if p then hit else if q then hit else miss) =
      (if p ∨ q then hit else miss) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private partial def isKeyTest (test : Expr) : Bool :=
  test.isAppOfArity ``Eq 3 ||
    (test.isAppOfArity ``Or 2 &&
      isKeyTest test.appFn!.appArg! && isKeyTest test.appArg!)

private def guard? (groupHits : Bool) (side : Expr) : Option Expr := do
  guard (side.isAppOfArity ``ite 5)
  let test := side.getAppArgs[1]!
  guard (if groupHits then isKeyTest test else test.isAppOfArity ``Eq 3)
  return test

private theorem missLeft {p q : Prop} (miss : ¬ (p ∨ q)) : ¬ p :=
  fun hit => miss (Or.inl hit)

private theorem missRight {p q : Prop} (miss : ¬ (p ∨ q)) : ¬ q :=
  fun hit => miss (Or.inr hit)

private partial def atomicMisses (test proof : Expr) (facts : Array Hypothesis) :
    Array Hypothesis :=
  if test.isAppOfArity ``Or 2 then
    let left := test.appFn!.appArg!
    let right := test.appArg!
    let facts := atomicMisses left (mkApp3 (mkConst ``missLeft) left right proof) facts
    atomicMisses right (mkApp3 (mkConst ``missRight) left right proof) facts
  else
    facts.push { userName := `keyMiss, type := mkNot test, value := proof }

private inductive LookupMode where
  | split | grouped | propagate
  deriving BEq

private partial def solve (goal : MVarId) (remaining : IO.Ref Nat) (mode : LookupMode) : TacticM Unit := do
  let groupHits := mode != .split
  setGoals [goal]
  evalTactic (← `(tactic|
    simp (config := { failIfUnchanged := false }) only [
      Std.HashMap.getElem?_insert, Std.HashMap.getElem?_erase, Std.HashMap.getElem?_empty,
      beq_iff_eq, ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self, *]))
  if groupHits && !(← getGoals).isEmpty then
    evalTactic (← `(tactic|
      simp (config := { failIfUnchanged := false }) only [
        mergeHits, or_assoc, or_left_comm, or_comm, ite_eq_left, ite_eq_right, *]))
  if (← getGoals).isEmpty then return
  let goal ← getMainGoal
  let target ← goal.getType
  let some (_, left, right) := target.eq? | throwError "expected a lookup equality"
  let some condition := guard? groupHits left <|> guard? groupHits right | do
    evalTactic (← `(tactic| first | rfl | (subst_vars; contradiction)))
    return
  if (← remaining.get) == 0 then throwError "finite map split budget exhausted"
  remaining.modify (· - 1)
  let (hit, miss) ← goal.byCases condition
  solve hit.mvarId remaining mode
  let missGoal ← if mode == .propagate && condition.isAppOfArity ``Or 2 then do
    let facts := atomicMisses condition (mkFVar miss.fvarId) #[]
    pure (← miss.mvarId.assertHypotheses facts).2
  else pure miss.mvarId
  solve missGoal remaining mode

private def isLookup (side : Expr) : Bool :=
  side.isAppOfArity ``GetElem?.getElem? 7 &&
    side.getAppArgs[0]!.isAppOf ``Std.HashMap

private def runLookup (limit : Nat) (mode : LookupMode) : TacticM Unit := focus do
  evalTactic (← `(tactic| intros))
  let goal ← getMainGoal
  let some (_, left, right) := (← goal.getType).eq?
    | throwError "expected a hash map lookup equality"
  unless isLookup left || isLookup right do
    throwError "expected a hash map lookup on one side of the equality"
  let remaining ← IO.mkRef limit
  solve goal remaining mode
  logInfo m!"atp_map_splits {limit - (← remaining.get)}"

/-- Prove lookup equalities by splitting on the exposed key test, with a shared split budget. -/
elab "finite_map_lookup " limit:num : tactic => runLookup limit.getNat .split

/-- Group adjacent updates with the same hit value before splitting. -/
elab "finite_map_lookup_grouped " limit:num : tactic => runLookup limit.getNat .grouped

/-- Group equal hits and expose the individual key inequalities when a group misses. -/
elab "finite_map_lookup_propagate " limit:num : tactic => runLookup limit.getNat .propagate

end Helianthus.FiniteMap
