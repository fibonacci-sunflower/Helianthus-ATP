import ATPResearch.Search.IntCongruence
import Lean.Elab.Tactic.Grind

open Lean Meta Elab Tactic

private def probe (label : String) (solver : TSyntax ``Lean.Parser.Tactic.tacticSeq) : TacticM Unit := do
  let goal ← getMainGoal
  let saved ← saveState
  let start ← IO.getNumHeartbeats
  let closed ← withCurrHeartbeats <| withoutRecover do
    try
      evalTactic solver
      pure (← getUnsolvedGoals).isEmpty
    catch _ => pure false
  let work := (← IO.getNumHeartbeats) - start
  let proof ← instantiateMVars (mkMVar goal)
  saved.restore
  logInfo m!"{label}: closed={closed && !proof.hasMVar && !proof.hasSorry} raw heartbeats={work}"

elab "compare_congruences" : tactic => do
  probe "omega" (← `(tacticSeq| omega))
  probe "grind" (← `(tacticSeq| grind))
  probe "gcd" (← `(tacticSeq| int_congruence_contradiction))

set_option maxHeartbeats 200000

theorem parityClash (x : Int) (a : 4 ∣ x - 1) (b : 6 ∣ x - 2) : False := by
  compare_congruences
  int_congruence_contradiction

theorem negativeModulus (x : Int) (a : -12 ∣ x - (-5)) (b : 18 ∣ x - 2) : False := by
  compare_congruences
  int_congruence_contradiction

theorem largeSharedFactor (x : Int) (a : 1000002 ∣ x - 7) (b : 1500003 ∣ x - 11) : False := by
  compare_congruences
  int_congruence_contradiction

theorem nonlinearCenter (x y : Int)
    (a : 35 ∣ x * y - 1) (b : 21 ∣ x * y - 2) : False := by
  compare_congruences
  int_congruence_contradiction

theorem lateClash (x y : Int) (_irrelevant : 8 ∣ y - 1)
    (a : 3 ∣ x - 1) (_b : 8 ∣ x - 1) (c : 12 ∣ x - 5) : False := by
  compare_congruences
  int_congruence_contradiction

theorem zeroModulus (x : Int) (a : 0 ∣ x - 3) (b : 8 ∣ x - 1) : False := by
  compare_congruences
  int_congruence_contradiction

example : (6 : Int) ∣ 9 - 3 ∧ (8 : Int) ∣ 9 - 1 := by decide
example : (5 : Int) ∣ 8 - 3 ∧ (7 : Int) ∣ 8 - 1 := by decide

example (x y : Int) (_a : 6 ∣ x - 3) (_b : 8 ∣ x - 1)
    (_c : 6 ∣ y - 2) : True := by
  fail_if_success
    have : False := by int_congruence_contradiction
  trivial

-- Relating distinct centers requires an additional equality-transport step.
example (x y : Int) (same : x = y) (a : 4 ∣ x - 1) (b : 6 ∣ y - 2) : False := by
  compare_congruences
  fail_if_success int_congruence_contradiction
  subst y
  int_congruence_contradiction

#print axioms parityClash
#print axioms negativeModulus
#print axioms largeSharedFactor
#print axioms nonlinearCenter
#print axioms lateClash
#print axioms zeroModulus

elab "compare_remainders" : tactic => do
  evalTactic (← `(tactic| compare_congruences))
  probe "remainder-aware" (← `(tacticSeq| int_remainder_contradiction))

register_option atp.rangeFirst : Bool := {
  defValue := false
  descr := "Run the range-enabled benchmark probe before the pair-only probe."
}

elab "compare_remainder_ranges" : tactic => do
  let pair ← `(tacticSeq| int_remainder_contradiction)
  let range ← `(tacticSeq| int_remainder_range_contradiction)
  if atp.rangeFirst.get (← getOptions) then
    probe "range" range
    probe "pair" pair
  else
    probe "pair" pair
    probe "range" range
  probe "omega" (← `(tacticSeq| omega))
  probe "grind" (← `(tacticSeq| grind))

elab "compare_remainder_ranges_open" : tactic => withMainContext do
  let goals ← getGoals
  let claim ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
  setGoals [claim.mvarId!]
  evalTactic (← `(tactic| compare_remainder_ranges))
  setGoals goals

register_option atp.transportFirst : Bool := {
  defValue := false
  descr := "Run the equality-transport benchmark probe first."
}

elab "compare_congruence_transport" : tactic => do
  let direct ← `(tacticSeq| int_remainder_range_contradiction)
  let transport ← `(tacticSeq| int_congruence_with_equalities)
  if atp.transportFirst.get (← getOptions) then
    probe "transport" transport
    probe "direct" direct
  else
    probe "direct" direct
    probe "transport" transport
  probe "omega" (← `(tacticSeq| omega))
  probe "grind" (← `(tacticSeq| grind))

elab "compare_congruence_transport_open" : tactic => withMainContext do
  let goals ← getGoals
  let claim ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
  setGoals [claim.mvarId!]
  evalTactic (← `(tactic| compare_congruence_transport))
  setGoals goals
