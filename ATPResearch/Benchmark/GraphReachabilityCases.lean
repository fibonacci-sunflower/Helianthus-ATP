import Aesop
import Lean.Elab.Tactic.Grind
import ATPResearch.Search.GraphReachability

open ATPResearch.GraphReachability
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

elab "compare_graph" : tactic => do
  probe "aesop" (← `(tacticSeq| aesop (config := {warnOnNonterminal := false})))
  probe "grind" (← `(tacticSeq| grind))
  probe "aesop with constructors" (← `(tacticSeq| aesop (config := {warnOnNonterminal := false}) (add unsafe constructors Reachable)))
  probe "graph" (← `(tacticSeq| graph_reachability))

set_option maxHeartbeats 200000

private def diamond : Edges := [(0, 1), (0, 2), (1, 3), (2, 3), (3, 0), (0, 1)]
private def components : Edges := [(0, 1), (1, 2), (2, 0), (1, 1), (3, 4), (4, 5), (5, 3)]

theorem viaDiamond : Reachable diamond 0 3 := by
  compare_graph
  graph_reachability

theorem aroundCycle : Reachable components 2 1 := by
  compare_graph
  graph_reachability

theorem differentComponent : ¬ Reachable components 0 5 := by
  compare_graph
  graph_reachability

theorem wrongDirection : ¬ Reachable [(0, 1), (1, 2)] 2 0 := by
  compare_graph
  graph_reachability

theorem isolatedSelf : Reachable [] 8 8 := by
  compare_graph
  graph_reachability

theorem isolatedOther : ¬ Reachable diamond 9 0 := by
  compare_graph
  graph_reachability

example : search diamond 0 3 = .path [1, 3] := by rfl
example : search components 0 5 = .barrier [2, 1, 0] := by rfl
example : pathCheck diamond 0 3 [2, 1, 3] = false := by decide
example : barrierCheck components 0 5 [0, 1] = false := by decide

example : True := by
  fail_if_success
    have : Reachable [(0, 1), (1, 2)] 2 0 := by graph_reachability
  fail_if_success
    have : ¬ Reachable diamond 0 3 := by graph_reachability
  trivial

#print axioms viaDiamond
#print axioms aroundCycle
#print axioms differentComponent
#print axioms wrongDirection
#print axioms isolatedSelf
#print axioms isolatedOther

-- Bits zero and one omit vertex two, even though the set contains its predecessor.
example : bitBarrierCheck [(0, 1), (1, 2)] 0 9 3 = false := by decide
example : bitBarrierCheck [(0, 1), (1, 2)] 0 9 7 = true := by decide
example : ¬ Reachable [(0, 1), (1, 2)] 0 9 := by graph_reachability_bit_barrier
