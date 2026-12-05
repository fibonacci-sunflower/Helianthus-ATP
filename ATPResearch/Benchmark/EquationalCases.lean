import ATPResearch.Benchmark.InductionTransferCases

-- Ports of prod/prop_12.smt2 and tip2015/tree_Flatten2.smt2 from TIP at
-- revision bace5b2f0e45d526ec82ce5de6b25fe024984161.
namespace ATPResearch.EquationalCases

def reverseAcc : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc => reverseAcc xs (x :: acc)

inductive Tree (α : Type u) where
  | empty
  | node (left : Tree α) (value : α) (right : Tree α)

def flatten : Tree α → List α
  | .empty => []
  | .node left value right => flatten left ++ ([value] ++ flatten right)

def flattenAcc : Tree α → List α → List α
  | .empty, acc => acc
  | .node left value right, acc => flattenAcc left (value :: flattenAcc right acc)

end ATPResearch.EquationalCases
