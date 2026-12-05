import ATPResearch.Benchmark.EquationalCases

-- Equation ports for the tree-map family from Isabelle2023, HOL-Library.Tree.
namespace ATPResearch.EquationalJoinCases

open ATPResearch.EquationalCases (Tree)

def mapNodes (f : α → β) : Tree α → Tree β
  | .empty => .empty
  | .node l x r => .node (mapNodes f l) (f x) (mapNodes f r)

def preorder : Tree α → List α
  | .empty => []
  | .node l x r => x :: (preorder l ++ preorder r)

def postorder : Tree α → List α
  | .empty => []
  | .node l x r => postorder l ++ (postorder r ++ [x])

def nodeCount : Tree α → Nat
  | .empty => 0
  | .node l _ r => nodeCount l + nodeCount r + 1

end ATPResearch.EquationalJoinCases
