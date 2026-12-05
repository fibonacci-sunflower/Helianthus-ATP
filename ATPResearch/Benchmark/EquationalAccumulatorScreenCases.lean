import Init.Data.List.Basic

namespace ATPResearch.EquationalAccumulatorScreenCases

inductive Steps where
  | empty
  | reset
  | next (steps : Steps)

def addAcc : Steps → Nat → Nat
  | .empty, acc => acc
  | .reset, _ => 0
  | .next t, acc => addAcc t (acc + 0)

def appendAcc : Steps → List Nat → List Nat
  | .empty, acc => acc
  | .reset, _ => []
  | .next t, acc => appendAcc t (acc ++ [])

end ATPResearch.EquationalAccumulatorScreenCases
