import Init.Data.Nat.Lemmas

namespace ATPResearch.EquationalTreeAccumulatorCases

inductive Tree where
  | empty
  | node (left : Tree) (value : Nat) (right : Tree)

def weight : Tree → Nat
  | .empty => 0
  | .node l x r => x + (weight l + weight r)

def weightAcc : Tree → Nat → Nat
  | .empty, acc => acc
  | .node l x r, acc => weightAcc r (weightAcc l (acc + x))

def product : Tree → Nat
  | .empty => 1
  | .node l x r => x * (product l * product r)

def productAcc : Tree → Nat → Nat
  | .empty, acc => acc
  | .node l x r, acc => productAcc r (productAcc l (acc * x))

def count : Tree → Nat
  | .empty => 0
  | .node l _ r => 1 + (count l + count r)

-- Exercise a base branch that needs a reversed rule through a common term.
@[irreducible] def emptyWeight : Nat := 0
@[irreducible] def zeroWitness : Nat := 0

theorem witness_emptyWeight : zeroWitness = emptyWeight := by
  unfold zeroWitness emptyWeight
  rfl

theorem witness_zero : zeroWitness = 0 := by
  unfold zeroWitness
  rfl

def bridgedWeight : Tree → Nat
  | .empty => emptyWeight
  | .node l x r => x + (bridgedWeight l + bridgedWeight r)

end ATPResearch.EquationalTreeAccumulatorCases
