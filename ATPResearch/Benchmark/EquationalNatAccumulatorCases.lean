import Init.Data.List.Basic

namespace ATPResearch.EquationalNatAccumulatorCases

def sumAcc : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => sumAcc xs (acc + x)

def productAcc : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => productAcc xs (x * acc)

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

def factorialAcc : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => factorialAcc n (acc * (n + 1))

end ATPResearch.EquationalNatAccumulatorCases
