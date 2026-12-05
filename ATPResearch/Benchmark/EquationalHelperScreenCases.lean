import Init.Data.List.Basic
import Init.Data.Nat.Lemmas

namespace ATPResearch.EquationalHelperScreenCases

def headerCode : List Nat → Nat
  | 0 :: 7 :: _ => 3
  | _ => 0

def headerAcc : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => if headerCode (x :: xs) = 3 then 0 else headerAcc xs (acc + x)

def wrappedCode (xs : List Nat) : Nat := headerCode xs

def wrappedAcc : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => if wrappedCode (x :: xs) = 3 then 0 else wrappedAcc xs (acc + x)

inductive Tree where
  | empty
  | fork (left right : Tree)

def weight : Tree → Nat
  | .empty => 0
  | .fork l r => 1 + (weight l + weight r)

def allowBranch : Nat → Tree → Bool
  | 1, .fork .empty (.fork _ _) => false
  | _, _ => true

def branchAcc : Tree → Nat → Nat
  | .empty, acc => acc
  | .fork l r, acc =>
    bif allowBranch 1 (.fork l r) then branchAcc r (branchAcc l (acc + 1)) else 0

def normalCode : List Nat → Nat
  | [] => 0
  | _ :: _ => 0

def normalAcc : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => if normalCode (x :: xs) = 3 then 0 else normalAcc xs (acc + x)

end ATPResearch.EquationalHelperScreenCases
