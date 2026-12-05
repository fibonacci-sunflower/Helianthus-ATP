import Init.Data.Array.Lemmas
import Init.Data.List.TakeDrop

namespace ATPResearch.EquationalExternalRefutationCases

-- OCaml 5.3.0, stdlib/list.ml, length_aux. The counter uses mathematical Nat.
def lengthAux : List Nat → Nat → Nat
  | [], count => count
  | _ :: rest, count => lengthAux rest (count + 1)

def isOne (n : Nat) : Bool := n == 1

-- OCaml 5.3.0 find_index specialized to isOne, with the input argument first.
def firstIndexAux : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: rest, index =>
    if isOne x then some index else firstIndexAux rest (index + 1)

def firstIndex : List Nat → Option Nat
  | [] => none
  | x :: rest => if isOne x then some 0 else (firstIndex rest).map Nat.succ

def positive (n : Nat) : Bool := decide (0 < n)

-- Lean 4.36.0 List.takeWhileTR.go, specialized to positive Nat values.
def takePositiveAux (original : List Nat) : List Nat → Array Nat → List Nat
  | [], _ => original
  | x :: rest, out =>
    bif positive x then takePositiveAux original rest (out.push x) else out.toList

def takePositive (xs : List Nat) : List Nat := takePositiveAux xs xs #[]

-- SICP §2.2.2. Specialize the leaves to Nat and make the three Scheme cases explicit.
inductive SExp where
  | nil
  | atom (value : Nat)
  | pair (left right : SExp)

def countLeaves : SExp → Nat
  | .nil => 0
  | .atom _ => 1
  | .pair left right => countLeaves left + countLeaves right

-- Left-to-right leaf list specified by SICP exercise 2.28.
def fringe : SExp → List Nat
  | .nil => []
  | .atom value => [value]
  | .pair left right => fringe left ++ fringe right

end ATPResearch.EquationalExternalRefutationCases
