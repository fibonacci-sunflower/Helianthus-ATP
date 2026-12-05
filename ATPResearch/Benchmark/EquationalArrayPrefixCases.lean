import Init.Data.Array.Lemmas
import Init.Data.List.TakeDrop

namespace ATPResearch.EquationalArrayPrefixCases

def copyAux (original : List α) (out : Array α) : List α → List α
  | [] => original
  | x :: rest => copyAux original (out.push x) rest

def copied (xs : List α) : List α := copyAux xs #[] xs

def small (n : Nat) : Bool := decide (n < 3)

def takeSmallAux (out : Array Nat) : List Nat → List Nat
  | [] => out.toList
  | x :: rest => if small x then takeSmallAux (out.push x) rest else out.toList

def takeSmall (xs : List Nat) : List Nat := takeSmallAux #[] xs

end ATPResearch.EquationalArrayPrefixCases
