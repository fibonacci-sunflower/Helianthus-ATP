-- Definitions from Evan Lohn, MiniCodePropsLeanSrc, revision
-- 2ddd14beed4220727ba1c0c61709aa35e1f1cf13 (LeanSrc/Definitions.lean).
-- Copyright 2024 Evan Lohn. See benchmarks/data/minicodeprops.LICENSE.md.
namespace ATPResearch.MiniCodePropsCases

def ins: Nat → List Nat → List Nat
  | n, []  =>  [n]
  | n, x::xs => if (n < x) then n :: x :: xs else x :: (ins n xs)

def last: List Nat → Nat
  | [] => 0
  | [x] => x
  | _x::xs => (last xs)

def insort : Nat → List Nat → List Nat
  | n, [] => [n]
  | n, x::xs => if n <= x then n::x::xs else x::(insort n xs)

def sort : List Nat → List Nat
  | [] => []
  | x::xs => insort x (sort xs)

def ins1 : Nat → List Nat → List Nat
  | n, [] => [n]
  | n, x::xs => if n == x then x::xs else x::(ins1 n xs)

def dropWhile : (α → Bool) → List α → List α
  | _, [] => []
  | p, x::xs => if p x then dropWhile p xs else x::xs

def takeWhile : (α → Bool) → List α → List α
  | _, [] => []
  | p, x::xs => if p x then x ::(takeWhile p xs) else []

def delete : Nat → List Nat → List Nat
  | _, [] => []
  | n, x::xs => if n == x then (delete n xs) else x::(delete n xs)

def zip' : List α → List β → List (α × β)
  | [], _ => []
  | _, [] => []
  | x::xs, y::ys => ⟨x, y⟩ :: zip' xs ys

def zipConcat : α → List α → List β → List (α × β)
  | _, _, [] => []
  | x, xs, y::ys => ⟨x, y⟩ :: zip' xs ys

def null : List α → Bool
  | [] => True
  | _ => False

def butlast : List α → List α
  | [] => []
  | [_x] => []
  | x::xs => x::(butlast xs)

end ATPResearch.MiniCodePropsCases
