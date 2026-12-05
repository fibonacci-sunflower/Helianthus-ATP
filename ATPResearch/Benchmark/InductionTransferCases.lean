namespace ATPResearch.InductionTransferCases

def swapSum : Nat → Nat → Nat → Nat
  | 0, a, b => a + b
  | n + 1, a, b => swapSum n (b + 1) a

def flipCount : Nat → Bool → Nat → Nat
  | 0, _, acc => acc
  | n + 1, flag, acc => flipCount n (!flag) (acc + 1)

def emitTwice : List Nat → List Nat → List Nat
  | [], out => out
  | x :: xs, out => emitTwice xs (out ++ [x, x])

def doubleSize : List Nat → Nat
  | [] => 0
  | _ :: xs => doubleSize xs + 2

def doubleSizeAlias (xs : List Nat) : Nat := doubleSize xs

def takeBudget : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs => x :: takeBudget n xs

mutual
  def stepLeft : Nat → Nat
    | 0 => 0
    | n + 1 => stepRight n + 1
  def stepRight : Nat → Nat
    | 0 => 0
    | n + 1 => stepLeft n + 1
end

inductive Tree where
  | tip
  | fork (left right : Tree)

def mirror : Tree → Tree
  | .tip => .tip
  | .fork left right => .fork (mirror right) (mirror left)

def tips : Tree → Nat
  | .tip => 1
  | .fork left right => tips left + tips right

end ATPResearch.InductionTransferCases
