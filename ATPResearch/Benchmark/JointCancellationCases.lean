namespace ATPResearch.JointCancellationCases

def weight (n : Nat) : Nat := 3 * n

mutual
  def erasedA : Nat → Nat
    | 0 => 4
    | n + 1 => (erasedA n - erasedA n) + (weight (erasedB n) - weight (erasedB n)) + (n + n + 6)
  def erasedB : Nat → Nat
    | 0 => 7
    | n + 1 => if n < 5 then erasedA n + 5 else erasedA n + 6
end

def pushFour (n : Nat) : Nat := n + 4

@[simp] theorem pushFour_eq (n : Nat) : pushFour n = n + 4 := rfl

mutual
  def partialA : Nat → Nat
    | 0 => 5
    | n + 1 => (partialB n - partialB n) + pushFour (partialB n)
  def partialB : Nat → Nat
    | 0 => 4
    | n + 1 => partialA n + 2
end

def pushSix (n : Nat) : Nat := n + 6

@[simp] theorem pushSix_eq (n : Nat) : pushSix n = n + 6 := rfl

mutual
  def restoreA : Nat → Nat
    | 0 => 4
    | n + 1 => (restoreB n - restoreB n) + pushSix (n + n)
  def restoreB : Nat → Nat
    | 0 => 7
    | n + 1 => restoreA n + 5
end

mutual
  def crossingA : Nat → Nat
    | 0 => 2
    | n + 1 => (crossingB n - 7) + 7 - (7 - crossingB n) + 3
  def crossingB : Nat → Nat
    | 0 => 2
    | n + 1 => crossingA n + 3
end

end ATPResearch.JointCancellationCases
