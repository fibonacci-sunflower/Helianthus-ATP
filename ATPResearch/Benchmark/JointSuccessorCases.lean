namespace ATPResearch.JointSuccessorCases

mutual
  def directA : Nat → Nat
    | 0 => 1
    | n + 1 => directB n
  def directB : Nat → Nat
    | 0 => 3
    | n + 1 => directA n + 4
end

mutual
  def ringA : Nat → Nat
    | 0 => 5
    | n + 1 => ringB n + 3
  def ringB : Nat → Nat
    | 0 => 5
    | n + 1 => ringC n + n + 4
  def ringC : Nat → Nat
    | 0 => 4
    | n + 1 => ringD n - (n + 1)
  def ringD : Nat → Nat
    | 0 => 7
    | n + 1 => ringA n + 5
end

def liftByThree (x : Nat) : Nat := x + 3

@[simp] theorem liftByThree_eq (x : Nat) : liftByThree x = x + 3 := rfl

mutual
  def wrappedA : Nat → Nat
    | 0 => 4
    | n + 1 => liftByThree (wrappedB n)
  def wrappedB : Nat → Nat
    | 0 => 4
    | n + 1 => wrappedA n + 3
end

mutual
  def crossingA : Nat → Nat
    | 0 => 2
    | n + 1 => (crossingB n - 5) + 5 - (5 - crossingB n) + 2
  def crossingB : Nat → Nat
    | 0 => 2
    | n + 1 => crossingA n + 2
end

def plain : Nat → Nat
  | 0 => 0
  | n + 1 => plain n + 2

end ATPResearch.JointSuccessorCases
