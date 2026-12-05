namespace ATPResearch.JointHelperCases

def stretch (n : Nat) : Nat := 3 * n + 2

mutual
  def strideA : Nat → Nat
    | 0 => 2
    | n + 1 => (strideA n - 3 * n) + stretch n + (strideB n - strideB n) + 2
  def strideB : Nat → Nat
    | 0 => 5
    | n + 1 => if n = 4 then strideA n + 8 else strideA n + 7
end

def innerAdd (n : Nat) : Nat := n + 6

def outerAdd (n : Nat) : Nat := innerAdd n

@[simp] theorem innerAdd_eq (n : Nat) : innerAdd n = n + 6 := rfl

@[simp] theorem outerAdd_eq (n : Nat) : outerAdd n = innerAdd n := rfl

mutual
  def chainA : Nat → Nat
    | 0 => 8
    | n + 1 => outerAdd (chainA n) + (chainB n - chainB n)
  def chainB : Nat → Nat
    | 0 => 5
    | n + 1 => chainA n + 3
end

def bump (n : Nat) : Nat := n + 2

@[simp] theorem bump_eq (n : Nat) : bump n = n + 2 := rfl

mutual
  def repeatA : Nat → Nat
    | 0 => 4
    | n + 1 => bump (repeatA n - n) + bump n + (repeatB n - repeatB n)
  def repeatB : Nat → Nat
    | 0 => 5
    | n + 1 => repeatA n + 5
end

def conditionalBump (n : Nat) : Nat := if n = 0 then 5 + n else n + 5

@[simp] theorem conditionalBump_eq (n : Nat) : conditionalBump n = n + 5 := by
  simp [conditionalBump, Nat.add_comm]

mutual
  def conditionalA : Nat → Nat
    | 0 => 3
    | n + 1 => conditionalBump (conditionalA n) + (conditionalB n - conditionalB n)
  def conditionalB : Nat → Nat
    | 0 => 5
    | n + 1 => conditionalA n + 7
end

end ATPResearch.JointHelperCases
