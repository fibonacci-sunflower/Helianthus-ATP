namespace ATPResearch.JointRootCases

mutual
  def carryA : Nat → Nat
    | 0 => 3
    | n + 1 => carryA n + (carryB n - carryB n) + 4
  def carryB : Nat → Nat
    | 0 => 1
    | n + 1 => if n = 4 then carryA n + 3 else carryA n + 2
end

def conditionalAdd (n value : Nat) : Nat :=
  if n = 2 then value + 5 else 5 + value

@[simp] theorem conditionalAdd_eq (n value : Nat) : conditionalAdd n value = value + 5 := by
  simp [conditionalAdd, Nat.add_comm]

mutual
  def branchA : Nat → Nat
    | 0 => 6
    | n + 1 => (branchB n - branchB n) + conditionalAdd n (branchA n)
  def branchB : Nat → Nat
    | 0 => 9
    | n + 1 => branchA n + 8
end

def addSeven (n : Nat) : Nat := n + 7

@[simp] theorem addSeven_eq (n : Nat) : addSeven n = n + 7 := rfl

@[simp] theorem seven_mul_add_one (n : Nat) : 7 * (n + 1) = 7 * n + 7 :=
  Nat.mul_succ 7 n

mutual
  def fallbackA : Nat → Nat
    | 0 => 2
    | n + 1 => addSeven (fallbackA n) + (fallbackB n - fallbackB n)
  def fallbackB : Nat → Nat
    | 0 => 4
    | n + 1 => if n < 5 then fallbackA n + 9 else fallbackA n + 10
end

end ATPResearch.JointRootCases
