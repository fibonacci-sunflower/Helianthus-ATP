namespace ATPResearch.JointSymbolicCases

mutual
  def sameA : Nat → Nat
    | 0 => 2
    | n + 1 => sameB n + 4
  def sameB : Nat → Nat
    | 0 => 2
    | n + 1 => sameA n + 4
end

mutual
  def ringA : Nat → Nat
    | 0 => 4
    | n + 1 => ringB n + 2
  def ringB : Nat → Nat
    | 0 => 4
    | n + 1 => ringC n + 5
  def ringC : Nat → Nat
    | 0 => 1
    | n + 1 => ringD n - (n + n)
  def ringD : Nat → Nat
    | 0 => 3
    | n + 1 => ringA n + (n + n) + 3
end

mutual
  def small : Nat → Nat
    | 0 => 1
    | n + 1 => large n
  def large : Nat → Nat
    | 0 => 3
    | n + 1 => small n + 4
end

mutual
  def high : Nat → Nat
    | 0 => 6
    | n + 1 => low n + 7
  def low : Nat → Nat
    | 0 => 2
    | n + 1 => high n - 1
end

mutual
  def unitA : Nat → Nat
    | 0 => 0
    | n + 1 => unitB n + 1
  def unitB : Nat → Nat
    | 0 => 0
    | n + 1 => unitA n + 1
end

end ATPResearch.JointSymbolicCases
