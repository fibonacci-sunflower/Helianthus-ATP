namespace ATPResearch.JointExactCases

mutual
  def sameFirst : Nat → Nat
    | 0 => 5
    | n + 1 => sameSecond n + 3
  def sameSecond : Nat → Nat
    | 0 => 5
    | n + 1 => sameThird n + 3
  def sameThird : Nat → Nat
    | 0 => 5
    | n + 1 => sameFirst n + 3
end

mutual
  def fourFirst : Nat → Nat
    | 0 => 3
    | n + 1 => fourSame n + 2
  def fourSame : Nat → Nat
    | 0 => 3
    | n + 1 => fourShifted n + 4
  def fourShifted : Nat → Nat
    | 0 => 1
    | n + 1 => fourGrowing n - n + 1
  def fourGrowing : Nat → Nat
    | 0 => 2
    | n + 1 => fourFirst n + n + 2
end

mutual
  def shiftLow : Nat → Nat
    | 0 => 2
    | n + 1 => shiftHigh n - 1
  def shiftHigh : Nat → Nat
    | 0 => 5
    | n + 1 => shiftLow n + 5
end

mutual
  def stationary : Nat → Nat
    | 0 => 1
    | n + 1 => growing n - (n + n)
  def growing : Nat → Nat
    | 0 => 1
    | n + 1 => stationary n + ((n + 1) + (n + 1))
end

mutual
  def canonicalA : Nat → Nat
    | 0 => 4
    | n + 1 => canonicalB n + 1
  def canonicalB : Nat → Nat
    | 0 => 4
    | n + 1 => canonicalA n + 1
end

end ATPResearch.JointExactCases
