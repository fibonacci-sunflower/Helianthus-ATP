namespace ATPResearch.JointInductionCases

mutual
  def countFirst : Nat → Nat
    | 0 => 0
    | n + 1 => countSecond n + 1
  def countSecond : Nat → Nat
    | 0 => 0
    | n + 1 => countFirst n + 1
end

mutual
  def doubleFirst : Nat → Nat
    | 0 => 0
    | n + 1 => doubleSecond n + 2
  def doubleSecond : Nat → Nat
    | 0 => 0
    | n + 1 => doubleThird n + 2
  def doubleThird : Nat → Nat
    | 0 => 0
    | n + 1 => doubleFirst n + 2
end

mutual
  def quietFirst : Nat → Nat
    | 0 => 0
    | n + 1 => quietSecond n
  def quietSecond : Nat → Nat
    | 0 => 0
    | n + 1 => quietFirst n
end

mutual
  def high : Nat → Nat
    | 0 => 1
    | n + 1 => low n + 2
  def low : Nat → Nat
    | 0 => 0
    | n + 1 => high n
end

mutual
  def cold : Nat → Nat
    | 0 => 0
    | n + 1 => warm n - n
  def warm : Nat → Nat
    | 0 => 0
    | n + 1 => cold n + (n + 1)
end

def solo : Nat → Nat
  | 0 => 0
  | n + 1 => solo n + 1

def leaf : Nat → Nat
  | 0 => 0
  | n + 1 => leaf n

def stem : Nat → Nat
  | 0 => 0
  | n + 1 => stem n + leaf n + 1

end ATPResearch.JointInductionCases
