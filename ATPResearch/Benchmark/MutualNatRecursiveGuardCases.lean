namespace ATPResearch.MutualNatRecursiveGuardCases

mutual
  def choose : Nat → Nat
    | 0 => 4
    | n + 1 => if choose n % 3 = 0 then choose n * previous n + 1 else previous n + 1

  def previous : Nat → Nat
    | 0 => 6
    | n + 1 => choose n
end

mutual
  def fullValue : Nat → Nat
    | 0 => 4
    | n + 1 =>
      if fullValue n % 3 = 0 ∨ 100 ≤ fullValue n then
        fullValue n * fullPrevious n + 1
      else fullPrevious n + 1

  def fullPrevious : Nat → Nat
    | 0 => 6
    | n + 1 => fullValue n
end

mutual
  def otherModulus : Nat → Nat
    | 0 => 4
    | n + 1 =>
      if otherModulus n % 3 = 0 ∨ otherModulus n % 10 = 2 then
        otherModulus n * otherPrevious n + 1
      else otherPrevious n + 1

  def otherPrevious : Nat → Nat
    | 0 => 6
    | n + 1 => otherModulus n
end

end ATPResearch.MutualNatRecursiveGuardCases
