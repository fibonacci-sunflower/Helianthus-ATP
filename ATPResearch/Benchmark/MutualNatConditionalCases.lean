namespace ATPResearch.MutualNatConditionalCases

mutual
  def choose : Nat → Nat
    | 0 => 2
    | n + 1 => if n % 3 = 0 then choose n * previous n + 1 else previous n + 1

  def previous : Nat → Nat
    | 0 => 3
    | n + 1 => choose n
end

mutual
  def lateChoose : Nat → Nat
    | 0 => 2
    | n + 1 =>
      if n = 12 then latePrevious n + 1
      else if n % 3 = 0 then lateChoose n * latePrevious n + 1 else latePrevious n + 1

  def latePrevious : Nat → Nat
    | 0 => 3
    | n + 1 => lateChoose n
end

end ATPResearch.MutualNatConditionalCases
