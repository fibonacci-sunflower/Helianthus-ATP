namespace ATPResearch.MutualNatEarlyCases

mutual
  def advance : Nat → Nat
    | 0 => 5
    | n + 1 => (advance n - 3 * n) + (n + (n + n)) + 3 +
      (phase n - phase n) + (window n - window n)

  def phase : Nat → Nat
    | 0 => 1
    | n + 1 => window n % 2 + 1

  def window : Nat → Nat
    | 0 => 0
    | n + 1 => advance n % 4
end

end ATPResearch.MutualNatEarlyCases
