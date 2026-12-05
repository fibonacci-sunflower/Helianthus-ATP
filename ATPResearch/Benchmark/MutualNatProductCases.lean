namespace ATPResearch.MutualNatProductCases

mutual
  def grow : Nat → Nat
    | 0 => 0
    | n + 1 => grow n * previous n + 1

  def previous : Nat → Nat
    | 0 => 3
    | n + 1 => grow n
end

mutual
  def lagLeft : Nat → Nat
    | 0 => 0
    | 1 => 1
    | n + 2 => lagRight (n + 1) * lagRight n + 1

  def lagRight : Nat → Nat
    | 0 => 0
    | 1 => 1
    | n + 2 => lagLeft (n + 1) * lagLeft n + 1
end

mutual
  def lateGrow : Nat → Nat
    | 0 => 0
    | n + 1 => lateGrow n * latePrevious n + 1 + (if n = 12 then 1 else 0)

  def latePrevious : Nat → Nat
    | 0 => 3
    | n + 1 => lateGrow n
end

end ATPResearch.MutualNatProductCases
