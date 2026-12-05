namespace ATPResearch.MutualNatDelayedCases

-- The companion agrees with doubling at 0, 1 and 2, and wraps at 3.
mutual
  def doubleWithResidue : Nat → Nat
    | 0 => 0
    | n + 1 => Nat.succ (Nat.succ (doubleWithResidue n)) + (residue n - residue n)

  def residue : Nat → Nat
    | 0 => 0
    | n + 1 => (doubleWithResidue n + 2) % 5
end

mutual
  def doubleReassociated : Nat → Nat
    | 0 => 0
    | n + 1 => Nat.succ ((2 * n + Nat.succ (doubleReassociated n)) - (n + n)) +
      (reassociatedResidue n - reassociatedResidue n)

  def reassociatedResidue : Nat → Nat
    | 0 => 0
    | n + 1 => (doubleReassociated n + 2) % 5
end

end ATPResearch.MutualNatDelayedCases
