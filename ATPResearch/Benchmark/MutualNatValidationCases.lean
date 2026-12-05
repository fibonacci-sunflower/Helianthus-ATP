namespace ATPResearch.MutualNatValidationCases

-- The first structural pair in Lean's realizations_enabled_before test.
mutual
  def zeroLeft : Nat → Nat
    | 0 => 0
    | n + 1 => zeroRight n

  def zeroRight : Nat → Nat
    | 0 => 0
    | n + 1 => zeroLeft n
end

-- The Isabelle Functions parity recurrences with Boolean outputs encoded as 0 and 1.
mutual
  def evenIndicator : Nat → Nat
    | 0 => 1
    | n + 1 => oddIndicator n

  def oddIndicator : Nat → Nat
    | 0 => 0
    | n + 1 => evenIndicator n
end

-- The unmodified recurrence from TIP prod/prop_01.
def double : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.succ (Nat.succ (double n))

-- Both alternating states compute the same recurrence.
mutual
  def doubleAlternating : Nat → Nat
    | 0 => 0
    | n + 1 => Nat.succ (Nat.succ (doubleOther n))

  def doubleOther : Nat → Nat
    | 0 => 0
    | n + 1 => Nat.succ (Nat.succ (doubleAlternating n))
end

-- The second state records the last result modulo 3. In the main state its
-- contribution is subtracted from itself, leaving the published computation.
mutual
  def doubleWithResidue : Nat → Nat
    | 0 => 0
    | n + 1 => Nat.succ (Nat.succ (doubleWithResidue n)) + (residue n - residue n)

  def residue : Nat → Nat
    | 0 => 0
    | n + 1 => doubleWithResidue n % 3
end

-- The inserted amount 2 * n equals n + n and is removed before the final successor.
mutual
  def doubleReassociated : Nat → Nat
    | 0 => 0
    | n + 1 => Nat.succ ((2 * n + Nat.succ (doubleReassociated n)) - (n + n)) +
      (reassociatedResidue n - reassociatedResidue n)

  def reassociatedResidue : Nat → Nat
    | 0 => 0
    | n + 1 => doubleReassociated n % 3
end

end ATPResearch.MutualNatValidationCases
