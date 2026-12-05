namespace ATPResearch.MutualNatSamplingCases

mutual
  def rotor : Nat → Nat
    | 0 => 0
    | n + 1 => (near n + across n + 4 * far n + 1) % 5

  def near : Nat → Nat
    | 0 => 1
    | n + 1 => (across n + 4) % 5

  def across : Nat → Nat
    | 0 => 3
    | n + 1 => (far n) % 5

  def far : Nat → Nat
    | 0 => 4
    | n + 1 => rotor n
end

mutual
  def fallbackRoot : Nat → Nat
    | 0 => 0
    | n + 1 => fallbackPeer n % 3
  termination_by n => n

  def fallbackPeer : Nat → Nat
    | 0 => 1
    | n + 1 => if n < n then fallbackRoot (n - 1) else (fallbackRoot n + 2) % 3
  termination_by n => n
  decreasing_by all_goals omega
end

end ATPResearch.MutualNatSamplingCases
