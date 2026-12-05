namespace ATPResearch.MutualNatTransitionCases

mutual
  def turn : Nat → Nat
    | 0 => 0
    | n + 1 => (middle n + 7) % 8

  def middle : Nat → Nat
    | 0 => 2
    | n + 1 => (far n + 6) % 8

  def far : Nat → Nat
    | 0 => 5
    | n + 1 => (turn n + 6) % 8
end

end ATPResearch.MutualNatTransitionCases
