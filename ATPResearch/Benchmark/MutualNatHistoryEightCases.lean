namespace ATPResearch.MutualNatHistoryEightCases

mutual
  def turn : Nat → Nat
    | 0 => 0
    | n + 1 => (middle n + 7) % 8
  termination_by n => n

  def middle : Nat → Nat
    | 0 => 2
    | n + 1 => (far n + 6) % 8
  termination_by n => n

  def far : Nat → Nat
    | 0 => 5
    | n + 1 => if n = 0 then 6 else (4 * turn n + 5 * turn (n - 1) + 3) % 8
  termination_by n => n
  decreasing_by all_goals omega
end

end ATPResearch.MutualNatHistoryEightCases
