namespace ATPResearch.MutualNatGuardCases

mutual
  def zeroRoot : Nat → Nat
    | 0 => 0
    | n + 1 => (zeroPeer n + 3) % 4
  termination_by n => n

  def zeroPeer : Nat → Nat
    | 0 => 2
    | n + 1 => (zeroRoot n + 3) % 4
  termination_by n => n
end

mutual
  def deadRoot : Nat → Nat
    | 0 => 0
    | n + 1 => (deadPeer n + 3) % 4
  termination_by n => n

  def deadPeer : Nat → Nat
    | 0 => 2
    | n + 1 => if Nat.succ n ≤ n then deadRoot (n - 1) else (deadRoot n + 3) % 4
  termination_by n => n
  decreasing_by all_goals omega
end

mutual
  def liveRoot : Nat → Nat
    | 0 => 0
    | n + 1 => (livePeer n + 3) % 4
  termination_by n => n

  def livePeer : Nat → Nat
    | 0 => 2
    | n + 1 => if n = 12 then liveRoot (n - 2) else (liveRoot n + 3) % 4
  termination_by n => n
  decreasing_by all_goals omega
end

end ATPResearch.MutualNatGuardCases
