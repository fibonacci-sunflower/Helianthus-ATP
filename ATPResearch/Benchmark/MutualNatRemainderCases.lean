namespace ATPResearch.MutualNatRemainderCases

mutual
  def rise : Nat → Nat
    | 0 => 0
    | n + 1 => (ahead n + 1) + 1

  def ahead : Nat → Nat
    | 0 => 1
    | n + 1 => rise n + (1 + 3)
end

mutual
  def lateRise : Nat → Nat
    | 0 => 0
    | n + 1 => lateAhead n + 2 + (if n = 12 then 1 else 0)

  def lateAhead : Nat → Nat
    | 0 => 1
    | n + 1 => lateRise n + 4
end

mutual
  def subRoot : Nat → Nat
    | 0 => 0
    | n + 1 => subPeer n - 1

  def subPeer : Nat → Nat
    | 0 => 3
    | n + 1 => subRoot n + 5
end

end ATPResearch.MutualNatRemainderCases
