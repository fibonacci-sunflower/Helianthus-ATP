namespace ATPResearch.MutualNatLiftedModulusCases

mutual
  def choose : Nat → Nat
    | 0 => 5
    | n + 1 => if choose n % 2 = 0 then previous n else choose n * previous n + choose n

  def previous : Nat → Nat
    | 0 => 5
    | n + 1 => choose n
end

mutual
  def longer : Nat → Nat
    | 0 => 5
    | n + 1 => if longer n % 2 = 0 then longerPeer n + 1 else longerPeer n

  def longerPeer : Nat → Nat
    | 0 => 4
    | n + 1 => 2 * (longer n + longerPeer n)
end

end ATPResearch.MutualNatLiftedModulusCases
