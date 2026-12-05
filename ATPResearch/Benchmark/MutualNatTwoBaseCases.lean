namespace ATPResearch.MutualNatTwoBaseCases

mutual
  def mixedRoot : Nat → Nat
    | 0 => 0
    | n + 1 => mixedPeer n

  def mixedPeer : Nat → Nat
    | 0 => 1
    | 1 => 2
    | n + 2 => (2 * mixedRoot (n + 1) + 2 * mixedRoot n + 1) % 3
end

mutual
  def lateLeft : Nat → Nat
    | 0 | 1 => 1
    | n + 2 => (lateRight (n + 1) + lateRight n) % 2

  def lateRight : Nat → Nat
    | 0 | 1 => 1
    | n + 2 => if n = 8 then 0 else (lateLeft (n + 1) + lateLeft n) % 2
end

end ATPResearch.MutualNatTwoBaseCases
