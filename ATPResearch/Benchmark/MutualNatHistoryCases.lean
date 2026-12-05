namespace ATPResearch.MutualNatHistoryCases

mutual
  def lagRoot : Nat → Nat
    | 0 => 0
    | n + 1 => (lagPeer n + 2) % 3
  termination_by n => n

  def lagPeer : Nat → Nat
    | 0 => 2
    | n + 1 => if n = 0 then 0 else (2 * lagRoot n + 2 * lagRoot (n - 1) + 2) % 3
  termination_by n => n
  decreasing_by all_goals omega
end

mutual
  def selfRoot : Nat → Nat
    | 0 => 0
    | n + 1 => if n = 0 then 1 else
        (selfPeer n + 2 * selfRoot (n - 1) + 2 * selfRoot n + 1) % 4
  termination_by n => n
  decreasing_by all_goals omega

  def selfPeer : Nat → Nat
    | 0 => 2
    | n + 1 => (selfRoot n + 3) % 4
  termination_by n => n
end

mutual
  def lateRoot : Nat → Nat
    | 0 => 0
    | n + 1 => (latePeer n + 2) % 3
  termination_by n => n

  def latePeer : Nat → Nat
    | 0 => 2
    | n + 1 => if n = 0 then 0 else if n = 8 then lateRoot (n - 1) else
        (2 * lateRoot n + 2 * lateRoot (n - 1) + 2) % 3
  termination_by n => n
  decreasing_by all_goals omega
end

end ATPResearch.MutualNatHistoryCases
