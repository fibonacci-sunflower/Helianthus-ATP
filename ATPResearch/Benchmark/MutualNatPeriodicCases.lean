namespace ATPResearch.MutualNatPeriodicCases

mutual
  def clock : Nat → Nat
    | 0 => 0
    | n + 1 => nextPhase n

  def nextPhase : Nat → Nat
    | 0 => 1
    | n + 1 => lastPhase n

  def lastPhase : Nat → Nat
    | 0 => 2
    | n + 1 => clock n
end

mutual
  def dial : Nat → Nat
    | 0 => 0
    | n + 1 => (4 - mirrorDial n) % 4

  def mirrorDial : Nat → Nat
    | 0 => 3
    | n + 1 => (6 - dial n) % 4
end

mutual
  def drift : Nat → Nat
    | 0 => 0
    | n + 1 => (lateJump n + 1) % 3

  def lateJump : Nat → Nat
    | 0 => 0
    | n + 1 => if n = 7 then (drift n + 2) % 3 else (drift n + 1) % 3
end

end ATPResearch.MutualNatPeriodicCases
