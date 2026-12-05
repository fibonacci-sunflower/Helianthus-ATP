namespace ATPResearch.JointAffineCases

mutual
  def steady : Nat → Nat
    | 0 => 2
    | n + 1 => climb n - (n + n)
  def climb : Nat → Nat
    | 0 => 2
    | n + 1 => steady n + ((n + 1) + (n + 1))
end

mutual
  def slow : Nat → Nat
    | 0 => 2
    | n + 1 => medium n - n + 2
  def medium : Nat → Nat
    | 0 => 1
    | n + 1 => rapid n - (n + n) + 2
  def rapid : Nat → Nat
    | 0 => 1
    | n + 1 => slow n + (n + n + n) + 3
end

mutual
  def stride : Nat → Nat
    | 0 => 3
    | n + 1 => pace n + (n + n) + 3
  def pace : Nat → Nat
    | 0 => 3
    | n + 1 => stride n - (n + n) + 1
end

def bumpAt (k n : Nat) : Nat := if n = k then 2 else 0

mutual
  def earlySteady : Nat → Nat
    | 0 => 0
    | n + 1 => earlySpike n - bumpAt 2 n
  def earlySpike : Nat → Nat
    | 0 => 0
    | n + 1 => earlySteady n + bumpAt 2 (n + 1)
end

mutual
  def lateSteady : Nat → Nat
    | 0 => 0
    | n + 1 => lateSpike n - bumpAt 3 n
  def lateSpike : Nat → Nat
    | 0 => 0
    | n + 1 => lateSteady n + bumpAt 3 (n + 1)
end

end ATPResearch.JointAffineCases
