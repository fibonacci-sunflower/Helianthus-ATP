namespace ATPResearch.JointProbeCases

mutual
  def accumulateFirst : Nat → Nat
    | 0 => 8
    | n + 1 => accumulateSecond n + 3
  def accumulateSecond : Nat → Nat
    | 0 => 8
    | n + 1 => accumulateFirst n + 3
end

mutual
  def shiftA : Nat → Nat
    | 0 => 4
    | n + 1 => shiftB n + 4
  def shiftB : Nat → Nat
    | 0 => 2
    | n + 1 => shiftC n - 3
  def shiftC : Nat → Nat
    | 0 => 7
    | n + 1 => shiftA n + 5
end

mutual
  def loopA : Nat → Nat
    | 0 => 3
    | n + 1 => loopB n + 3
  def loopB : Nat → Nat
    | 0 => 3
    | n + 1 => loopC n + 5
  def loopC : Nat → Nat
    | 0 => 1
    | n + 1 => loopD n - n + 2
  def loopD : Nat → Nat
    | 0 => 2
    | n + 1 => loopA n + n + 3
end

mutual
  def identityFront : Nat → Nat
    | 0 => 0
    | n + 1 => identityBack n + 1
  def identityBack : Nat → Nat
    | 0 => 0
    | n + 1 => identityFront n + 1
end

def impulse (n : Nat) : Nat := if n = 4 then 3 else 0

mutual
  def calm : Nat → Nat
    | 0 => 0
    | n + 1 => spiking n - impulse n
  def spiking : Nat → Nat
    | 0 => 0
    | n + 1 => calm n + impulse (n + 1)
end

end ATPResearch.JointProbeCases
