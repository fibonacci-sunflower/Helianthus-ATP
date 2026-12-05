namespace ATPResearch.JointNormalizationCases

mutual
  def scaledA : Nat → Nat
    | 0 => 4
    | n + 1 => scaledB n + 5
  def scaledB : Nat → Nat
    | 0 => 4
    | n + 1 => scaledA n + 5
end

mutual
  def signedA : Nat → Nat
    | 0 => 6
    | n + 1 => signedB n + n + 7
  def signedB : Nat → Nat
    | 0 => 2
    | n + 1 => signedC n - (n + 5)
  def signedC : Nat → Nat
    | 0 => 9
    | n + 1 => signedA n + 6
end

mutual
  def guardedA : Nat → Nat
    | 0 => 3
    | n + 1 => guardedB n - (n + n)
  def guardedB : Nat → Nat
    | 0 => 4
    | n + 1 => guardedA n + (n + n) + 4
end

mutual
  def crossingA : Nat → Nat
    | 0 => 1
    | n + 1 => (crossingB n - 3) + 3 - (3 - crossingB n) + 1
  def crossingB : Nat → Nat
    | 0 => 1
    | n + 1 => crossingA n + 1
end

mutual
  def delayedA : Nat → Nat
    | 0 => 1
    | n + 1 => if n = 2 then delayedB n + 2 else delayedB n + 1
  def delayedB : Nat → Nat
    | 0 => 1
    | n + 1 => delayedA n + 1
end

def linear : Nat → Nat
  | 0 => 0
  | n + 1 => linear n + 1

end ATPResearch.JointNormalizationCases
