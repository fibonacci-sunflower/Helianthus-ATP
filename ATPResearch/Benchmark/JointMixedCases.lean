namespace ATPResearch.JointMixedCases

mutual
  def primary : Nat → Nat
    | 0 => 4
    | n + 1 => companion n + 5
  def companion : Nat → Nat
    | 0 => 1
    | n + 1 => growing n - n + 2
  def growing : Nat → Nat
    | 0 => 1
    | n + 1 => primary n + n
end

mutual
  def low : Nat → Nat
    | 0 => 3
    | n + 1 => high n - 1
  def high : Nat → Nat
    | 0 => 7
    | n + 1 => low n + 7
end

def pulse (n : Nat) : Nat := if n = 3 then 2 else 0

mutual
  def pulsed : Nat → Nat
    | 0 => 0
    | n + 1 => quiet n + pulse (n + 1)
  def quiet : Nat → Nat
    | 0 => 0
    | n + 1 => pulsed n - pulse n
end

mutual
  def inlinePulsed : Nat → Nat
    | 0 => 0
    | n + 1 => inlineQuiet n + (if n + 1 = 3 then 2 else 0)
  def inlineQuiet : Nat → Nat
    | 0 => 0
    | n + 1 => inlinePulsed n - (if n = 3 then 2 else 0)
end

mutual
  def scaleA : Nat → Nat
    | 0 => 3
    | n + 1 => scaleB n
  def scaleB : Nat → Nat
    | 0 => 5
    | n + 1 => scaleA n + 4
end

end ATPResearch.JointMixedCases
