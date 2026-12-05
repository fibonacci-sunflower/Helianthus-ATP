namespace ATPResearch.JointScheduleCases

mutual
  def cycleA : Nat → Nat
    | 0 => 3
    | n + 1 => cycleB n + 2 * n + 1
  def cycleB : Nat → Nat
    | 0 => 6
    | n + 1 => cycleC n - 3 * n + 6
  def cycleC : Nat → Nat
    | 0 => 2
    | n + 1 => cycleA n + n + 4
end

mutual
  def cancelledA : Nat → Nat
    | 0 => 2
    | n + 1 => (cancelledA n - cancelledA n) + (cancelledB n - cancelledB n) + (n + n + 4)
  def cancelledB : Nat → Nat
    | 0 => 1
    | n + 1 => cancelledA n + 1
end

mutual
  def maskedA : Nat → Nat
    | 0 => 1
    | n + 1 => (maskedA n - maskedA n) + (maskedB n - maskedB n) + (n + 2)
  def maskedB : Nat → Nat
    | 0 => 2
    | n + 1 => if n = 3 then maskedA n + 4 else maskedA n + 2
end

def walk : Nat → Nat
  | 0 => 0
  | n + 1 => walk n + 3

def oneWay : Nat → Nat
  | 0 => 0
  | n + 1 => oneWay n - oneWay n + (walk n + 3)

def forwarding (n : Nat) : Nat := walk n

end ATPResearch.JointScheduleCases
