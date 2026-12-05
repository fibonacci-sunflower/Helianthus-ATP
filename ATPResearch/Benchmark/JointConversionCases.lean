namespace ATPResearch.JointConversionCases

mutual
  def mixedA : Nat → Nat
    | 0 => 4
    | n + 1 => Nat.succ (Nat.add (mixedA n - n) (n + 2)) + (mixedB n - mixedB n)
  def mixedB : Nat → Nat
    | 0 => 1
    | n + 1 => if n = 4 then mixedA n + 1 else mixedA n
end

def doubleSucc (n : Nat) : Nat := Nat.succ (2 * n)

mutual
  def scaleA : Nat → Nat
    | 0 => 8
    | n + 1 => (scaleA n - 2 * n) + doubleSucc n + 4 + (scaleB n - scaleB n)
  def scaleB : Nat → Nat
    | 0 => 5
    | n + 1 => if n = 4 then scaleA n + 3 else scaleA n + 2
end

mutual
  def clipA : Nat → Nat
    | 0 => 2
    | n + 1 => (Nat.succ (clipA n) - 1) + ((n - 2) + 2 - (2 - n) - n) +
      (clipB n - clipB n) + 3
  def clipB : Nat → Nat
    | 0 => 7
    | n + 1 => clipA n + 8
end

end ATPResearch.JointConversionCases
