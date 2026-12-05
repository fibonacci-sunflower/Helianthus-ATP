namespace ATPResearch.JointOffsetCases

mutual
  def raiseLevel : Nat → Nat
    | 0 => 2 + 2
    | n + 1 => lowLevel n + 5
  def lowLevel : Nat → Nat
    | 0 => 1
    | n + 1 => raiseLevel n - 1
end

mutual
  def small : Nat → Nat
    | 0 => 2
    | n + 1 => large n - 1
  def large : Nat → Nat
    | 0 => 4
    | n + 1 => small n + 3
end

mutual
  def middle : Nat → Nat
    | 0 => 4
    | n + 1 => bottom n + 5
  def bottom : Nat → Nat
    | 0 => 1
    | n + 1 => top n - 2
  def top : Nat → Nat
    | 0 => 5
    | n + 1 => middle n + 3
end

mutual
  def constantLane : Nat → Nat
    | 0 => 0
    | n + 1 => growingLane n - (n + n)
  def growingLane : Nat → Nat
    | 0 => 0
    | n + 1 => constantLane n + ((n + 1) + (n + 1))
end

end ATPResearch.JointOffsetCases
