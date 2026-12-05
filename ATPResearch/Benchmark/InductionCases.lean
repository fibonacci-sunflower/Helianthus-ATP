namespace ATPResearch.InductionCases

def countFrom : List Nat → Nat → Nat
  | [], acc => acc
  | _ :: xs, acc => countFrom xs (acc + 1)

def wrappedCount (xs : List Nat) (acc : Nat) : Nat :=
  countFrom xs acc

def countTagged : List Nat → Nat → Nat → Nat
  | [], acc, tag => acc + tag
  | _ :: xs, acc, tag => countTagged xs (acc + 1) tag

def reverseOnto : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => reverseOnto xs (x :: acc)

def copyTagged : List Nat → Nat → List Nat
  | [], tag => [tag]
  | x :: xs, tag => x :: copyTagged xs tag

def bumpBoth : Nat → Nat → Nat → Nat
  | 0, a, b => a + b
  | n + 1, a, b => bumpBoth n (a + 1) (b + 1)

def capWalk : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => capWalk n (min acc 1)

end ATPResearch.InductionCases
