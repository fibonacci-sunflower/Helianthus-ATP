import Init.Data.Nat.Lemmas

namespace ATPResearch.EquationalDirectedScreenCases

inductive Path where
  | stop
  | next (rest : Path)
  | carry (rest : Path)

def marker : Path → Nat
  | .next (.next _) => 1
  | _ => 0

def resetAcc : Path → Nat → Nat
  | .stop, acc => acc
  | .next .stop, acc => acc
  | .next (.next _), _ => 0
  | .next (.carry _), acc => acc
  | .carry t, acc => resetAcc t (acc + 0)

def guardedAcc : Path → Nat → Nat
  | .stop, acc => acc
  | .next .stop, acc => acc
  | .next (.next _), acc => if acc = 2 then 0 else acc
  | .next (.carry _), acc => acc
  | .carry t, acc => guardedAcc t (acc + 0)

def hiddenAcc : Path → Nat → Nat
  | .stop, acc => acc
  | .next t, acc => if marker (.next t) = 1 then 0 else acc
  | .carry t, acc => hiddenAcc t (acc + 0)

end ATPResearch.EquationalDirectedScreenCases
