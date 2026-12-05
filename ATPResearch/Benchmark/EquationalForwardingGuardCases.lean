import Init.Data.Nat.Lemmas

namespace ATPResearch.EquationalForwardingGuardCases

inductive Tape where
  | stop
  | pass (rest : Tape)
  | tick (rest : Tape)

def ticks : Tape → Nat
  | .stop => 0
  | .pass rest => ticks rest
  | .tick rest => 1 + ticks rest

def resetFlag : Tape → Bool
  | .tick (.pass (.tick _)) => true
  | _ => false

def forwardFlag (t : Tape) : Bool := resetFlag t
def twiceFlag (t : Tape) : Bool := forwardFlag t

def directAcc : Tape → Nat → Nat
  | .stop, acc => acc
  | .pass rest, acc => directAcc rest acc
  | .tick rest, acc =>
    bif resetFlag (.tick rest) then 0 else directAcc rest (acc + 1)

def forwardAcc : Tape → Nat → Nat
  | .stop, acc => acc
  | .pass rest, acc => forwardAcc rest acc
  | .tick rest, acc =>
    bif forwardFlag (.tick rest) then 0 else forwardAcc rest (acc + 1)

def twiceAcc : Tape → Nat → Nat
  | .stop, acc => acc
  | .pass rest, acc => twiceAcc rest acc
  | .tick rest, acc =>
    bif twiceFlag (.tick rest) then 0 else twiceAcc rest (acc + 1)

def normalFlag : Tape → Bool
  | .stop => false
  | .pass _ => false
  | .tick _ => false

def forwardNormal (t : Tape) : Bool := normalFlag t

def normalAcc : Tape → Nat → Nat
  | .stop, acc => acc
  | .pass rest, acc => normalAcc rest acc
  | .tick rest, acc =>
    bif forwardNormal (.tick rest) then 0 else normalAcc rest (acc + 1)

end ATPResearch.EquationalForwardingGuardCases
