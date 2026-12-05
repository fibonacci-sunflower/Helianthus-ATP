namespace ATPResearch.EquationalOptionOffsetCases

-- Each list cell occupies two slots. The predicate is supplied by the caller.
def slotAux (keep : α → Bool) (offset : Nat) : List α → Option Nat
  | [] => none
  | x :: rest => bif keep x then some offset else slotAux keep (offset + 2) rest

def slot (keep : α → Bool) (xs : List α) : Option Nat := slotAux keep 0 xs

def slotSpec (keep : α → Bool) : List α → Option Nat
  | [] => none
  | x :: rest => bif keep x then some 0 else (slotSpec keep rest).map (· + 2)

-- Return a one-based index. The helper uses a successor and stops at false.
def firstFalseAux : List Bool → Nat → Option Nat
  | [], _ => none
  | flag :: rest, offset => if flag then firstFalseAux rest offset.succ else some (offset + 1)

def firstFalse : List Bool → Option Nat
  | [] => none
  | flag :: rest => if flag then (firstFalse rest).map (1 + ·) else some 1

end ATPResearch.EquationalOptionOffsetCases
