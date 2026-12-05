import Init.Data.List.Basic
import Init.Data.Nat.Lemmas

namespace ATPResearch.EquationalCommutativeScreenCases

def scaleAcc : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => scaleAcc xs (acc * x)

inductive Steps where
  | done
  | push (rest : Steps)
  | idle (rest : Steps)

def emit : Steps → List Nat
  | .done => []
  | .push t => emit t ++ [1]
  | .idle t => emit t

def emitAcc : Steps → List Nat → List Nat
  | .done, acc => acc
  | .push t, [] => emitAcc t [1]
  | .push t, x :: xs => emitAcc t (1 :: x :: xs)
  | .idle t, acc => emitAcc t (acc ++ [])

theorem emitAcc_push (t : Steps) (acc : List Nat) :
    emitAcc (.push t) acc = emitAcc t (1 :: acc) := by
  cases acc <;> rfl

end ATPResearch.EquationalCommutativeScreenCases
