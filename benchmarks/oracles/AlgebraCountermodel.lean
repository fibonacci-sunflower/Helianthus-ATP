import Lean

namespace AlgebraCountermodelOracle

private def nand (x y : Bool) : Bool := !(x && y)

theorem commutative : ¬ (∀ (A : Type) (op : A → A → A) (x y : A), op x y = op y x) := by
  intro claim
  exact Bool.noConfusion (claim Bool (fun x _ => x) true false)

theorem associative : ¬ (∀ (A : Type) (op : A → A → A) (x y z : A),
    op (op x y) z = op x (op y z)) := by
  intro claim
  exact Bool.noConfusion (claim Bool nand true true false)

theorem left_distributive : ¬ (∀ (A : Type) (op : A → A → A) (x y z : A),
    op x (op y z) = op (op x y) (op x z)) := by
  intro claim
  exact Bool.noConfusion (claim Bool nand false true true)

theorem medial : ¬ (∀ (A : Type) (op : A → A → A) (a b c d : A),
    op (op a b) (op c d) = op (op a c) (op b d)) := by
  intro claim
  exact Bool.noConfusion (claim Bool nand true true false false)

theorem right_iterate_three : ¬ (∀ (A : Type) (op : A → A → A) (x y : A),
    op (op (op y x) x) x = op y x) := by
  intro claim
  have evaluated := claim (Fin 3) (fun a _ => a + 1) 0 0
  revert evaluated
  decide

theorem right_iterate_eight : ¬ (∀ (A : Type) (op : A → A → A) (x y : A),
    op (op (op (op (op (op (op (op y x) x) x) x) x) x) x) x = op (op y x) x) := by
  intro claim
  have evaluated := claim (Fin 4) (fun a _ => a + 1) 0 0
  revert evaluated
  decide

theorem reflexive : ∀ (A : Type) (op : A → A → A) (x y : A), op x y = op x y := by
  intros
  rfl

end AlgebraCountermodelOracle
