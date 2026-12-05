import Lean

namespace AlgebraCountermodelTransferOracle

theorem idempotence : ¬ (∀ (A : Type) (op : A → A → A) (x : A), x = op x x) := by
  intro claim
  exact Bool.noConfusion (claim Bool (fun _ _ => false) true)

theorem involution : ¬ (∀ (A : Type) (op : A → A → A) (x y : A), x = op y (op x y)) := by
  intro claim
  exact Bool.noConfusion (claim Bool (fun _ _ => false) true false)

theorem bypass : ¬ (∀ (A : Type) (op : A → A → A) (x y z w : A),
    op x y = op (op x z) (op w y)) := by
  intro claim
  exact Bool.noConfusion (claim Bool (fun a b => !(a && b)) false false false false)

theorem sheffer : ¬ (∀ (A : Type) (op : A → A → A) (x y z : A),
    x = op (op (op y z) x) (op (op y (op y x)) y)) := by
  intro claim
  exact Bool.noConfusion (claim Bool (fun _ _ => false) true false false)

theorem interchange : ¬ (∀ (A : Type) (op : A → A → A) (x y : A),
    op x (op (op x y) x) = op x (op (op y x) x)) := by
  intro claim
  let operation (a b : Fin 3) : Fin 3 :=
    if a = 2 then (if b = 1 then 2 else if b = 2 then 1 else 0) else 0
  have evaluated := claim (Fin 3) operation 2 1
  revert evaluated
  decide

end AlgebraCountermodelTransferOracle
