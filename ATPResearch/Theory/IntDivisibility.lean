import Lean

namespace ATPResearch.Theory.IntDivisibility

structure Monomial where
  factors : List Nat
  coefficient : Int

abbrev Polynomial := List Monomial

def Monomial.eval (valuation : Nat → Int) (term : Monomial) : Int :=
  term.coefficient * (term.factors.map valuation).prod

def eval (valuation : Nat → Int) : Polynomial → Int
  | [] => 0
  | term :: rest => term.eval valuation + eval valuation rest

def scale (d : Int) (p : Polynomial) : Polynomial :=
  p.map fun term => { term with coefficient := d * term.coefficient }

theorem eval_scale (valuation : Nat → Int) (d : Int) (p : Polynomial) :
    eval valuation (scale d p) = d * eval valuation p := by
  induction p with
  | nil => simp [eval, scale]
  | cons term rest ih =>
    change d * term.coefficient * (term.factors.map valuation).prod + eval valuation (scale d rest) =
      d * (term.eval valuation + eval valuation rest)
    rw [ih, Monomial.eval, Int.mul_add, Int.mul_assoc]

private def insert (term : Monomial) : Polynomial → Polynomial
  | [] => [term]
  | head :: tail =>
    if term.factors == head.factors then { head with coefficient := term.coefficient + head.coefficient } :: tail
    else head :: insert term tail

private theorem eval_insert (valuation : Nat → Int) (term : Monomial) (p : Polynomial) :
    eval valuation (insert term p) = term.eval valuation + eval valuation p := by
  induction p with
  | nil => simp [insert, eval]
  | cons head tail ih =>
    by_cases same : term.factors = head.factors
    · simp [insert, eval, Monomial.eval, same, Int.add_mul, Int.add_assoc]
    · simp [insert, eval, same, ih, Int.add_left_comm]

theorem eval_drop_zero (valuation : Nat → Int) (p : Polynomial) :
    eval valuation (p.filter (fun term => term.coefficient != 0)) = eval valuation p := by
  induction p with
  | nil => rfl
  | cons term rest ih =>
    by_cases zero : term.coefficient = 0 <;> simp [eval, Monomial.eval, zero, ih]

def collect (p : Polynomial) : Polynomial :=
  (p.foldr insert []).filter (fun term => term.coefficient != 0)

theorem eval_collect (valuation : Nat → Int) (p : Polynomial) :
    eval valuation (collect p) = eval valuation p := by
  rw [collect, eval_drop_zero]
  induction p with
  | nil => rfl
  | cons term tail ih => rw [List.foldr_cons, eval_insert, ih, eval]

private theorem eval_append (valuation : Nat → Int) (p q : Polynomial) :
    eval valuation (p ++ q) = eval valuation p + eval valuation q := by
  induction p with
  | nil => simp [eval]
  | cons term rest ih => simp [eval, ih, Int.add_assoc]

private def insertFactor (n : Nat) : List Nat → List Nat
  | [] => [n]
  | x :: xs => if n ≤ x then n :: x :: xs else x :: insertFactor n xs

private def sortFactors : List Nat → List Nat
  | [] => []
  | x :: xs => insertFactor x (sortFactors xs)

private theorem insertFactor_perm (n : Nat) (xs : List Nat) :
    (insertFactor n xs).Perm (n :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    unfold insertFactor
    split
    · exact .refl _
    · exact (ih.cons x).trans (.swap n x xs)

private theorem sortFactors_perm (xs : List Nat) : (sortFactors xs).Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact (insertFactor_perm x (sortFactors xs)).trans (ih.cons x)

private def pairProduct (a b : Monomial) : Monomial :=
  ⟨sortFactors (a.factors ++ b.factors), a.coefficient * b.coefficient⟩

private theorem prod_perm {a b : List Int} (p : a.Perm b) : a.prod = b.prod := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y rest => simp [Int.mul_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem eval_pairProduct (valuation : Nat → Int) (a b : Monomial) :
    (pairProduct a b).eval valuation = a.eval valuation * b.eval valuation := by
  have permutation := (sortFactors_perm (a.factors ++ b.factors)).map valuation
  simp only [pairProduct, Monomial.eval, prod_perm permutation, List.map_append, List.prod_append]
  ac_rfl

private theorem eval_row (valuation : Nat → Int) (a : Monomial) (p : Polynomial) :
    eval valuation (p.map (pairProduct a)) = a.eval valuation * eval valuation p := by
  induction p with
  | nil => simp [eval]
  | cons term tail ih => simp [eval, eval_pairProduct, ih, Int.mul_add]

def product (p q : Polynomial) : Polynomial :=
  collect (p.flatMap fun a => q.map (pairProduct a))

theorem eval_product (valuation : Nat → Int) (p q : Polynomial) :
    eval valuation (product p q) = eval valuation p * eval valuation q := by
  rw [product, eval_collect]
  induction p with
  | nil => simp [eval]
  | cons term tail ih => simp [eval, eval_append, eval_row, ih, Int.add_mul]

def constant (c : Int) : Polynomial := [⟨[], c⟩]

private def power (p : Polynomial) : Nat → Polynomial
  | 0 => constant 1
  | n + 1 => product (power p n) p

private theorem eval_power (valuation : Nat → Int) (p : Polynomial) (n : Nat) :
    eval valuation (power p n) = eval valuation p ^ n := by
  induction n with
  | zero => simp [power, constant, eval, Monomial.eval]
  | succ n ih => rw [power, eval_product, ih, Int.pow_succ]

/-- Expressions whose recognized operations have their ordinary integer meanings. -/
inductive Expr where
  | atom (index : Nat)
  | literal (value : Int)
  | add (left right : Expr)
  | neg (body : Expr)
  | sub (left right : Expr)
  | mul (left right : Expr)
  | pow (base : Expr) (exponent : Nat)

def Expr.eval (valuation : Nat → Int) : Expr → Int
  | .atom i => valuation i
  | .literal n => n
  | .add a b => a.eval valuation + b.eval valuation
  | .neg a => -a.eval valuation
  | .sub a b => a.eval valuation - b.eval valuation
  | .mul a b => a.eval valuation * b.eval valuation
  | .pow a n => a.eval valuation ^ n

def normalize : Expr → Polynomial
  | .atom i => [⟨[i], 1⟩]
  | .literal n => constant n
  | .add a b => collect (normalize a ++ normalize b)
  | .neg a => scale (-1) (normalize a)
  | .sub a b => collect (normalize a ++ scale (-1) (normalize b))
  | .mul a b => product (normalize a) (normalize b)
  | .pow a n => power (normalize a) n

/-- The normalization operations preserve evaluation independently of witness search. -/
theorem eval_normalize (valuation : Nat → Int) (expression : Expr) :
    eval valuation (normalize expression) = expression.eval valuation := by
  induction expression <;>
    simp [normalize, Expr.eval, constant, eval, Monomial.eval, eval_collect, eval_append,
      eval_scale, eval_product, eval_power, *, Int.sub_eq_add_neg]

def quotient (d : Int) (p : Polynomial) : Polynomial :=
  p.map fun term => { term with coefficient := term.coefficient / d }

theorem scale_quotient (d : Int) (p : Polynomial) (exactDiv : ∀ term ∈ p, d ∣ term.coefficient) :
    scale d (quotient d p) = p := by
  unfold scale quotient
  rw [List.map_map]
  calc
    _ = p.map id := by
      apply List.map_congr_left
      intro term mem
      cases term with
      | mk factors coeff => simp only [Function.comp_apply, id_eq, Int.mul_ediv_cancel' (exactDiv _ mem)]
    _ = p := List.map_id p

/-- A checker can certify the witness by exact division of the collected coefficients. -/
theorem eval_quotient (valuation : Nat → Int) (d : Int) (expression : Expr)
    (exactDiv : ∀ term ∈ normalize expression, d ∣ term.coefficient) :
    expression.eval valuation = d * eval valuation (quotient d (normalize expression)) := by
  rw [← eval_scale, scale_quotient d _ exactDiv, eval_normalize]

def coefficientsExact (d : Int) (p : Polynomial) : Bool :=
  p.all fun term => term.coefficient % d == 0

/-- A closed Boolean coefficient check certifies an explicit quotient for every valuation. -/
theorem dvd_of_exact_check (valuation : Nat → Int) (d : Int) (expression : Expr)
    (checked : coefficientsExact d (normalize expression) = true) : d ∣ expression.eval valuation := by
  refine ⟨eval valuation (quotient d (normalize expression)), eval_quotient valuation d expression ?_⟩
  intro term mem
  have remainder := List.all_eq_true.mp checked term mem
  simpa only [beq_iff_eq, Int.dvd_iff_emod_eq_zero] using remainder

def coefficient (key : List Nat) : Polynomial → Int
  | [] => 0
  | t :: ts => (if t.factors = key then t.coefficient else 0) + coefficient key ts

theorem coefficient_scale (key : List Nat) (d : Int) (p : Polynomial) :
    coefficient key (scale d p) = d * coefficient key p := by
  induction p with
  | nil => simp [scale, coefficient]
  | cons term tail ih =>
    change (if term.factors = key then d * term.coefficient else 0) + coefficient key (scale d tail) =
      d * ((if term.factors = key then term.coefficient else 0) + coefficient key tail)
    by_cases same : term.factors = key <;> simp [same, ih, Int.mul_add]

private theorem coefficient_zero (key : List Nat) (p : Polynomial)
    (absent : key ∉ p.map Monomial.factors) : coefficient key p = 0 := by
  induction p with
  | nil => rfl
  | cons term tail ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    simp [coefficient, Ne.symm absent.1, ih absent.2]

private theorem coefficient_of_mem (p : Polynomial) (unique : (p.map Monomial.factors).Nodup)
    (term : Monomial) (mem : term ∈ p) : coefficient term.factors p = term.coefficient := by
  induction p with
  | nil => simp at mem
  | cons head tail ih =>
    simp only [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp mem with eq | inTail
    · subst head
      simp [coefficient, coefficient_zero _ _ unique.1]
    · have different : head.factors ≠ term.factors := fun eq =>
        unique.1 (eq ▸ List.mem_map_of_mem inTail)
      simp [coefficient, different, ih unique.2 inTail]

/-- With unique factor keys, exact division of the stored coefficients is equivalent
    to a formal integer-polynomial quotient in the same monomial basis. -/
theorem formal_quotient_iff (d : Int) (p : Polynomial) (unique : (p.map Monomial.factors).Nodup) :
    (∃ q, ∀ key, coefficient key p = d * coefficient key q) ↔
      ∀ term ∈ p, d ∣ term.coefficient := by
  constructor
  · intro ⟨q, scaled⟩ term mem
    exact ⟨coefficient term.factors q, (coefficient_of_mem p unique term mem).symm.trans (scaled _)⟩
  · intro exactDiv
    refine ⟨quotient d p, fun key => ?_⟩
    rw [← coefficient_scale, scale_quotient d p exactDiv]

private def consecutive : Polynomial := [⟨[0, 0], 1⟩, ⟨[0], -1⟩]

/-- Every integer evaluation is even, while the quadratic coefficient precludes
    division by two in the formal integer-polynomial basis. -/
theorem pointwise_divisibility_can_exceed_formal :
    ∃ p : Polynomial, (p.map Monomial.factors).Nodup ∧
      (∀ valuation, (2 : Int) ∣ eval valuation p) ∧
      ¬ (∃ q, ∀ key, coefficient key p = 2 * coefficient key q) := by
  have unique : (consecutive.map Monomial.factors).Nodup := by decide
  refine ⟨consecutive, unique, ?_, ?_⟩
  · intro valuation
    have eval_eq : eval valuation consecutive = valuation 0 * (valuation 0 - 1) := by
      simp [consecutive, eval, Monomial.eval, Int.mul_add, Int.sub_eq_add_neg]
    rw [eval_eq]
    have parity : (2 : Int) ∣ valuation 0 ∨ (2 : Int) ∣ valuation 0 - 1 := by omega
    exact parity.elim Int.dvd_mul_of_dvd_left Int.dvd_mul_of_dvd_right
  · intro formal
    have exactDiv := (formal_quotient_iff 2 consecutive unique).mp formal
    exact (by decide : ¬ (2 : Int) ∣ 1) (exactDiv ⟨[0, 0], 1⟩ (by simp [consecutive]))

end ATPResearch.Theory.IntDivisibility
