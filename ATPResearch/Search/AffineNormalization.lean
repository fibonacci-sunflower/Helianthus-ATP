import Lean

open Lean Meta

namespace ATPResearch.AffineNormalization

private structure Form where
  slope : Nat
  base : Nat
  deriving DecidableEq, ToExpr

private def Form.eval (form : Form) (n : Nat) : Nat :=
  form.slope * n + form.base

private def Form.add (a b : Form) : Form :=
  ⟨a.slope + b.slope, a.base + b.base⟩

private def Form.scale (k : Nat) (a : Form) : Form :=
  ⟨k * a.slope, k * a.base⟩

private def Form.sub (a b : Form) : Form :=
  ⟨a.slope - b.slope, a.base - b.base⟩

private theorem Form.eval_add (a b : Form) (n : Nat) :
    (a.add b).eval n = a.eval n + b.eval n := by
  simp [Form.add, Form.eval, Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem Form.eval_scale (k : Nat) (a : Form) (n : Nat) :
    (scale k a).eval n = k * a.eval n := by
  simp [scale, Form.eval, Nat.mul_add, Nat.mul_assoc]

private theorem Form.eval_sub (a b : Form) (n : Nat)
    (hs : b.slope ≤ a.slope) (hb : b.base ≤ a.base) :
    (a.sub b).eval n = a.eval n - b.eval n := by
  have sum : (a.sub b).add b = a := by
    cases a
    cases b
    simp_all [Form.add, Form.sub, Nat.sub_add_cancel]
  rw [← Nat.add_sub_cancel ((a.sub b).eval n) (b.eval n), ← eval_add, sum]

private inductive Term where
  | var
  | lit (value : Nat)
  | succ (arg : Term)
  | add (lhs rhs : Term)
  | mul (lhs rhs : Term)
  | sub (lhs rhs : Term)
  deriving ToExpr

private def Term.eval (n : Nat) : Term → Nat
  | .var => n
  | .lit value => value
  | .succ arg => arg.eval n + 1
  | .add lhs rhs => lhs.eval n + rhs.eval n
  | .mul lhs rhs => lhs.eval n * rhs.eval n
  | .sub lhs rhs => lhs.eval n - rhs.eval n

private def Term.normalize : Term → Option Form
  | .var => some ⟨1, 0⟩
  | .lit value => some ⟨0, value⟩
  | .succ arg => do return (← arg.normalize).add ⟨0, 1⟩
  | .add lhs rhs => do return (← lhs.normalize).add (← rhs.normalize)
  | .mul lhs rhs => do
    let a ← lhs.normalize
    let b ← rhs.normalize
    if a.slope = 0 then some (Form.scale a.base b)
    else if b.slope = 0 then some (Form.scale b.base a)
    else none
  | .sub lhs rhs => do
    let a ← lhs.normalize
    let b ← rhs.normalize
    if b.slope ≤ a.slope ∧ b.base ≤ a.base then some (a.sub b)
    else none

private theorem Term.normalize_sound (term : Term) (n : Nat) {form : Form}
    (h : term.normalize = some form) : term.eval n = form.eval n := by
  induction term generalizing form with
  | var => cases h; simp [eval, Form.eval]
  | lit => cases h; simp [eval, Form.eval]
  | succ arg ih =>
    cases ha : arg.normalize with
    | none => simp [normalize, ha] at h
    | some a =>
      simp [normalize, ha] at h
      subst form
      rw [eval, ih ha, Form.eval_add]
      simp [Form.eval]
  | add lhs rhs ihl ihr =>
    cases ha : lhs.normalize <;> cases hb : rhs.normalize <;> simp [normalize, ha, hb] at h
    subst form
    simp [eval, ihl ha, ihr hb, Form.eval_add]
  | mul lhs rhs ihl ihr =>
    cases ha : lhs.normalize <;> cases hb : rhs.normalize <;> simp [normalize, ha, hb] at h
    split at h
    · rename_i hs
      simp at h
      subst form
      rw [eval, ihl ha, ihr hb, Form.eval_scale]
      simp [Form.eval, hs]
    · split at h
      · rename_i hs
        simp at h
        subst form
        rw [eval, ihl ha, ihr hb, Form.eval_scale]
        simp [Form.eval, hs, Nat.mul_comm]
      · contradiction
  | sub lhs rhs ihl ihr =>
    cases ha : lhs.normalize <;> cases hb : rhs.normalize <;> simp [normalize, ha, hb] at h
    obtain ⟨dominates, rfl⟩ := h
    rw [eval, ihl ha, ihr hb, Form.eval_sub _ _ _ dominates.1 dominates.2]

private theorem equalOfNormalForms (n : Nat) (lhs rhs : Term) (form : Form)
    (hl : lhs.normalize = some form) (hr : rhs.normalize = some form) :
    lhs.eval n = rhs.eval n :=
  (lhs.normalize_sound n hl).trans (rhs.normalize_sound n hr).symm

private theorem evalVar (n : Nat) : n = Term.eval n .var := rfl

private theorem evalLit (n a : Nat) : a = Term.eval n (.lit a) := rfl

private theorem evalSucc (n a : Nat) (arg : Term) (ha : a = arg.eval n) :
    a.succ = Term.eval n (.succ arg) := by cases ha; rfl

private theorem evalAdd (n a b : Nat) (lhs rhs : Term) (ha : a = lhs.eval n) (hb : b = rhs.eval n) :
    a + b = Term.eval n (.add lhs rhs) := by cases ha; cases hb; rfl

private theorem evalMul (n a b : Nat) (lhs rhs : Term) (ha : a = lhs.eval n) (hb : b = rhs.eval n) :
    a * b = Term.eval n (.mul lhs rhs) := by cases ha; cases hb; rfl

private theorem evalSub (n a b : Nat) (lhs rhs : Term) (ha : a = lhs.eval n) (hb : b = rhs.eval n) :
    a - b = Term.eval n (.sub lhs rhs) := by cases ha; cases hb; rfl

private theorem equalOfConversions (n a b : Nat) (lhs rhs : Term) (form : Form)
    (ha : a = lhs.eval n) (hb : b = rhs.eval n)
    (hl : lhs.normalize = some form) (hr : rhs.normalize = some form) : a = b :=
  ha.trans ((equalOfNormalForms n lhs rhs form hl hr).trans hb.symm)

/-- Follow the accepted parse tree, returning its quoted syntax and a local conversion proof. -/
private partial def conversion (n source : Expr) (term : Term)
    (helper : Option (Expr × Expr)) : Expr × Expr :=
  let source := source.consumeMData
  if let some (application, expanded) := helper then
    if source == application then
      let (quoted, proof) := conversion n expanded term none
      let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) expanded
      let unfolded := mkExpectedPropHint refl (mkNatEq source expanded)
      let evaluated := mkApp2 (mkConst ``Term.eval) n quoted
      (quoted, mkEqTransCore 1 (mkConst ``Nat) source expanded evaluated unfolded proof)
    else fromConstructor n source term helper
  else fromConstructor n source term none
where
  fromConstructor n source term helper :=
    match term with
    | .var => (mkConst ``Term.var, mkApp (mkConst ``evalVar) n)
    | .lit value =>
      let literal := mkNatLit value
      (mkApp (mkConst ``Term.lit) literal, mkApp2 (mkConst ``evalLit) n literal)
    | .succ arg =>
      let input := source.appArg!
      let (quoted, proof) := conversion n input arg helper
      (mkApp (mkConst ``Term.succ) quoted, mkApp4 (mkConst ``evalSucc) n input quoted proof)
    | .add lhs rhs => binary n source helper ``Term.add ``evalAdd lhs rhs
    | .mul lhs rhs => binary n source helper ``Term.mul ``evalMul lhs rhs
    | .sub lhs rhs => binary n source helper ``Term.sub ``evalSub lhs rhs
  binary n source helper constructor theoremName lhs rhs :=
    let a := source.appFn!.appArg!
    let b := source.appArg!
    let (left, ha) := conversion n a lhs helper
    let (right, hb) := conversion n b rhs helper
    (mkApp2 (mkConst constructor) left right, mkAppN (mkConst theoremName) #[n, a, b, left, right, ha, hb])

private partial def reify (focus : FVarId) (expr : Expr)
    (fallback : Expr → OptionT MetaM Term := fun _ => failure) :
    OptionT MetaM Term := do
  let expr := expr.consumeMData
  if expr == mkFVar focus then return .var
  if let some value := getRawNatValue? expr then return .lit value
  match_expr expr with
  | OfNat.ofNat _ value inst =>
    guard (← Structural.isInstOfNatNat inst)
    let some n := getRawNatValue? value | failure
    return .lit n
  | Nat.succ arg => return .succ (← reify focus arg fallback)
  | Nat.add a b => return .add (← reify focus a fallback) (← reify focus b fallback)
  | Nat.mul a b => return .mul (← reify focus a fallback) (← reify focus b fallback)
  | Nat.sub a b => return .sub (← reify focus a fallback) (← reify focus b fallback)
  | HAdd.hAdd _ _ _ inst a b =>
    guard (← Structural.isInstHAddNat inst)
    return .add (← reify focus a fallback) (← reify focus b fallback)
  | HMul.hMul _ _ _ inst a b =>
    guard (← Structural.isInstHMulNat inst)
    return .mul (← reify focus a fallback) (← reify focus b fallback)
  | HSub.hSub _ _ _ inst a b =>
    guard (← Structural.isInstHSubNat inst)
    return .sub (← reify focus a fallback) (← reify focus b fallback)
  | _ => fallback expr

/-- Expand a unary Nat application whose definition is already affine in its own parameter. -/
def expandHelper? (expr : Expr) : MetaM (Option Expr) := OptionT.run do
  let .app (.const name levels) arg := expr | failure
  let .defnInfo definition ← getConstInfo name | failure
  let .forallE _ domain range _ := definition.type | failure
  guard (domain.isConstOf `Nat && range.isConstOf `Nat)
  guard (!(← isIrreducible name) && !(← isRecursiveDefinition name))
  let value := definition.value.instantiateLevelParams definition.levelParams levels
  OptionT.mk <| lambdaTelescope value fun parameters body => do
    let #[param] := parameters | return none
    let some form ← (reify param.fvarId! body).run | return none
    unless form.normalize.isSome do return none
    return some (body.replaceFVar param arg)

private def reifyWithHelper (focus : FVarId) (expr : Expr) (unfolded : Option (IO.Ref Bool))
    (expansion : Option (IO.Ref (Option (Expr × Expr)))) :
    OptionT MetaM Term :=
  reify focus expr fun expr => do
    let some used := unfolded | failure
    guard (!(← used.get))
    let expanded ← OptionT.mk (expandHelper? expr)
    used.set true
    if let some record := expansion then record.set (some (expr, expanded))
    reify focus expanded

private partial def reflect (focus : FVarId) (target : Expr) (unfolded : Option (IO.Ref Bool))
    (composed : Bool) : OptionT MetaM Expr := do
  if target.isAppOfArity ``And 2 then
    let lhs := target.appFn!.appArg!
    let rhs := target.appArg!
    return mkApp4 (mkConst ``And.intro) lhs rhs
      (← reflect focus lhs unfolded composed) (← reflect focus rhs unfolded composed)
  let some (type, lhs, rhs) := target.eq? | failure
  guard (type.isConstOf `Nat)
  let expansion ← if composed && unfolded.isSome then
    some <$> IO.mkRef (none : Option (Expr × Expr))
  else pure none
  let left ← reifyWithHelper focus lhs unfolded expansion
  let right ← reifyWithHelper focus rhs unfolded expansion
  let some form := left.normalize | failure
  guard (right.normalize = some form)
  let formExpr := toExpr form
  let someForm := mkApp2 (mkConst ``Option.some [0]) (toTypeExpr (α := Form)) formExpr
  let same ← mkEqRefl someForm
  if composed then
    let helper ← match expansion with
      | some record => record.get
      | none => pure none
    let n := mkFVar focus
    let (left, ha) := conversion n lhs left helper
    let (right, hb) := conversion n rhs right helper
    return mkAppN (mkConst ``equalOfConversions) #[n, lhs, rhs, left, right, formExpr, ha, hb, same, same]
  let proof := mkAppN (mkConst ``equalOfNormalForms)
    #[mkFVar focus, toExpr left, toExpr right, formExpr, same, same]
  guard (← withNewMCtxDepth (isDefEq (← inferType proof) target))
  return proof

/-- Close a single-variable Nat equality, optionally consuming one helper unfolding. -/
def prove (goal : MVarId) (focus : FVarId) (unfolded : Option (IO.Ref Bool) := none)
    (composed : Bool := false) :
    MetaM Bool := goal.withContext do
  unless (← getLCtx).contains focus do return false
  let target ← instantiateMVars (← goal.getType)
  let some proof ← (reflect focus target unfolded composed).run | return false
  goal.assign proof
  return true

end ATPResearch.AffineNormalization
