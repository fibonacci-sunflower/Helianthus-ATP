import Lean

open Lean Meta

namespace ATPResearch.ResidueObligation

theorem addMod {a b x y m : Nat} (left : a % m = x % m) (right : b % m = y % m) :
    (a + b) % m = (x + y) % m := by
  rw [Nat.add_mod a b, Nat.add_mod x y, left, right]

theorem mulMod {a b x y m : Nat} (left : a % m = x % m) (right : b % m = y % m) :
    (a * b) % m = (x * y) % m := by
  rw [Nat.mul_mod a b, Nat.mul_mod x y, left, right]

theorem powMod {a x m : Nat} (exponent : Nat) (base : a % m = x % m) :
    (a ^ exponent) % m = (x ^ exponent) % m := by
  rw [Nat.pow_mod a, Nat.pow_mod x, base]

private def modulo (term modulus : Expr) : Expr := mkApp2 (mkConst ``Nat.mod) term modulus

private def congruence (input modulus term : Expr) : Nat → MetaM Expr
  | 0 => throwError "polynomial depth limit"
  | fuel + 1 => do
    let term := term.consumeMData
    if term == input then
      return ← mkAppM ``Eq.symm #[(← mkAppM ``Nat.mod_mod #[input, modulus])]
    if (← getNatValue? term).isSome then
      return ← mkEqRefl (modulo term modulus)
    if term.isAppOfArity ``HAdd.hAdd 6 || term.isAppOfArity ``HMul.hMul 6 then
      let lemma := if term.isAppOfArity ``HAdd.hAdd 6 then ``addMod else ``mulMod
      return ← mkAppM lemma #[
        (← congruence input modulus term.appFn!.appArg! fuel),
        (← congruence input modulus term.appArg! fuel)]
    if term.isAppOfArity ``HPow.hPow 6 then
      let exponent := term.appArg!
      let some value ← getNatValue? exponent | throwError "expected a literal exponent"
      unless value ≤ 8 do throwError "exponent exceeds the residue bound"
      return ← mkAppM ``powMod #[exponent, (← congruence input modulus term.appFn!.appArg! fuel)]
    throwError "expected a polynomial in the quantified input"

private structure Comparison where
  polynomial : Expr
  modulus : Expr
  classes : Nat
  predicate : Expr

private def parseComparison (target : Expr) : MetaM Comparison := do
  let target := target.consumeMData
  let comparison := if target.isAppOfArity ``Not 1 then target.appArg! else target
  unless comparison.isAppOfArity ``Eq 3 || comparison.isAppOfArity ``Ne 3 do
    throwError "expected a residue comparison"
  let remainder := comparison.appFn!.appArg!
  unless remainder.isAppOfArity ``HMod.hMod 6 || remainder.isAppOfArity ``Nat.mod 2 do
    throwError "expected a remainder on the left"
  let modulus := remainder.appArg!
  let some classes ← getNatValue? modulus | throwError "expected a literal modulus"
  unless 0 < classes && classes ≤ 16 do throwError "modulus outside the residue bound"
  let literal := comparison.appArg!
  unless (← getNatValue? literal).isSome do throwError "expected a literal residue"
  let predicate ← withLocalDeclD `value (mkConst ``Nat) fun value => do
    let eq ← mkEq value literal
    mkLambdaFVars #[value] (if target.isAppOfArity ``Eq 3 then eq else mkApp (mkConst ``Not) eq)
  return ⟨remainder.appFn!.appArg!, modulus, classes, predicate⟩

private def dischargeUniversal (goal : MVarId) : MetaM Unit := do
  let .forallE _ domain _ _ := (← instantiateMVars (← goal.getType)).consumeMData
    | throwError "expected a universal residue obligation"
  unless domain.isConstOf ``Nat do throwError "expected a Nat input"
  let (inputId, bodyGoal) ← goal.intro1P
  bodyGoal.withContext do
    let input := mkFVar inputId
    let ⟨polynomial, modulus, _, predicate⟩ ← parseComparison (← bodyGoal.getType)
    let normalized ← congruence input modulus polynomial 12
    let tableType ← withLocalDeclD `r (mkApp (mkConst ``Fin) modulus) fun residue => do
      let value ← mkAppM ``Fin.val #[residue]
      mkForallFVars #[residue] (mkApp predicate (modulo (polynomial.replaceFVar input value) modulus))
    let table ← mkDecideProof tableType
    let positive ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, modulus])
    let bounded ← mkAppOptM ``Nat.mod_lt #[some input, some modulus, some positive]
    let index ← mkAppM ``Fin.mk #[modulo input modulus, bounded]
    let eq ← mkAppM ``congrArg #[predicate, normalized]
    let proof ← mkAppM ``Eq.mpr #[eq, mkApp table index]
    check proof
    bodyGoal.assign proof

private def dischargeExistential (goal : MVarId) (target : Expr) : MetaM Unit :=
  goal.withContext do
    unless target.appFn!.appArg!.isConstOf ``Nat do throwError "expected a Nat input"
    let body := target.appArg!
    let classes ← withLocalDeclD `input (mkConst ``Nat) fun input => do
      let comparison ← parseComparison ((mkApp body input).headBeta)
      discard <| congruence input comparison.modulus comparison.polynomial 12
      pure comparison.classes
    for residue in [:classes] do
      let witness := mkNatLit residue
      let proposition := (mkApp body witness).headBeta
      let decision ← mkDecide proposition
      unless ← isDefEq decision (mkConst ``Bool.true) do continue
      let proof ← mkAppOptM ``Exists.intro #[some (mkConst ``Nat), some body, some witness,
        some (← mkDecideProof proposition)]
      check proof
      goal.assign proof
      return
    throwError "no satisfying residue"

/-- A bounded conjunction of supported residue obligations can be discharged together. -/
def discharge (goal : MVarId) (fuel : Nat := 8) : MetaM Unit := do
  let fuel + 1 := fuel | throwError "residue conjunction depth limit"
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  if target.isAppOfArity ``And 2 then
    for subgoal in ← goal.apply (mkConst ``And.intro) do
      discharge subgoal fuel
  else if target.isAppOfArity ``Exists 2 then
    dischargeExistential goal target
  else
    dischargeUniversal goal

inductive Feasibility where
  | feasible | impossible | unknown
  deriving BEq

def Feasibility.label : Feasibility → String
  | .feasible => "feasible"
  | .impossible => "impossible"
  | .unknown => "unknown"

private def classifyQuantified (domain body : Expr) (universal : Bool) : MetaM Feasibility := do
  unless domain.isConstOf ``Nat do return .unknown
  let classes ← withLocalDeclD `input domain fun input => do
    let target := (mkApp body input).headBeta
    let comparison ← parseComparison target
    let equation := if target.isAppOfArity ``Not 1 then target.appArg! else target
    let remainder := equation.appFn!.appArg!
    let proof ← congruence input comparison.modulus comparison.polynomial 12
    let expected ← mkEq remainder (remainder.replaceFVar input (modulo input comparison.modulus))
    unless ← isDefEq (← inferType proof) expected do
      throwError "residue transport does not match the comparison"
    pure comparison.classes
  for residue in [:classes] do
    let decision ← mkDecide ((mkApp body (mkNatLit residue)).headBeta)
    let decisive := mkConst (if universal then ``Bool.false else ``Bool.true)
    if ← isDefEq decision decisive then
      return if universal then .impossible else .feasible
    unless ← isDefEq decision (mkConst (if universal then ``Bool.true else ``Bool.false)) do
      return .unknown
  return if universal then .feasible else .impossible

private def classify (target : Expr) (fuel : Nat) : MetaM Feasibility := do
  let fuel + 1 := fuel | return .unknown
  let target := target.consumeMData
  if target.isAppOfArity ``And 2 then
    let left ← classify target.appFn!.appArg! fuel
    if left == .impossible then return .impossible
    let right ← classify target.appArg! fuel
    if right == .impossible then return .impossible
    return if left == .feasible && right == .feasible then .feasible else .unknown
  let result ← observing? do
    if let .forallE name domain body info := target then
      classifyQuantified domain (mkLambda name info domain body) true
    else if target.isAppOfArity ``Exists 2 then
      classifyQuantified target.appFn!.appArg! target.appArg! false
    else
      pure .unknown
  return result.getD .unknown

/-- Classify a candidate without constructing its certificate or changing elaboration state. -/
def screen (target : Expr) : MetaM Feasibility := do
  let context ← readThe Core.Context
  let start ← IO.getNumHeartbeats
  let cap := 1_000 * 1000
  let limit := if context.maxHeartbeats == 0 then cap else
    min cap (context.maxHeartbeats - (start - context.initHeartbeats))
  if limit == 0 then return .unknown
  let result ← tryCatchRuntimeEx
    (withoutModifyingState <|
      withTheReader Core.Context (fun c => { c with initHeartbeats := start, maxHeartbeats := limit }) do
        classify target 8)
    (fun error => if error.isMaxHeartbeat || error.isMaxRecDepth then pure .unknown else throw error)
  return if (← IO.getNumHeartbeats) - start ≤ limit then result else .unknown

end ATPResearch.ResidueObligation
