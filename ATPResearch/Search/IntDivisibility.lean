import Lean.Elab.Tactic.Grind

open Lean Meta Elab Tactic

namespace ATPResearch.IntDivisibility

private structure Monomial where
  factors : List Nat
  coefficient : Int
  deriving Inhabited

private abbrev Polynomial := Array Monomial

-- Factor indices follow first occurrence. Sorting them groups commuted products.
private def addTerm (sum : Polynomial) (term : Monomial) : Polynomial :=
  if term.coefficient == 0 then sum
  else if let some index := sum.findFinIdx? (·.factors == term.factors) then
    let coefficient := sum[index].coefficient + term.coefficient
    if coefficient == 0 then sum.eraseIdx index.val index.isLt
    else sum.set! index.val { term with coefficient }
  else sum.push term

private def scale (factor : Int) (poly : Polynomial) : Polynomial :=
  poly.map fun term => { term with coefficient := factor * term.coefficient }

private def product (left right : Polynomial) : MetaM Polynomial := do
  if left.size * right.size > 256 then throwError "polynomial product exceeds pair limit"
  let mut result := #[]
  for a in left do
    for b in right do
      let factors := a.factors ++ b.factors
      if factors.length > 8 then throwError "polynomial degree exceeds limit"
      result := addTerm result ⟨factors.mergeSort, a.coefficient * b.coefficient⟩
  return result

private structure ParseState where
  atoms : Array Expr := #[]
  indices : Std.HashMap Expr Nat := {}
  nodes : Nat := 0

private abbrev ParseM := StateT ParseState MetaM

private def atom (term : Expr) : ParseM Polynomial := do
  let state ← get
  if let some index := state.indices[term]? then return #[⟨[index], 1⟩]
  let index := state.atoms.size
  set { state with atoms := state.atoms.push term, indices := state.indices.insert term index }
  return #[⟨[index], 1⟩]

private partial def normalize (term : Expr) : ParseM Polynomial := do
  if (← get).nodes >= 256 then throwError "polynomial input exceeds node limit"
  modify fun state => { state with nodes := state.nodes + 1 }
  let term := term.consumeMData
  if let some value ← getIntValue? term then return addTerm #[] ⟨[], value⟩
  if term.isAppOfArity ``Neg.neg 3 || term.isAppOfArity ``Int.neg 1 then
    return scale (-1) (← normalize term.appArg!)
  if term.isAppOfArity ``HPow.hPow 6 || term.isAppOfArity ``Int.pow 2 then
    let some exponent ← getNatValue? term.appArg! | return ← atom term
    if exponent > 4 then return ← atom term
    if exponent == 0 then return #[⟨[], 1⟩]
    let base ← normalize term.appFn!.appArg!
    let mut power := base
    for _ in [1:exponent] do
      power ← product power base
    return power
  let op := if term.isAppOfArity ``HAdd.hAdd 6 || term.isAppOfArity ``Int.add 2 then some 1
    else if term.isAppOfArity ``HSub.hSub 6 || term.isAppOfArity ``Int.sub 2 then some (-1)
    else none
  if let some sign := op then
    let left ← normalize term.appFn!.appArg!
    let right ← normalize term.appArg!
    let sum := (scale sign right).foldl addTerm left
    if sum.size > 256 then throwError "polynomial sum exceeds term limit"
    return sum
  if term.isAppOfArity ``HMul.hMul 6 || term.isAppOfArity ``Int.mul 2 then
    return ← product (← normalize term.appFn!.appArg!) (← normalize term.appArg!)
  atom term

private def renderTerm (atoms : Array Expr) (term : Monomial) : MetaM Expr := do
  if term.coefficient == 1 then
    if let head :: tail := term.factors then
      return ← tail.foldlM (fun left i => mkAppM ``HMul.hMul #[left, atoms[i]!]) atoms[head]!
  term.factors.foldlM (fun left i => mkAppM ``HMul.hMul #[left, atoms[i]!]) (mkIntLit term.coefficient)

private def quotient (atoms : Array Expr) (poly : Polynomial) (divisor : Int) : MetaM Expr := do
  let mut result := none
  for term in poly do
    if term.coefficient % divisor != 0 then
      throwError "coefficient {term.coefficient} is not divisible by {divisor}"
    let summand ← renderTerm atoms { term with coefficient := term.coefficient / divisor }
    result ← if let some previous := result then
      some <$> mkAppM ``HAdd.hAdd #[previous, summand]
    else pure (some summand)
  return result.getD (mkIntLit 0)

/-- Propose a witness by dividing the coefficients of an integer polynomial. -/
elab "integer_divisibility" : tactic => withMainContext do
  let start ← IO.getNumHeartbeats
  let target ← instantiateMVars (← (← getMainGoal).getType)
  unless target.isAppOfArity ``Dvd.dvd 4 do throwError "expected an integer divisibility goal"
  let divisor := target.appFn!.appArg!
  unless ← isDefEq (← inferType divisor) (mkConst ``Int) do
    throwError "expected an integer divisor"
  let some divisor ← getIntValue? divisor | throwError "expected a literal divisor"
  if divisor == 0 then throwError "expected a nonzero divisor"
  let (poly, state) ← (normalize target.appArg!).run {}
  let witness ← Term.exprToSyntax (← quotient state.atoms poly divisor)
  evalTactic (← `(tactic| refine ⟨$witness, ?_⟩))
  let check ← IO.getNumHeartbeats
  evalTactic (← `(tactic| first | rfl | grind only))
  let done ← IO.getNumHeartbeats
  logInfo m!"atp_integer_divisibility: {state.atoms.size} {poly.size} {check - start} {done - check}"

end ATPResearch.IntDivisibility
