import Lean

open Lean Meta Elab Tactic

namespace ATPResearch.SetCounterexample

private inductive SetTerm where
  | variable (index : Nat)
  | union (left right : SetTerm)
  | inter (left right : SetTerm)
  | image (function : Nat) (argument : SetTerm)

private def decode (variables : Array Expr) (functions : Array Bool) (term : Expr) :
    Nat → Option SetTerm
  | 0 => none
  | fuel + 1 => do
    let term := term.consumeMData
    if let some index := variables.idxOf? term then
      if functions[index]! then none else some (.variable index)
    else if term.isAppOfArity ``Max.max 4 then
      return .union (← decode variables functions term.appFn!.appArg! fuel)
        (← decode variables functions term.appArg! fuel)
    else if term.isAppOfArity ``Min.min 4 then
      return .inter (← decode variables functions term.appFn!.appArg! fuel)
        (← decode variables functions term.appArg! fuel)
    else if term.isAppOfArity `Set.image 4 then
      let index ← variables.idxOf? term.appFn!.appArg!
      if functions[index]! then
        return .image index (← decode variables functions term.appArg! fuel)
      else none
    else none

private def threePointMaps : Array (Array Nat) :=
  #[#[1, 2, 0], #[2, 0, 1], #[1, 2, 2], #[0, 0, 1],
    #[0, 1, 2], #[0, 0, 0], #[1, 1, 1], #[2, 2, 2]]

private def evaluate (carrier : Nat) (values : Array Nat) : SetTerm → Nat
  | .variable index => values[index]!
  | .union left right => evaluate carrier values left ||| evaluate carrier values right
  | .inter left right => evaluate carrier values left &&& evaluate carrier values right
  | .image function argument =>
    let members := evaluate carrier values argument
    let mapping := values[function]!
    if carrier == 3 then Id.run do
      let table := threePointMaps[mapping]!
      let mut image := 0
      for point in [:3] do
        if members.testBit point then image := image ||| (1 <<< table[point]!)
      return image
    else if members == 0 || mapping == 0 then members
    else if mapping == 3 then 2 * (members % 2) + members / 2
    else 1 <<< (mapping - 1)

private def valuation (radices : Array Nat) (code : Nat) : Array Nat := Id.run do
  let mut remainder := code
  let mut values := #[]
  for radix in radices do
    values := values.push (remainder % radix)
    remainder := remainder / radix
  return values

private def tableWitness (table : Array Nat) : MetaM Expr :=
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let atZero ← mkAppM ``Eq #[x, mkNatLit 0]
    let atOne ← mkAppM ``Eq #[x, mkNatLit 1]
    let tail ← mkAppM ``ite #[atOne, mkNatLit table[1]!, mkNatLit table[2]!]
    let body ← mkAppM ``ite #[atZero, mkNatLit table[0]!, tail]
    mkLambdaFVars #[x] body

private def instantiate (carrier : Nat) (functions : Array Bool)
    (values : Array Nat) : MetaM (Array Expr) := do
  let mut arguments := #[]
  let nat := mkConst ``Nat
  for isFunction in functions, value in values do
    let bound := mkBVar 0
    let eq (n : Nat) := mkApp3 (mkConst ``Eq [Level.one]) nat bound (mkNatLit n)
    if isFunction && carrier == 3 then
      arguments := arguments.push (← tableWitness threePointMaps[value]!)
    else if isFunction then
      let body := match value with
        | 0 => bound
        | 3 => mkApp2 (mkConst ``Nat.sub) (mkNatLit 1) bound
        | _ => mkNatLit (value - 1)
      arguments := arguments.push (mkLambda `x .default nat body)
    else
      let small := match value % 4 with
        | 0 => mkConst ``False
        | 1 => eq 0
        | 2 => eq 1
        | _ => mkApp2 (mkConst ``Or) (eq 0) (eq 1)
      let body := if value == 4 then eq 2
        else if value > 4 then mkApp2 (mkConst ``Or) small (eq 2)
        else small
      arguments := arguments.push (← mkAppM `Set.ofPred #[mkLambda `x .default nat body])
  return arguments

private def replay (claim : Expr) (carrier : Nat) (functions : Array Bool) (values : Array Nat)
    (point : Nat) (equality wrapped : Bool) : TacticM Unit := do
  let witness ← Term.exprToSyntax (mkAppN claim (← instantiate carrier functions values))
  let point := Syntax.mkNumLit (toString point)
  let setName := mkIdent `Set
  let memImage : Term := mkIdent `Set.mem_image
  let memUnion : Term := mkIdent `Set.mem_union
  let memInter : Term := mkIdent `Set.mem_inter_iff
  let memPredicate : Term := mkIdent `Set.mem_ofPred_eq
  let check ← if equality then
      `(tacticSeq| have projected := congrArg (fun s : $setName Nat => ($point : Nat) ∈ s) instanceProof
                   simp [$memImage:term, $memUnion:term, $memInter:term, $memPredicate:term] at projected)
    else
      `(tacticSeq| have projected := @instanceProof $point (by
                     simp [$memImage:term, $memUnion:term, $memInter:term, $memPredicate:term])
                   simp [$memImage:term, $memUnion:term, $memInter:term, $memPredicate:term] at projected)
  withOptions (fun options => options.setBool `linter.unusedSimpArgs false) do
    if wrapped then
      evalTactic (← `(tactic| rcases $witness:term with instanceProof | instanceProof <;>
        first | exact instanceProof | ($check)))
    else
      evalTactic (← `(tactic| have instanceProof := $witness; ($check)))
  unless (← getUnsolvedGoals).isEmpty do
    throwError "the generated set model did not replay"

namespace Support

def Matches (predicate : Nat → Prop) (points : List Nat) : Prop :=
  ∀ x, predicate x ↔ x ∈ points

theorem empty : Matches (fun _ => False) [] := fun _ => by simp

theorem singleton (point : Nat) : Matches (fun x => x = point) [point] := fun _ => by simp

theorem union {p q : Nat → Prop} {a b : List Nat} (hp : Matches p a) (hq : Matches q b) :
    Matches (fun x => p x ∨ q x) (a ++ b) := fun x => by simp only [hp x, hq x, List.mem_append]

theorem inter {p q : Nat → Prop} {a b : List Nat} (hp : Matches p a) (hq : Matches q b) :
    Matches (fun x => p x ∧ q x) (a.filter b.contains) := fun x => by
  simp only [hp x, hq x, List.mem_filter, List.contains_iff_mem]

theorem image (f : Nat → Nat) {p : Nat → Prop} {a : List Nat} (hp : Matches p a) :
    Matches (fun x => ∃ y, p y ∧ f y = x) (a.map f) := fun x => by
  simp only [List.mem_map, show ∀ y, p y ↔ y ∈ a from hp]

theorem hit {p : Nat → Prop} {a : List Nat} (hp : Matches p a) {x : Nat}
    (h : a.contains x = true) : p x :=
  (hp x).mpr (List.contains_iff_mem.mp h)

theorem miss {p : Nat → Prop} {a : List Nat} (hp : Matches p a) {x : Nat}
    (h : a.contains x = false) : ¬p x :=
  fun occurs => Bool.noConfusion (h.symm.trans (List.contains_iff_mem.mpr ((hp x).mp occurs)))

end Support

private def support (arguments : Array Expr) (values : Array Nat) : SetTerm → MetaM Expr
  | .variable index => do
    let mask := values[index]!
    let mut proof := mkConst ``Support.empty
    for point in [:3] do
      if mask.testBit point then
        let singleton := mkApp (mkConst ``Support.singleton) (mkNatLit point)
        proof ← if proof.isConstOf ``Support.empty then pure singleton
          else mkAppM ``Support.union #[proof, singleton]
    return proof
  | .union l r => do
    mkAppM ``Support.union #[(← support arguments values l), (← support arguments values r)]
  | .inter l r => do
    mkAppM ``Support.inter #[(← support arguments values l), (← support arguments values r)]
  | .image i s => do
    mkAppM ``Support.image #[arguments[i]!, (← support arguments values s)]

private def membershipEvidence (point : Expr) (supportProof : Expr) (present : Bool) : MetaM Expr := do
  let members := (← inferType supportProof).appArg!
  let membership ← mkAppM ``List.contains #[members, point]
  let decision ← mkDecideProof (← mkEq membership (toExpr present))
  mkAppM (if present then ``Support.hit else ``Support.miss) #[supportProof, decision]

private def replayDirect (claim : Expr) (carrier : Nat) (functions : Array Bool)
    (values : Array Nat) (left right : SetTerm) (point : Nat)
    (equality leftPresent : Bool) : TacticM Unit := do
  let arguments ← instantiate carrier functions values
  let instanceProof := mkAppN claim arguments
  let target ← inferType instanceProof
  let point := mkNatLit point
  let l ← support arguments values left
  let r ← support arguments values right
  let hit ← membershipEvidence point (if leftPresent then l else r) true
  let miss ← membershipEvidence point (if leftPresent then r else l) false
  let contradict (comparison : Expr) : MetaM Expr := do
    if equality then
      let setType ← mkAppM `Set #[mkConst ``Nat]
      let projection ← withLocalDeclD `s setType fun s => do
        mkLambdaFVars #[s] (← mkAppM `Set.Mem #[s, point])
      let eq ← if leftPresent then pure comparison else mkAppM ``Eq.symm #[comparison]
      let projected ← mkAppM ``congrArg #[projection, eq]
      return mkApp miss (← mkAppM ``Eq.mp #[projected, hit])
    else
      return mkApp miss (mkApp2 comparison point hit)
  let proof ← if target.isAppOfArity ``Or 2 then do
      let refuter (branch : Expr) := withLocalDeclD `h branch fun h => do
        mkLambdaFVars #[h] (← if branch.isConstOf ``False then pure h else contradict h)
      mkAppM ``Or.elim #[instanceProof, (← refuter target.appFn!.appArg!), (← refuter target.appArg!)]
    else contradict instanceProof
  check proof
  (← getMainGoal).assign proof
  replaceMainGoal []

private def contradictionBody (body : Expr) : Option (Expr × Bool) :=
  if body.isAppOfArity ``Or 2 then
    let left := body.appFn!.appArg!
    let right := body.appArg!
    if left.isConstOf ``False then some (right, true)
    else if right.isConstOf ``False then some (left, true)
    else none
  else some (body, false)

private def refute (swap threePoints direct : Bool) : TacticM Unit := withMainContext do
  unless (← getEnv).contains `Set.ofPred do throwError "expected the Mathlib Set API"
  let (claim, goal) ← (← getMainGoal).intro1P
  replaceMainGoal [goal]
  goal.withContext do
    unless (← whnf (← goal.getType)).isConstOf ``False do
      throwError "expected the negation of a universal set statement"
    let hypothesis := mkFVar claim
    forallTelescope (← inferType hypothesis) fun variables body => do
      unless variables.size > 0 && variables.size ≤ 6 do
        throwError "expected one to six universal variables"
      let nat := mkConst ``Nat
      let setType ← mkAppM `Set #[nat]
      let mut functions := #[]
      for binder in variables do
        let type ← inferType binder
        if ← isDefEq type setType then
          functions := functions.push false
        else if ← isDefEq type (← mkArrow nat nat) then
          functions := functions.push true
        else
          throwError "expected Set Nat or Nat → Nat binders"
      let some (comparison, wrapped) := contradictionBody body
        | throwError "expected an equality or inclusion, optionally disjoined with False"
      let equality := comparison.isAppOfArity ``Eq 3
      unless equality || comparison.isAppOfArity ``LE.le 4 do
        throwError "expected a set equality or inclusion"
      let some left := decode variables functions comparison.appFn!.appArg! 16
        | throwError "unsupported left set expression"
      let some right := decode variables functions comparison.appArg! 16
        | throwError "unsupported right set expression"
      let mut visited := 0
      let mut attempts := 0
      for carrier in (if threePoints && functions.contains true then #[2, 3] else #[2]) do
        if attempts == 8 then break
        let radices := functions.map fun isFunction =>
          if carrier == 3 then (if isFunction then threePointMaps.size else 8)
          else if isFunction && !swap then 3 else 4
        let count := radices.foldl (· * ·) 1
        for code in [:min (256 - visited) count] do
          visited := visited + 1
          let values := valuation radices code
          let lhs := evaluate carrier values left
          let rhs := evaluate carrier values right
          let different := if equality then lhs ^^^ rhs else lhs ^^^ (lhs &&& rhs)
          if different == 0 then continue
          let point := if different.testBit 0 then 0 else if different.testBit 1 then 1 else 2
          attempts := attempts + 1
          let verify := if direct then
              replayDirect hypothesis carrier functions values left right point equality (lhs.testBit point)
            else replay hypothesis carrier functions values point equality wrapped
          if (← observing? verify).isSome then
            let arguments ← (← instantiate carrier functions values).mapM fun arg => do
              return (← ppExpr arg).pretty
            logInfo m!"atp_search_witness {(toJson arguments).compress}"
            logInfo m!"atp_set_counterexample: {visited} {point} {carrier}"
            return
          if attempts == 8 then break
      throwError "no verified counterexample within the set-model search bounds"

/-- Search the identity and constant maps and recheck a distinguishing membership. -/
elab "atp_set_counterexample" : tactic => refute false false false

/-- Also search the swap, completing the palette of maps on two points. -/
elab "atp_set_counterexample_swap" : tactic => refute true false false

/-- Use any remaining search budget on a fixed three-point palette. -/
elab "atp_set_counterexample_three" : tactic => refute true true false

/-- Use the staged search and construct membership evidence directly. -/
elab "atp_set_counterexample_direct" : tactic => refute true true true

/-- Check the quantified comparison head before allocating any finite models. -/
elab "atp_set_counterexample_gated" : tactic => withMainContext do
  unless (← getEnv).contains `Set.ofPred do throwError "expected the Mathlib Set API"
  let .forallE _ claim result _ := (← whnf (← getMainTarget)).consumeMData
    | throwError "expected a negation"
  unless result.isConstOf ``False do throwError "expected a negation"
  let some (comparison, _) := contradictionBody claim.getForallBody
    | throwError "expected a set comparison"
  unless comparison.isAppOfArity ``Eq 3 || comparison.isAppOfArity ``LE.le 4 do
    throwError "expected an equality or inclusion"
  let type := comparison.getAppArgs[0]!
  unless type.isAppOfArity `Set 1 && type.appArg!.isConstOf ``Nat do
    throwError "expected a comparison of Set Nat"
  refute true true true

end ATPResearch.SetCounterexample
