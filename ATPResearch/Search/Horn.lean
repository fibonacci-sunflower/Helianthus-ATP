import Lean.Elab.Tactic.Basic

open Lean Meta Elab Tactic

namespace ATPResearch.Horn

private structure Rule where
  premises : Array Expr
  conclusion : Expr
  proof : Expr
  deriving Inhabited

/-- Read a local proof of a proposition as a chain of nondependent implications. -/
private def readRule (proof type : Expr) : MetaM (Option Rule) := do
  if type.hasMVar || !(← isProp type) then
    return none
  let mut premises := #[]
  let mut conclusion := type.consumeMData
  while let .forallE _ premise body _ := conclusion do
    let premise := premise.consumeMData
    if body.hasLooseBVar 0 || premise.isForall || !(← isProp premise) then
      return none
    premises := premises.push premise
    conclusion := body.consumeMData
  return some { premises, conclusion, proof }

private abbrev RuleIndex := Std.HashMap Expr (Array Nat)

private def indexRules (rules : Array Rule) : RuleIndex := Id.run do
  let mut index : RuleIndex := {}
  for i in [:rules.size] do
    index := index.alter rules[i]!.conclusion fun existing => some ((existing.getD #[]).push i)
  return index

/-- Close the target's backward dependency graph under all rules with a relevant head. -/
private def relevantRules (rules : Array Rule) (index : RuleIndex) (target : Expr) : Array Rule :=
    Id.run do
  let mut atoms := #[target]
  let mut seen : Std.HashSet Expr := ({} : Std.HashSet Expr).insert target
  let mut next := 0
  while next < atoms.size do
    let atom := atoms[next]!
    next := next + 1
    for i in index.getD atom #[] do
      for premise in rules[i]!.premises do
        if !seen.contains premise then
          seen := seen.insert premise
          atoms := atoms.push premise
  return rules.filter fun rule => seen.contains rule.conclusion

private inductive Strategy where
  | full
  | relevant
  | demand

private structure Result where
  proof : Option Expr := none
  selectedRules : Nat := 0
  agendaPops : Nat := 0
  derivedAtoms : Nat := 0
  premiseEvents : Nat := 0
  demandPops : Nat := 0

/-- Fire ready rules, activating producers of demanded goals when the ready queue is empty. -/
private def saturate (rules : Array Rule) (target : Expr) (demandIndex : Option RuleIndex) :
    Result := Id.run do
  let mut waiting : Std.HashMap Expr (Array Nat) := {}
  let mut pending := Array.replicate rules.size 0
  let mut ready := #[]
  let mut demands := #[target]
  let mut requested : Std.HashSet Expr := ({} : Std.HashSet Expr).insert target
  let mut proofs : Std.HashMap Expr Expr := {}
  let mut result : Result := {}
  -- Initial activation uses the local declaration order for both eager strategies.
  let mut activate := if demandIndex.isNone then Array.range rules.size else #[]
  repeat
    for i in activate do
      let mut missing := 0
      for premise in rules[i]!.premises do
        if !proofs.contains premise then
          missing := missing + 1
          waiting := waiting.alter premise fun existing => some ((existing.getD #[]).push i)
          if demandIndex.isSome && !requested.contains premise then
            requested := requested.insert premise
            demands := demands.push premise
      pending := pending.set! i missing
      if missing == 0 then
        ready := ready.push i
    result := { result with selectedRules := result.selectedRules + activate.size }
    -- A registered premise receives exactly one notification when its witness is published.
    while result.agendaPops < ready.size do
      let rule := rules[ready[result.agendaPops]!]!
      result := { result with agendaPops := result.agendaPops + 1 }
      if proofs.contains rule.conclusion then
        continue
      let proof := mkAppN rule.proof (rule.premises.map fun premise => proofs[premise]!)
      result := { result with derivedAtoms := result.derivedAtoms + 1 }
      if rule.conclusion == target then
        return { result with proof := some proof }
      proofs := proofs.insert rule.conclusion proof
      for dependent in waiting.getD rule.conclusion #[] do
        let remaining := pending[dependent]! - 1
        pending := pending.set! dependent remaining
        result := { result with premiseEvents := result.premiseEvents + 1 }
        if remaining == 0 then
          ready := ready.push dependent
    let some index := demandIndex | break
    if result.demandPops == demands.size then
      break
    activate := index.getD demands[result.demandPops]! #[]
    result := { result with demandPops := result.demandPops + 1 }
  return result

private def solve (strategy : Strategy) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  if target.hasMVar || target.isForall || !(← isProp target) then
    throwError "Horn search expects a proposition without leading binders or metavariables"
  let mut rules := #[]
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      if let some rule ← readRule decl.toExpr (← instantiateMVars decl.type) then
        rules := rules.push rule
  let result := match strategy with
    | .full => saturate rules target none
    | .relevant => saturate (relevantRules rules (indexRules rules) target) target none
    | .demand => saturate rules target (some (indexRules rules))
  logInfo m!"atp_horn_work: {rules.size} {result.selectedRules} {result.agendaPops} {result.derivedAtoms} {result.premiseEvents} {result.demandPops}"
  let some proof := result.proof
    | throwError "Horn search could not derive the target from the supported local clauses"
  goal.assign proof
  replaceMainGoal []

/-- Search the target-relevant finite Horn program in the local context. -/
elab "horn_tabled" : tactic => solve .relevant

/-- Saturate the same local rules without filtering them by target relevance. -/
elab "horn_saturate" : tactic => solve .full

/-- Interleave goal expansion with witness propagation, stopping when the target has a proof. -/
elab "horn_demand" : tactic => solve .demand

end ATPResearch.Horn
