import Init.Data.List.Sublist
import Lean.Elab.Tactic.Basic

open Lean Meta Elab Tactic

namespace ATPResearch.FiniteSet

private structure Edge where
  source : Expr
  proof : Expr

private structure Union where
  whole : Expr
  left : Expr
  right : Expr

private structure Graph where
  incoming : Std.HashMap Expr (Array Edge) := {}
  unions : Std.HashMap Expr Union := {}
  parents : Std.HashMap Expr (Array Union) := {}
  premises : Nat := 0

private def subsetSides (type : Expr) : MetaM (Option (Expr × Expr)) := do
  unless type.isAppOfArity ``List.Subset 3 || type.isAppOfArity ``HasSubset.Subset 4 do
    return none
  let left := type.appFn!.appArg!
  let right := type.appArg!
  unless (← whnf (← inferType left)).isAppOfArity ``List 1 do return none
  let canonical ← mkAppM ``List.Subset #[left, right]
  unless ← isDefEq type canonical do return none
  return some (left, right)

private def unionChildren (whole : Expr) : MetaM (Option (Expr × Expr)) := do
  unless whole.isAppOfArity ``List.append 3 || whole.isAppOfArity ``HAppend.hAppend 6 do
    return none
  let left := whole.appFn!.appArg!
  let right := whole.appArg!
  let canonical ← mkAppM ``List.append #[left, right]
  unless ← isDefEq whole canonical do return none
  return some (left, right)

private def buildGraph (source target : Expr) : MetaM Graph := do
  let mut graph : Graph := {}
  let mut terms := #[source, target]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let some (left, right) ← subsetSides decl.type | continue
    let edge : Edge := ⟨left, decl.toExpr⟩
    graph := { graph with
      incoming := graph.incoming.alter right fun edges => some ((edges.getD #[]).push edge)
      premises := graph.premises + 1 }
    terms := (terms.push left).push right
  let mut seen : Std.HashSet Expr := {}
  let mut next := 0
  while next < terms.size do
    let whole := terms[next]!
    next := next + 1
    if seen.contains whole then continue
    seen := seen.insert whole
    let some (left, right) ← unionChildren whole | continue
    let union : Union := ⟨whole, left, right⟩
    graph := { graph with
      unions := graph.unions.insert whole union
      parents := (graph.parents.alter left fun parents => some ((parents.getD #[]).push union)).alter
        right fun parents => some ((parents.getD #[]).push union) }
    terms := (terms.push left).push right
  return graph

private structure Search where
  known : Std.HashMap Expr Expr := {}
  queue : Array Expr := #[]
  usedPremises : Nat := 0

private def publish (search : Search) (set proof : Expr) : Search :=
  { search with known := search.known.insert set proof, queue := search.queue.push set }

-- A queued proof has shape `set ⊆ target`. A parent union becomes available
-- once both operands have a proof, even if they were reached on different paths.
private def reach (graph : Graph) (source target : Expr) : MetaM (Option Expr × Search) := do
  let listType ← whnf (← inferType target)
  let nil ← mkAppOptM ``List.nil #[some listType.appArg!]
  let mut search := publish {} target (← mkAppM ``List.Subset.refl #[target])
  unless search.known.contains nil do
    search := publish search nil (← mkAppM ``List.nil_subset #[target])
  let mut next := 0
  while next < search.queue.size do
    if let some proof := search.known[source]? then return (some proof, search)
    let set := search.queue[next]!
    next := next + 1
    let proof := search.known[set]!
    for edge in graph.incoming.getD set #[] do
      search := { search with usedPremises := search.usedPremises + 1 }
      unless search.known.contains edge.source do
        search := publish search edge.source (← mkAppM ``List.Subset.trans #[edge.proof, proof])
    if let some union := graph.unions[set]? then
      for (child, name) in [(union.left, ``List.subset_append_left), (union.right, ``List.subset_append_right)] do
        unless search.known.contains child do
          let injection ← mkAppM name #[union.left, union.right]
          search := publish search child (← mkAppM ``List.Subset.trans #[injection, proof])
    for parent in graph.parents.getD set #[] do
      if search.known.contains parent.whole then continue
      let some left := search.known[parent.left]? | continue
      let some right := search.known[parent.right]? | continue
      let both ← mkAppM ``And.intro #[left, right]
      let law ← mkAppOptM ``List.append_subset #[none, some parent.left, some parent.right, some target]
      search := publish search parent.whole (← mkAppM ``Iff.mpr #[law, both])
  return (none, search)

private def proveSubset (graph : Graph) (source target : Expr) : MetaM Expr := do
  let (result, search) ← reach graph source target
  logInfo m!"atp_finite_set: {graph.premises} {search.usedPremises} {search.queue.size}"
  let some proof := result | throwError "finite-set inclusion search exhausted"
  return proof

private def memberSet (atom element : Expr) : MetaM Expr := do
  let set ← if atom.isAppOfArity ``List.Mem 3 && atom.appFn!.appArg! == element then
    pure atom.appArg!
  else if atom.isAppOfArity ``Membership.mem 5 && atom.appArg! == element then
    pure atom.appFn!.appArg!
  else throwError "expected list membership of the quantified element"
  let canonical ← mkAppM ``List.Mem #[element, set]
  unless ← isDefEq atom canonical do throwError "expected standard list membership"
  return set

/-- Prove list inclusion or membership equivalence using inclusion premises and append. -/
elab "finite_set_select" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  if target.hasMVar then throwError "finite-set search requires a fixed goal"
  let proof ← if let some (left, right) ← subsetSides target then do
    proveSubset (← buildGraph left right) left right
  else forallTelescope target fun elements body => do
    let #[element] := elements | throwError "expected inclusion or membership equivalence"
    unless body.isAppOfArity ``Iff 2 do throwError "expected membership equivalence"
    let left ← memberSet body.appFn!.appArg! element
    let right ← memberSet body.appArg! element
    let graph ← buildGraph left right
    let forward ← proveSubset graph left right
    let backward ← proveSubset graph right left
    mkLambdaFVars #[element] (← mkAppM ``Iff.intro #[mkApp forward element, mkApp backward element])
  goal.assign proof
  replaceMainGoal []

end ATPResearch.FiniteSet
