import ATPResearch.Search.Induction
import ATPResearch.Search.AffineNormalization
import ATPResearch.Search.ResidueCases
import ATPResearch.Search.ResidueTransition
import Lean.Meta.Offset
import Lean.Meta.RecExt
import Lean.Meta.Reduce
import Lean.Util.ForEachExpr

open Lean Meta Elab Tactic

namespace ATPResearch.JointInduction

private def isUnaryNatRecursion (name : Name) : MetaM Bool := do
  unless ← isRecursiveDefinition name do return false
  let .forallE _ domain result _ := (← getConstInfo name).type | return false
  return domain.isConstOf `Nat && result.isConstOf `Nat

private def successorArgument? (term : Expr) : Option Expr :=
  match_expr term with
  | Nat.succ n => some n
  | Nat.add n offset =>
    if ResidueCases.literalNat? offset == some 1 then some n else none
  | HAdd.hAdd _ _ _ _ n offset =>
    if term == mkNatAdd n offset && ResidueCases.literalNat? offset == some 1 then some n else none
  | _ => none

/-- Inspect direct calls on the predecessor and, for two-base equations, the older row. -/
private def predecessorCalls (name : Name) (twoBase : Bool) : MetaM (Array Name) := do
  let some equations ← getEqnsFor? name | return #[]
  let mut result := #[]
  for equation in equations do
    let matching ← forallTelescope (← getConstInfo equation).type fun _ body => do
      let some (_, lhs, rhs) := body.eq? | return #[]
      unless lhs.isAppOfArity name 1 do return #[]
      let major := lhs.appArg!
      let some predecessor := if major.isAppOfArity `Nat.succ 1 then some major.appArg!
        else if twoBase then successorArgument? major else none | return #[]
      let older := if twoBase && !predecessor.isFVar then
        (successorArgument? predecessor).filter Expr.isFVar else none
      unless predecessor.isFVar || older.isSome do return #[]
      let found ← IO.mkRef (#[] : Array Name)
      rhs.forEach fun term => do
        if term.isApp && (term.appArg! == predecessor || older.any (fun n =>
            term.appArg! == n || successorArgument? term.appArg! == some n)) then
          if let .const head _ := term.appFn! then
            if ← isUnaryNatRecursion head then
              found.modify (·.push head)
      found.get
    for callee in matching do
      unless result.contains callee do result := result.push callee
  return result

private def component (root : Name) (twoBase : Bool) : MetaM (Option (Array Name)) := do
  let mut vertices := #[root]
  let mut edges : Array (Name × Array Name) := #[]
  while edges.size < vertices.size do
    let source := vertices[edges.size]!
    let targets ← predecessorCalls source twoBase
    edges := edges.push (source, targets)
    for target in targets do
      unless vertices.contains target do
        if vertices.size == 4 then return none
        vertices := vertices.push target
  -- Every discovered vertex is reachable from the root. Keep only those that can return to it.
  let mut returns := #[root]
  repeat
    let previous := returns.size
    for (source, targets) in edges do
      if !returns.contains source && targets.any returns.contains then
        returns := returns.push source
    if previous == returns.size then break
  return some (vertices.filter returns.contains)

private inductive JointMode where
  | shared
  | sharedArithmetic
  | offsets
  | affine (screenThird : Bool)
  | mixed
  | exactReuse
  | normalize
  | narrow
  | adaptive
  | symbolic

private inductive CompanionForm where
  | standalone
  | relative
  | exactReuse
  deriving BEq

private structure ScheduleWork where
  route : String := "failed"
  members : Nat := 0
  ordinary : Nat := 0
  gate : Nat := 0
  motive : Nat := 0
  setup : Nat := 0
  successor : Nat := 0
  base : Nat := 0
  cancellation : Option Bool := none
  cancellationRaw : Nat := 0
  ordinaryClosed : Bool := false
  root : Option Bool := none
  rootRaw : Nat := 0
  helperUnfolded : Bool := false
  periodicModulus : Nat := 0
  periodicLift : Option (Nat × Nat) := none
  periodicFit : Bool := false
  periodicClosed : Bool := false
  periodicRaw : Nat := 0
  periodicSamplingRaw : Nat := 0
  periodicSteps : Nat := 0
  periodicFallback : Nat := 0
  periodicBase : String := "unreached"
  periodicSuccessor : String := "unreached"
  periodicProof : String := "unreached"
  periodicCheck : ResidueTransition.CheckWork := {}

private def measureStage (work : Option (IO.Ref ScheduleWork))
    (record : ScheduleWork → Nat → ScheduleWork) (action : TacticM α) : TacticM α := do
  let some work := work | return ← action
  let start ← IO.getNumHeartbeats
  try action finally
    let stop ← IO.getNumHeartbeats
    work.modify (fun state => record state (stop - start))

private def baseValue (name : Name) : MetaM (Option Nat) := do
  let some equations ← getEqnsFor? name | return none
  for equation in equations do
    let value ← forallTelescope (← getConstInfo equation).type fun _ body => do
      let some (_, lhs, rhs) := body.eq? | return none
      unless lhs.isAppOfArity name 1 do return none
      unless (← (evalNat lhs.appArg!).run) == some 0 do return none
      (evalNat rhs).run
    if value.isSome then return value
  return none

private def numericSample (expr : Expr) : MetaM (Option Nat) := do
  if expr.hasFVar || expr.hasMVar then return none
  if let some value ← (evalNat expr).run then return some value
  let normal ← withTransparency .all (reduce expr)
  (evalNat normal).run

/-- Recognize a linear expression without extrapolating its shape from numeric samples. -/
private partial def linearSyntax (focus : FVarId) (expr : Expr) : OptionT MetaM (Nat × Nat) := do
  let expr := expr.consumeMData
  if expr == mkFVar focus then return (1, 0)
  if !expr.hasFVar && !expr.hasMVar then return (0, ← evalNat expr)
  match_expr expr with
  | Nat.succ arg =>
    let (slope, base) ← linearSyntax focus arg
    return (slope, base + 1)
  | Nat.add lhs rhs => add lhs rhs
  | HAdd.hAdd _ _ _ inst lhs rhs => do
    guard (← Structural.isInstHAddNat inst)
    add lhs rhs
  | Nat.mul lhs rhs => mul lhs rhs
  | HMul.hMul _ _ _ inst lhs rhs => do
    guard (← Structural.isInstHMulNat inst)
    mul lhs rhs
  | _ => failure
where
  add lhs rhs := do
    let (a, b) ← linearSyntax focus lhs
    let (c, d) ← linearSyntax focus rhs
    return (a + c, b + d)
  mul lhs rhs := do
    let (a, b) ← linearSyntax focus lhs
    let (c, d) ← linearSyntax focus rhs
    guard (a == 0 || c == 0)
    return (a * d + b * c, b * d)

private def shiftedEquation (lhs rhs : Expr) (base rhsBase : Nat) : MetaM Expr :=
  if base > rhsBase then
    mkEq lhs (mkNatAdd rhs (mkNatLit (base - rhsBase)))
  else if base < rhsBase then
    -- Put the difference on the left to avoid truncated Nat subtraction.
    mkEq (mkNatAdd lhs (mkNatLit (rhsBase - base))) rhs
  else
    mkEq lhs rhs

private structure AffineFit where
  base : Nat
  companions : Array (Nat × Nat)

/-- Fit one nonnegative affine form per companion and optionally screen it on a third input. -/
private def fitAffine (members : Array Name) (focus : FVarId) (rhs : Expr) (screenThird : Bool) :
    TacticM AffineFit := do
  let sampleCount := if screenThird then 3 else 2
  let mut samples : Array (Array Nat) := #[]
  for name in members do
    let mut values := #[]
    for i in [:sampleCount] do
      let some (some value) ← observing? (numericSample (mkApp (mkConst name) (mkNatLit i)))
        | logInfo "atp_joint_affine_work: unavailable"
          throwError "a function sample did not reduce to a natural number"
      values := values.push value
    samples := samples.push values
  for i in [:sampleCount] do
    let some (some expected) ← observing? (numericSample (rhs.replaceFVarId focus (mkNatLit i)))
      | logInfo "atp_joint_affine_work: unavailable"
        throwError "a target sample did not reduce to a natural number"
    unless samples[0]![i]! == expected do
      logInfo "atp_joint_affine_work: target_mismatch"
      throwError "a numeric sample contradicts the target"
  let mut companions := #[]
  for i in [1:members.size] do
    let values := samples[i]!
    let base := values[0]!
    let next := values[1]!
    let slope := next - base
    unless next ≥ base && (!screenThird || values[2]! == base + slope * 2) do
      logInfo "atp_joint_affine_work: companion_mismatch"
      throwError "a companion sample contradicts a nonnegative affine specification"
    companions := companions.push (slope, base)
  return { base := samples[0]![0]!, companions }

private def buildAffine (members : Array Name) (focus : FVarId) (rhs : Expr) (fit : AffineFit)
    (targetForm : Option (Nat × Nat)) (form : CompanionForm) : MetaM (Array Expr × Nat) := do
  let mut hypotheses := #[]
  let mut preserved : Nat := 0
  for i in [:fit.companions.size] do
    let (slope, base) := fit.companions[i]!
    let parameter := mkFVar focus
    let lhs := mkApp (mkConst members[i + 1]!) parameter
    if targetForm.any (fun (a, b) =>
      a == slope && b == fit.base && (form == .relative || base == b)) then
      hypotheses := hypotheses.push (← shiftedEquation lhs rhs base fit.base)
      preserved := preserved + 1
      continue
    let linear := if slope == 0 then mkNatLit 0 else
      if slope == 1 then parameter else mkNatMul (mkNatLit slope) parameter
    let expected := if base == 0 then linear else
      if slope == 0 then mkNatLit base else mkNatAdd linear (mkNatLit base)
    hypotheses := hypotheses.push (← mkEq lhs expected)
  return (hypotheses, preserved)

private def affineEquations (members : Array Name) (focus : FVarId) (rhs : Expr)
    (screenThird : Bool) (form : CompanionForm) : TacticM (Array Expr) := do
  let fit ← fitAffine members focus rhs screenThird
  let targetForm ← if form != .standalone then (linearSyntax focus rhs).run else pure none
  let (hypotheses, preserved) ← buildAffine members focus rhs fit targetForm form
  if form != .standalone then
    logInfo m!"atp_joint_relative_work: {preserved}"
  logInfo "atp_joint_affine_work: proposed"
  return hypotheses

private def companionEquations (mode : JointMode) (members : Array Name) (focus : FVarId)
    (rhs : Expr) : TacticM (Array Expr) := do
  match mode with
  | .affine screenThird => return ← affineEquations members focus rhs screenThird .standalone
  | .mixed => return ← affineEquations members focus rhs true .relative
  | .exactReuse | .normalize | .narrow => return ← affineEquations members focus rhs true .exactReuse
  | _ => pure ()
  let mut conjectures := #[]
  if let .offsets := mode then
    let some rhsBase ← (evalNat (rhs.replaceFVarId focus (mkNatLit 0))).run
      | logInfo "atp_joint_offset_work: base_unavailable 0 0"
        throwError "the proposed right-hand side has no evaluable numeric base"
    let some rootBase ← baseValue members[0]!
      | logInfo "atp_joint_offset_work: base_unavailable 0 0"
        throwError "the target function has no evaluable numeric base"
    unless rootBase == rhsBase do
      logInfo "atp_joint_offset_work: base_mismatch 0 0"
      throwError "the target's zero equation contradicts the proposed base"
    let mut positive : Nat := 0
    let mut negative : Nat := 0
    for name in members.toList.drop 1 do
      let some base ← baseValue name
        | logInfo "atp_joint_offset_work: base_unavailable 0 0"
          throwError "a companion function has no evaluable numeric base"
      let lhs := mkApp (mkConst name) (mkFVar focus)
      if base > rhsBase then
        positive := positive + 1
      else if base < rhsBase then
        negative := negative + 1
      conjectures := conjectures.push (← shiftedEquation lhs rhs base rhsBase)
    logInfo m!"atp_joint_offset_work: proposed {positive} {negative}"
  else
    for name in members.toList.drop 1 do
      conjectures := conjectures.push (← mkEq (mkApp (mkConst name) (mkFVar focus)) rhs)
  return conjectures

private def setupBundle (focus : FVarId) (members : Array Name) (conjuncts : Array Expr) :
    TacticM (Expr × Array InductionSubgoal × Syntax) := do
  let bundle := conjuncts.pop.toList.foldr (fun p q => mkApp2 (mkConst `And) p q) conjuncts.back!
  let witness ← mkFreshExprSyntheticOpaqueMVar bundle
  let branches ← witness.mvarId!.induction focus `Nat.rec
  let args ← members.mapM fun rule => `(Parser.Tactic.simpLemma| $(mkIdent rule):ident)
  let cleanup ← `(tactic| simp_all (config := { failIfUnchanged := false }) [$args,*,
    Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm])
  return (witness, branches, cleanup.raw)

private def simplifyBranch (branch : MVarId) (cleanup : Syntax) : TacticM Unit := do
  setGoals [← branch.casesAnd]
  withOptions (fun o => o.setBool `linter.unusedSimpArgs false) <| evalTactic cleanup

private def finishArithmetic : TacticM Unit := do
  unless (← getUnsolvedGoals).isEmpty do
    evalTactic (← `(tactic| all_goals (try omega)))

private def normalizeSuccessor (branch : InductionSubgoal) : TacticM Unit := do
  let some (Expr.fvar predecessor) := branch.fields[0]? | return
  let goals ← getUnsolvedGoals
  let mut residual := []
  for goal in goals do
    unless ← AffineNormalization.prove goal predecessor do
      residual := goal :: residual
  setGoals residual.reverse
  logInfo m!"atp_joint_normalization_work: {goals.length} {goals.length - residual.length}"

private def boundedAttempt (cap : Nat) (action : TacticM α) : TacticM (Option α) := do
  let context ← readThe Core.Context
  let start ← IO.getNumHeartbeats
  let limit := if context.maxHeartbeats == 0 then cap else
    min cap (context.maxHeartbeats - (start - context.initHeartbeats))
  if limit == 0 then return none
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with initHeartbeats := start, maxHeartbeats := limit }) do
      let result ← observing? action
      if (← IO.getNumHeartbeats) - start > limit then return none
      return result)
    (fun e => if e.isMaxHeartbeat then pure none else throw e)

/-- Find the unique general successor equation and instantiate its body at the predecessor. -/
private def successorEquation (name : Name) (predecessor : Expr)
    (atTwo := false) : MetaM (Option (Name × Expr)) := do
  let some equations ← getEqnsFor? name | return none
  let mut result := none
  for equation in equations do
    let body ← forallTelescope (← getConstInfo equation).type fun locals type => do
      let #[parameter] := locals | return none
      let some (_, lhs, rhs) := type.eq? | return none
      unless lhs.isAppOfArity name 1 do return none
      if atTwo then
        unless ((successorArgument? lhs.appArg!).bind successorArgument?) == some parameter do return none
      else unless lhs.appArg! == mkApp (mkConst `Nat.succ) parameter do return none
      return some (rhs.replaceFVar parameter predecessor)
    if let some body := body then
      if result.isSome then return none
      result := some (equation, body)
  return result

-- Nat addition by one is definitionally equal to Nat.succ.
private def normalizeSuccessorArgument (body older : Expr) : Expr :=
  body.replace fun term =>
    if successorArgument? term == some older then some (mkApp (mkConst `Nat.succ) older) else none

private def selfSubtraction? (term : Expr) : Option Expr :=
  match_expr term with
  | Nat.sub lhs rhs => if lhs == rhs then some lhs else none
  | HSub.hSub _ _ _ _ lhs rhs =>
    if lhs == rhs && term == mkNatSub lhs rhs then some lhs else none
  | _ => none

private def hasOtherRecursiveArgument (body predecessor : Expr) (members : Array Name)
    (older : Option Expr := none) : Bool :=
  (body.find? fun expr => match expr with
    | .app (.const callee _) arg => members.contains callee && arg != predecessor && older != some arg
    | _ => false).isSome

-- Keep the equation's proof when simplifying a guard in its right-hand side.
private def simplifySuccessorGuards (equation : Simp.Result) (history := false) : MetaM Simp.Result := do
  let lemmas := #[``Nat.lt_irrefl, ``Nat.not_succ_le_self, ``Nat.le_refl,
    ``ite_false, ``ite_true, ``dite_false, ``dite_true]
  let lemmas := if history then lemmas ++ #[``Nat.succ_ne_zero,
    ``Nat.succ_sub_one, ``Nat.pred_succ] else lemmas
  let rules ← lemmas.foldlM
      (init := ({} : SimpTheorems)) fun rules lemma => rules.addConst lemma
  let ctx ← Simp.mkContext (config := { maxSteps := 256, dsimp := false, letToHave := false })
    (simpTheorems := #[rules])
  let (result, _) ← simp equation.expr ctx
  equation.mkEqTrans result

private def natSum? (term : Expr) : Option (Expr × Expr) :=
  match_expr term with
  | Nat.add a b => some (a, b)
  | HAdd.hAdd _ _ _ _ a b => if term == mkNatAdd a b then some (a, b) else none
  | _ => none

private def natProduct? (term : Expr) : Option (Expr × Expr) :=
  match_expr term with
  | Nat.mul a b => some (a, b)
  | HMul.hMul _ _ _ _ a b => if term == mkNatMul a b then some (a, b) else none
  | _ => none

private inductive RemainderOperator where
  | add
  | mul
  | branch (condition decision : Expr)

private def natConditional? (term : Expr) : Option (Expr × Expr × Expr × Expr) := do
  guard (term.isAppOfArity ``ite 5)
  let #[type, condition, decision, a, b] := term.getAppArgs | none
  guard (type.isConstOf ``Nat)
  return (condition, decision, a, b)

private def remainderOperation? (products : Bool) (guardAllowed : Expr → Bool) (term : Expr) :
    Option (RemainderOperator × Expr × Expr) := do
  if let some (a, b) := natSum? term then return (.add, a, b)
  if products then
    if let some (a, b) := natProduct? term then return (.mul, a, b)
  let (condition, decision, a, b) ← natConditional? term
  guard (guardAllowed condition)
  return (.branch condition decision, a, b)

private structure RemainderGuards where
  period : Option Nat := none
  recursive : Bool := false

private def recursiveGuardRemainder? (modulus : Option Nat) (known : Expr → Bool)
    (term : Expr) : Option (Expr × Nat) := do
  let m ← modulus
  let (call, divisor) ← ResidueCases.literalMod? term
  guard (divisor > 0 && m % divisor == 0 && known call)
  return (call, divisor)

-- Free indices and component calls must be covered by the available residues.
private def residueGuard (members : Array Name) (indices : Array Expr)
    (period : Option Nat) (recursiveRemainder : Expr → Option (Expr × Nat))
    (condition : Expr) : Bool := Id.run do
  let some period := period | return false
  let closed := condition.replace fun term => do
    if (recursiveRemainder term).isSome then return mkNatLit 0
    let (index, divisor) ← ResidueCases.literalMod? term
    guard (divisor == period && indices.contains index)
    return mkNatLit 0
  return !closed.hasFVar && !closed.hasMVar && !closed.getUsedConstants.any members.contains

private def observeValue (modulus : Option Nat) (term : Expr) : Expr :=
  match modulus with
  | some m => mkApp2 (mkConst `Nat.mod) term (mkNatLit m)
  | none => term

private def proveNatDivides (divisor modulus : Expr) : MetaM Expr :=
  mkDecideProof =<< mkAppM ``Dvd.dvd #[divisor, modulus]

private def projectGuard (previous : Std.HashMap Expr Simp.Result) (modulus : Nat)
    (recursiveRemainder : Expr → Option (Expr × Nat)) (condition : Expr) : MetaM Simp.Result := do
  unless (condition.find? fun expr => (recursiveRemainder expr).isSome).isSome do
    return { expr := condition }
  let ctx ← Simp.mkContext (config := {
    singlePass := true, dsimp := false, letToHave := false, maxSteps := 256
  })
  let methods : Simp.Methods := {
    pre := fun term => do
      let some (call, divisor) := recursiveRemainder term | return .continue
      let some value := previous[call]? | return .continue
      let m := mkNatLit modulus
      let d := mkNatLit divisor
      let divides ← proveNatDivides d m
      let proof := mkAppN (mkConst ``ResidueTransition.smallerRemainder)
        #[m, d, call, value.expr, divides, ← value.getProof]
      return .done { expr := observeValue (some divisor) value.expr, proof? := some proof }
  }
  let (result, _) ← Simp.main condition ctx (methods := methods)
  return result

private partial def supportsRemainderSampling (members : Array Name) (known : Expr → Bool)
    (products : Bool) (guardAllowed : Expr → Bool) (term : Expr) : Bool :=
  if known term then true
  else if let some (_, a, b) := remainderOperation? products guardAllowed term then
    supportsRemainderSampling members known products guardAllowed a &&
      supportsRemainderSampling members known products guardAllowed b
  else !term.getUsedConstants.any members.contains

-- Project recursive calls through the enabled operations. Other subexpressions can be kept
-- as exact values if they contain no calls to the component.
private partial def projectRemainder (members : Array Name) (previous : Std.HashMap Expr Simp.Result)
    (modulus : Nat) (products : Bool) (guardAllowed : Expr → Bool)
    (rewriteGuard : Expr → MetaM Simp.Result) (term : Expr) : MetaM Simp.Result := do
  if let some value := previous[term]? then return value
  if let some (operator, a, b) := remainderOperation? products guardAllowed term then
    let left ← projectRemainder members previous modulus products guardAllowed rewriteGuard a
    let right ← projectRemainder members previous modulus products guardAllowed rewriteGuard b
    let args := #[a, b, left.expr, right.expr, ← left.getProof, ← right.getProof]
    let divisor := mkNatLit modulus
    match operator with
      | .add => return {
        expr := observeValue (some modulus) (mkNatAdd left.expr right.expr)
        proof? := some (mkAppN (mkConst ``ResidueTransition.addRemainders) (#[divisor] ++ args))
      }
      | .mul => return {
        expr := observeValue (some modulus) (mkNatMul left.expr right.expr)
        proof? := some (mkAppN (mkConst ``ResidueTransition.mulRemainders) (#[divisor] ++ args))
      }
      | .branch condition decision =>
        let nat := mkConst ``Nat
        let ite := mkConst ``ite [1]
        let projected : Simp.Result := {
          expr := mkAppN ite #[nat, condition, decision, left.expr, right.expr]
          proof? := some (mkAppN (mkConst ``ResidueTransition.iteRemainders)
            (#[divisor, condition, decision] ++ args))
        }
        let guard ← rewriteGuard condition
        if guard.expr == condition then return projected
        let newDecision ← synthInstance (mkApp (mkConst ``Decidable) guard.expr)
        let proof := mkAppN (mkConst ``ite_cond_congr [1])
          #[nat, condition, guard.expr, decision, newDecision, left.expr, right.expr, ← guard.getProof]
        return ← projected.mkEqTrans {
          expr := mkAppN ite #[nat, guard.expr, newDecision, left.expr, right.expr], proof? := some proof }
  if term.getUsedConstants.any members.contains then
    throwError "cannot project a recursive call under an unsupported operation"
  return { expr := observeValue (some modulus) term }

private def predecessorRewrites (members : Array Name) (index hypothesis : Expr)
    (rewrites : Std.HashMap Expr Simp.Result) (modulus : Option Nat) :
    MetaM (Std.HashMap Expr Simp.Result) := do
  let mut rewrites := rewrites
  let mut conjunction := hypothesis
  let mut remaining := (← inferType hypothesis).headBeta
  for i in [:members.size] do
    let (type, proof) ← if i + 1 == members.size then
      pure (remaining, conjunction)
    else
      unless remaining.isAppOfArity `And 2 do throwError "expected a joint induction hypothesis"
      let lhs := remaining.appFn!.appArg!
      let rhs := remaining.appArg!
      let proof := mkApp3 (mkConst `And.left) lhs rhs conjunction
      conjunction := mkApp3 (mkConst `And.right) lhs rhs conjunction
      remaining := rhs
      pure (lhs, proof)
    let some (_, lhs, rhs) := type.eq? | throwError "expected a predecessor equality"
    let call := mkApp (mkConst members[i]!) index
    let valid := match modulus with
      | some m => ResidueCases.literalMod? lhs == some (call, m)
      | none => lhs == call
    unless valid do throwError "unexpected predecessor equality for {members[i]!}"
    rewrites := rewrites.insert call { expr := rhs, proof? := proof }
  return rewrites

private def rewriteSuccessorGoal (goal : MVarId) (members : Array Name) (predecessor hypothesis : Expr)
    (cancel : Bool := false) (unfolded : Option (IO.Ref Bool) := none)
    (simplifyGuards : Bool := false) (older : Option (Expr × Expr) := none)
    (twoBase := false) (outputModulus : Option Nat := none) (products := false)
    (guards : RemainderGuards := {}) : MetaM MVarId :=
  goal.withContext do
    let next := mkApp (mkConst `Nat.succ) predecessor
    let previous ← predecessorRewrites members predecessor hypothesis {} outputModulus
    let previous ← match older with
      | some (index, proof) => predecessorRewrites members index proof previous outputModulus
      | none => pure previous
    let recursiveRemainder := recursiveGuardRemainder?
      (if guards.recursive then outputModulus else none) previous.contains
    let guardAllowed :=
      residueGuard members (#[predecessor] ++ (older.map Prod.fst).toArray) guards.period recursiveRemainder
    let mut successors : Std.HashMap Expr Simp.Result := {}
    for name in members do
      let call := mkConst name
      let expansion : Simp.Result ← (do
        if let some (equation, body) ← successorEquation name predecessor then
          return { expr := body, proof? := mkApp (mkConst equation) predecessor }
        if let some (index, _) := older then
          if twoBase then
            if let some (equation, body) ← successorEquation name index (atTwo := true) then
              return { expr := normalizeSuccessorArgument body index, proof? := mkApp (mkConst equation) index }
        throwError "no unique general successor equation for {name}")
      let expansion ← if simplifyGuards && hasOtherRecursiveArgument expansion.expr predecessor members then
        simplifySuccessorGuards expansion older.isSome
      else pure expansion
      if hasOtherRecursiveArgument expansion.expr predecessor members (older.map Prod.fst) then
        throwError "unexpected recursive argument in the successor equation of {name}"
      let expansion ← if let some modulus := outputModulus then do
        let fn := mkLambda `value .default (mkConst `Nat) (observeValue outputModulus (mkBVar 0))
        let congruence ← Simp.mkCongrArg fn expansion
        let rewriteGuard := if guards.recursive then projectGuard previous modulus recursiveRemainder
          else fun expr => pure { expr }
        congruence.mkEqTrans (← projectRemainder members previous modulus products guardAllowed
          rewriteGuard expansion.expr)
      else pure expansion
      successors := successors.insert (mkApp call next) expansion
    let ctx ← Simp.mkContext (config := {
      singlePass := true, dsimp := false, letToHave := false, maxSteps := 1024
      memoize := unfolded.isNone
    })
    let methods : Simp.Methods := {
      pre := fun expr => do
        if let some modulus := outputModulus then
          if let some (call, m) := ResidueCases.literalMod? expr then
            if m == modulus then
              if let some expansion := successors[call]? then return .done expansion
          return .continue
        if cancel then
          if let some operand := selfSubtraction? expr then
            return .done { expr := mkNatLit 0, proof? := some (mkApp (mkConst `Nat.sub_self) operand) }
          if let some expansion := successors[expr]? then return .visit expansion
          return .continue
        return .continue successors[expr]?
      post := fun expr => do
        if outputModulus.isNone then
          if let some replacement := previous[expr]? then return .done replacement
        if let some used := unfolded then
          unless ← used.get do
            if let some expanded ← AffineNormalization.expandHelper? expr then
              let proof := mkExpectedPropHint
                (mkApp2 (mkConst `Eq.refl [1]) (mkConst `Nat) expanded) (mkNatEq expr expanded)
              used.set true
              return .done { expr := expanded, proof? := some proof }
        return .done { expr }
    }
    let target ← instantiateMVars (← goal.getType)
    let (rewritten, _) ← Simp.main target ctx (methods := methods)
    applySimpResultToTarget goal target rewritten

private def rewriteSuccessor (branch : InductionSubgoal) (members : Array Name)
    (cancel : Bool := false) (unfolded : Option (IO.Ref Bool) := none)
    (simplifyGuards : Bool := false) (outputModulus : Option Nat := none)
    (products := false) (guards : RemainderGuards := {}) : MetaM MVarId := do
  let #[predecessor, hypothesis] := branch.fields
    | throwError "expected the Nat successor induction hypothesis"
  rewriteSuccessorGoal branch.mvarId members predecessor hypothesis cancel unfolded simplifyGuards
    (outputModulus := outputModulus) (products := products) (guards := guards)

private def tryNarrowSuccessor (branch : InductionSubgoal) (members : Array Name) :
    TacticM (Bool × Nat × Nat) := do
  let checkpoint ← Tactic.saveState
  let rewriteEnd ← IO.mkRef (none : Option Nat)
  let start ← IO.getNumHeartbeats
  let closed ← tryCatchRuntimeEx
    (boundedAttempt 150000 do
      setGoals [← rewriteSuccessor branch members]
      rewriteEnd.set (some (← IO.getNumHeartbeats))
      normalizeSuccessor branch
      return (← getUnsolvedGoals).isEmpty)
    (fun e => if e.isMaxRecDepth then pure none else throw e)
  let stop ← IO.getNumHeartbeats
  let split := (← rewriteEnd.get).getD stop
  unless closed == some true do checkpoint.restore (restoreInfo := true)
  return (closed == some true, split - start, stop - split)

/-- Return true when the intervening attempt proved the original goal. -/
private def finishSuccessor (branch : InductionSubgoal) (members : Array Name) (cleanup : Syntax)
    (narrow : Bool) (work : Option (IO.Ref ScheduleWork)) (onStall : TacticM Bool) : TacticM Bool := do
  let record state n := { state with successor := state.successor + n : ScheduleWork }
  let (closed, narrowRewrite, narrowDischarge) ← if narrow then
    measureStage work record (tryNarrowSuccessor branch members)
  else pure (false, 0, 0)
  if closed then
    logInfo m!"atp_joint_successor_work: narrow {narrowRewrite} {narrowDischarge} 0 0"
    return false
  if narrow && (← onStall) then
    logInfo m!"atp_joint_successor_work: deferred {narrowRewrite} {narrowDischarge} 0 0"
    return true
  measureStage work record do
    let start ← IO.getNumHeartbeats
    simplifyBranch branch.mvarId cleanup
    let split ← IO.getNumHeartbeats
    normalizeSuccessor branch
    finishArithmetic
    let stop ← IO.getNumHeartbeats
    let route := if narrow then "fallback" else "broad"
    logInfo m!"atp_joint_successor_work: {route} {narrowRewrite} {narrowDischarge} {split - start} {stop - split}"
  return false

private def tryBundle (goal : MVarId) (focus : FVarId) (members : Array Name)
    (conjuncts : Array Expr) (mode : JointMode) (work : Option (IO.Ref ScheduleWork) := none)
    (onStall : TacticM Bool := pure false) :
    TacticM Bool := do
  let (witness, branches, cleanup) ←
    measureStage work (fun state n => { state with setup := n }) (setupBundle focus members conjuncts)
  let branches := match mode with
    | .affine _ | .mixed | .exactReuse | .normalize | .narrow | .adaptive | .symbolic => branches.reverse
    | _ => branches
  let arithmetic := match mode with
    | .shared => false
    | _ => true
  for branch in branches do
    if ← branch.mvarId.isAssigned then continue
    let base := branch.fields.isEmpty
    let originalClosed ← match mode, base with
    | .normalize, false => finishSuccessor branch members cleanup false work onStall
    | .narrow, false => finishSuccessor branch members cleanup true work onStall
    | _, _ => do
      measureStage work (fun state n => if base then { state with base := n }
        else { state with successor := n }) do
        simplifyBranch branch.mvarId cleanup
        if arithmetic then finishArithmetic
      pure false
    if originalClosed then return true
    unless (← getUnsolvedGoals).isEmpty do return false
  goal.assign (← mkAppM `And.left #[witness])
  return true

private structure BundleChoice where
  label : String
  conjuncts : Array Expr
  deriving Inhabited

private def adaptiveChoices (target rhs : Expr) (focus : FVarId) (members : Array Name) :
    TacticM (Array BundleChoice) := do
  let fit ← fitAffine members focus rhs true
  let targetForm ← (linearSyntax focus rhs).run
  let forms : Array (String × CompanionForm) :=
    #[("exact", .exactReuse), ("standalone", .standalone), ("relative", .relative)]
  let mut choices : Array BundleChoice := #[]
  for (label, form) in forms do
    let shape := if form == .standalone then none else targetForm
    let (hypotheses, _) ← buildAffine members focus rhs fit shape form
    let conjuncts := #[target] ++ hypotheses
    unless choices.any (fun previous => previous.conjuncts == conjuncts) do
      choices := choices.push { label, conjuncts }
  logInfo "atp_joint_affine_work: proposed"
  return choices

private structure Probe where
  saved : Tactic.SavedState
  witness : Expr
  base : MVarId
  cleanup : Syntax
  pendingGoals : Nat
  residualNodes : Nat
  choice : BundleChoice

private structure ProbeWork where
  distinct : Nat
  completed : Nat
  selected : String

private def prepareProbe (focus : FVarId) (members : Array Name) (choice : BundleChoice) :
    TacticM Probe := do
  let (witness, branches, cleanup) ← setupBundle focus members choice.conjuncts
  let #[base, step] := branches | throwError "expected two Nat induction branches"
  simplifyBranch step.mvarId cleanup
  let goals ← getUnsolvedGoals
  let mut nodes := 0
  for goal in goals do
    let type ← instantiateMVars (← goal.getType)
    nodes := nodes + type.sizeWithoutSharing
  return {
    saved := ← Tactic.saveState
    witness
    base := base.mvarId
    cleanup
    pendingGoals := goals.length
    residualNodes := nodes
    choice
  }

private def finishProbe (goal : MVarId) (probe : Probe) : TacticM Bool := do
  probe.saved.restore (restoreInfo := true)
  finishArithmetic
  unless (← getUnsolvedGoals).isEmpty do return false
  unless ← probe.base.isAssigned do
    simplifyBranch probe.base probe.cleanup
    finishArithmetic
    unless (← getUnsolvedGoals).isEmpty do return false
  goal.assign (← mkAppM `And.left #[probe.witness])
  return true

private def tryAdaptive (goal : MVarId) (focus : FVarId) (members : Array Name)
    (choices : Array BundleChoice) : TacticM (Bool × ProbeWork) := do
  if choices.size == 1 then
    let closed ← tryBundle goal focus members choices[0]!.conjuncts .exactReuse
    return (closed, { distinct := 1, completed := 0, selected := choices[0]!.label })
  let checkpoint ← Tactic.saveState
  let mut best : Option Probe := none
  let mut completed : Nat := 0
  for choice in choices do
    checkpoint.restore (restoreInfo := true)
    if let some current ← boundedAttempt 150000 (prepareProbe focus members choice) then
      completed := completed + 1
      if best.all (fun previous =>
          current.pendingGoals < previous.pendingGoals ||
          (current.pendingGoals == previous.pendingGoals &&
            current.residualNodes < previous.residualNodes)) then
        best := some current
  if let some selected := best then
    let closed := (← observing? (finishProbe goal selected)).getD false
    return (closed, { distinct := choices.size, completed, selected := selected.choice.label })
  checkpoint.restore (restoreInfo := true)
  let closed := (← observing? (tryBundle goal focus members choices[0]!.conjuncts .exactReuse)).getD false
  return (closed, { distinct := choices.size, completed := 0, selected := "fallback" })

private structure SymbolicCost where
  calls : Nat := 0
  nodes : Nat := 0
  deriving Inhabited

private def SymbolicCost.add (a b : SymbolicCost) : SymbolicCost :=
  { calls := a.calls + b.calls, nodes := a.nodes + b.nodes }

/-- Count residual component calls and arithmetic-shaped nodes, ignoring Nat instance arguments. -/
private partial def expressionCost (members : Array Name) (expr : Expr) : SymbolicCost :=
  match_expr expr with
  | Nat.add a b => combine a b
  | Nat.sub a b => combine a b
  | Nat.mul a b => combine a b
  | HAdd.hAdd _ _ _ _ a b => combine a b
  | HSub.hSub _ _ _ _ a b => combine a b
  | HMul.hMul _ _ _ _ a b => combine a b
  | OfNat.ofNat _ _ _ => { nodes := 1 }
  | _ =>
    match expr with
    | .mdata _ value => expressionCost members value
    | .app .. =>
      expr.withApp fun head args =>
        let root := { nodes := 1, calls := if args.size == 1 && head.isConst &&
          members.contains head.constName! then 1 else 0 : SymbolicCost }
        args.foldl (fun cost arg => cost.add (expressionCost members arg)) root
    | _ => { nodes := expr.sizeWithoutSharing }
where
  combine lhs rhs :=
    ({ nodes := 1 } : SymbolicCost).add
      ((expressionCost members lhs).add (expressionCost members rhs))

private def symbolicScore (focus : FVarId) (members : Array Name) (bodies : Array Expr)
    (choice : BundleChoice) : Option SymbolicCost := do
  let parameter := mkFVar focus
  let mut values := #[]
  let mut targets := #[]
  for i in [:members.size] do
    let (_, lhs, rhs) ← choice.conjuncts[i]!.eq?
    let call := mkApp (mkConst members[i]!) parameter
    if lhs == call then
      values := values.push rhs
      targets := targets.push (bodies[i]!, rhs)
    else
      let #[_, _, _, _, function, offset] := lhs.getAppArgs | none
      guard (function == call && lhs == mkNatAdd function offset)
      values := values.push (mkNatSub rhs offset)
      targets := targets.push (mkNatAdd bodies[i]! offset, rhs)
  let mut score : SymbolicCost := {}
  for (body, rhs) in targets do
    let lhs := body.replace fun expr => do
      let .app (.const name _) arg := expr | none
      guard (arg == parameter)
      let index ← members.idxOf? name
      values[index]?
    let rhs := rhs.replaceFVarId focus (mkApp (mkConst `Nat.succ) parameter)
    unless lhs == rhs do
      score := score.add ((expressionCost members lhs).add (expressionCost members rhs))
  return score

private def trySymbolic (goal : MVarId) (focus : FVarId) (members : Array Name)
    (choices : Array BundleChoice) : TacticM (Bool × ProbeWork) := do
  let mut selected := choices[0]!
  let mut label := selected.label
  let mut completed : Nat := 0
  if choices.size > 1 then
    let sourceBodies ← members.mapM fun name =>
      return (← successorEquation name (mkFVar focus)).map Prod.snd
    let mut best : Option SymbolicCost := none
    if sourceBodies.all Option.isSome then
      let bodies := sourceBodies.filterMap id
      for choice in choices do
        if let some score := symbolicScore focus members bodies choice then
          completed := completed + 1
          if best.all (fun previous =>
            score.calls < previous.calls || (score.calls == previous.calls && score.nodes < previous.nodes)) then
            best := some score
            selected := choice
    label := if completed == 0 then "fallback" else selected.label
  let closed := (← observing? (tryBundle goal focus members selected.conjuncts .exactReuse)).getD false
  return (closed, { distinct := choices.size, completed, selected := label })

private structure JointGoal where
  goal : MVarId
  target : Expr
  rhs : Expr
  focus : FVarId
  members : Array Name
  outputModulus : Option Nat := none

private def findJointGoal (twoBase := false) (allowRemainder := false) : TacticM JointGoal := do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) := target.eq? | throwError "expected a unary Nat equality goal"
  let (call, outputModulus) := if allowRemainder then
    match ResidueCases.literalMod? lhs with
    | some (call, m) => if m > 0 then (call, some m) else (lhs, none)
    | none => (lhs, none)
  else (lhs, none)
  let .app (.const head _) (.fvar focus) := call | throwError "expected a direct call on a local variable"
  unless ← isUnaryNatRecursion head do
    throwError "expected a unary recursive function on Nat"
  let some members ← component head twoBase | throwError "joint call graph exceeded its bound"
  if members.size < 2 || members.any (fun name => rhs.getUsedConstants.contains name) then
    throwError "no supported joint induction motive"
  return { goal, target, rhs, focus, members, outputModulus }

private def proveJointGoal (mode : JointMode) (candidate : JointGoal)
    (scheduleWork : Option (IO.Ref ScheduleWork) := none)
    (onStall : TacticM Bool := pure false) : TacticM Unit := do
  let { goal, target, rhs, focus, members, outputModulus := _ } := candidate
  let goals ← getUnsolvedGoals
  let choices : Array BundleChoice ←
    measureStage scheduleWork (fun state n => { state with motive := n }) do
      match mode with
      | .adaptive | .symbolic => adaptiveChoices target rhs focus members
      | _ => do
        let conjuncts := #[target] ++ (← companionEquations mode members focus rhs)
        pure #[{ label := "fixed", conjuncts }]
  let saved ← Tactic.saveState
  let (closed, work) := (← observing? (do
    if let .adaptive := mode then
      let (closed, work) ← tryAdaptive goal focus members choices
      return (closed, some work)
    if let .symbolic := mode then
      let (closed, work) ← trySymbolic goal focus members choices
      return (closed, some work)
    return (← tryBundle goal focus members choices[0]!.conjuncts mode scheduleWork onStall, none))).getD (false, none)
  unless closed do saved.restore
  if let some work := work then
    if let .symbolic := mode then
      logInfo m!"atp_joint_symbolic_work: {work.distinct} {work.completed} {work.selected}"
    else
      logInfo m!"atp_joint_probe_work: {work.distinct} {work.completed} {work.selected}"
  if closed then
    if let some stats := scheduleWork then
      let stats ← stats.get
      if stats.ordinaryClosed || stats.root == some true then return
    logInfo m!"atp_joint_work: {members.size} 1"
    setGoals (goals.drop 1)
  else
    logInfo m!"atp_joint_work: {members.size} 0"
    throwError "the proposed joint induction motive failed"

private def tryOrdinary : TacticM Bool := do
  return (← observing? (evalTactic (← `(tactic| induct_auto_split)))).isSome

private def periodicModulus? (candidate : JointGoal) : Option Nat := do
  let remainder ← candidate.rhs.find? fun expr =>
    (ResidueCases.literalMod? expr).any fun (arg, modulus) =>
      arg == mkFVar candidate.focus && 2 ≤ modulus && modulus ≤ 8
  return (← ResidueCases.literalMod? remainder).2

private def directPeriodicSamples (candidate : JointGoal) (period : Nat) :
    MetaM (Array (Array Nat)) := do
  let mut columns := #[]
  for i in [:candidate.members.size] do
    let fn := mkConst candidate.members[i]!
    let mut values := #[]
    for n in [:2 * period] do
      let input := mkNatLit n
      let some value ← numericSample (mkApp fn input)
        | throwError "a periodic sample did not reduce"
      if n < period then
        values := values.push value
      else unless value == values[n - period]! do
        throwError "a sample contradicts the proposed period"
      if i == 0 then
        unless (← numericSample (candidate.rhs.replaceFVarId candidate.focus input)) == some value do
          throwError "a periodic sample contradicts the target"
    if i != 0 then
      columns := columns.push values
  return columns

private def isOneRowOlder (term current : Expr) : Bool :=
  match_expr term with
  | Nat.pred arg => arg == current
  | Nat.sub arg offset => arg == current && ResidueCases.literalNat? offset == some 1
  | HSub.hSub _ _ _ _ arg offset =>
    arg == current && term == mkNatSub arg offset && ResidueCases.literalNat? offset == some 1
  | _ => false

-- Calls outside the available rows keep the direct sampler for that member.
private structure PeriodicSampleStep where
  body : Expr
  offset : Nat

private def periodicSampleStep (name : Name) (focus : Expr) (history twoBase : Bool) :
    MetaM (Option PeriodicSampleStep) := do
  if let some (_, rhs) ← successorEquation name focus then
    return some { body := rhs, offset := 1 }
  if history && twoBase then
    if let some (_, rhs) ← successorEquation name focus (atTwo := true) then
      return some { body := normalizeSuccessorArgument rhs focus, offset := 2 }
  return none

private def periodicCallSlot? (members : Array Name) (focus : Expr) (offset : Nat)
    (history : Bool) (term : Expr) : Option Nat := do
  let .app (.const member levels) arg := term | none
  let i ← members.idxOf? member
  let current := if offset == 2 then mkApp (mkConst ``Nat.succ) focus else focus
  if arg == current && levels.isEmpty then return i
  guard (history && (if offset == 2 then arg == focus else isOneRowOlder arg focus))
  return members.size + i

-- Include every positive literal divisor read from a sampled recursive row in a guard.
private def liftGuardModuli (candidate : JointGoal) (modulus : Nat) (history twoBase : Bool) :
    MetaM Nat := do
  let focus := mkFVar candidate.focus
  let tracked ← IO.mkRef modulus
  for name in candidate.members do
    let some step ← periodicSampleStep name focus history twoBase | continue
    step.body.forEach fun term => do
      let some (condition, _, _, _) := natConditional? term | return
      condition.forEach fun term => do
        let some (call, divisor) := ResidueCases.literalMod? term | return
        if divisor > 0 && (periodicCallSlot? candidate.members focus step.offset history call).isSome then
          tracked.modify (·.lcm divisor)
  tracked.get

private def periodicStepBodies (candidate : JointGoal) (history twoBase products : Bool)
    (guards : RemainderGuards) (tracked : Option Nat) :
    MetaM (Array (Option PeriodicSampleStep)) := do
  let focus := mkFVar candidate.focus
  let fields := candidate.members.map fun _ => (`value, mkConst `Nat)
  let fields := if history then fields ++ fields else fields
  withLocalDeclsDND fields fun values =>
    candidate.members.mapM fun name => do
      let some { body := rhs, offset } ← periodicSampleStep name focus history twoBase | return none
      let current := if offset == 2 then mkApp (mkConst `Nat.succ) focus else focus
      let replacement := fun (expr : Expr) =>
        (periodicCallSlot? candidate.members focus offset history expr).map fun i => values[i]!
      let known := fun term => (replacement term).isSome
      let recursiveRemainder := recursiveGuardRemainder?
        (if guards.recursive then tracked else none) known
      let guardAllowed := residueGuard candidate.members #[current, focus] guards.period recursiveRemainder
      if tracked.isSome &&
          !supportsRemainderSampling candidate.members known products guardAllowed rhs then
        return none
      let body := rhs.replace replacement
      if body.getUsedConstants.any candidate.members.contains then return none
      return some { body := (observeValue tracked body).abstract (#[focus] ++ values), offset }

private def forwardPeriodicSamples (candidate : JointGoal) (period : Nat)
    (counts : IO.Ref (Nat × Nat)) (history twoBase products : Bool) (guards : RemainderGuards)
    (tracked : Option Nat) :
    MetaM (Array (Array Nat)) := do
  let bodies ← periodicStepBodies candidate history twoBase products guards tracked
  let lifted := tracked != candidate.outputModulus
  let mut columns := Array.replicate candidate.members.size #[]
  let mut previous : Array Expr := #[]
  let mut older : Array Expr := #[]
  for n in [:2 * period] do
    let input := mkNatLit n
    let arguments := #[mkNatLit (n - 1)] ++ previous
    -- The predecessor's predecessor at input one is also zero.
    let arguments := if history then arguments ++ (if n == 1 then previous else older) else arguments
    let mut row := #[]
    for i in [:candidate.members.size] do
      let stepped ← (do
        let some step := bodies[i]! | return none
        if n < step.offset then return none
        let args := if step.offset == 2 then arguments.set! 0 (mkNatLit (n - 2)) else arguments
        numericSample (step.body.instantiateRev args))
      if n != 0 then
        counts.modify fun (steps, fallback) =>
          if stepped.isSome then (steps + 1, fallback) else (steps, fallback + 1)
      let some value ← (match stepped with
        | some value => pure (some value)
        | none => numericSample (observeValue tracked (mkApp (mkConst candidate.members[i]!) input)))
        | throwError "a periodic sample did not reduce"
      row := row.push (mkNatLit value)
      if n < period then
        columns := columns.modify i (·.push value)
      else unless value == columns[i]![n - period]! do
        throwError "a sample contradicts the proposed period"
      if i == 0 then
        let projected := if lifted then value % candidate.outputModulus.getD 0 else value
        unless (← numericSample (candidate.rhs.replaceFVarId candidate.focus input)) == some projected do
          throwError "a periodic sample contradicts the target"
    older := previous
    previous := row
  return if lifted then columns else columns.extract 1 columns.size

private def periodicEquations (candidate : JointGoal) (period : Nat)
    (columns : Array (Array Nat)) (usePacked : Bool) (tracked : Option Nat) : Array Expr × Option Expr := Id.run do
  let focus := mkFVar candidate.focus
  let remainder := mkApp2 (mkConst `Nat.mod) focus (mkNatLit period)
  let packed := if usePacked then some (ResidueTransition.packStates columns period) else none
  let lifted := tracked != candidate.outputModulus
  let mut conjuncts := if lifted then #[] else #[candidate.target]
  for i in [:columns.size] do
    let table := match packed.bind (fun states => ResidueTransition.packedValue? states remainder i) with
      | some value => value
      | none => mkApp2 (mkConst ``ResidueCases.lookup) (toExpr columns[i]!.toList) remainder
    let member := candidate.members[if lifted then i else i + 1]!
    let call := mkApp (mkConst member) focus
    conjuncts := conjuncts.push (mkNatEq (observeValue tracked call) table)
  return (conjuncts, packed)

private inductive PeriodicRepair where
  | none
  | zero
  | guards
  | history
  | historyTable
  | twoBase
  | remainder
  | polynomial
  | conditional
  | recursiveGuard
  | liftedModulus
  deriving BEq

private def PeriodicRepair.usesHistory : PeriodicRepair → Bool
  | .history | .historyTable | .twoBase | .remainder | .polynomial | .conditional | .recursiveGuard
  | .liftedModulus => true
  | _ => false

private def PeriodicRepair.usesTwoBase : PeriodicRepair → Bool
  | .twoBase | .remainder | .polynomial | .conditional | .recursiveGuard | .liftedModulus => true
  | _ => false

private def PeriodicRepair.usesProducts (repair : PeriodicRepair) : Bool :=
  repair == .polynomial || repair == .conditional || repair == .recursiveGuard || repair == .liftedModulus

private def PeriodicRepair.remainderGuards (repair : PeriodicRepair) (period : Nat) : RemainderGuards :=
  match repair with
  | .conditional => { period := some period }
  | .recursiveGuard | .liftedModulus => { period := some period, recursive := true }
  | _ => {}

private inductive PeriodicProof where
  | residue
  | table
  | packed
  | packedLet
  | packedForward (repair : PeriodicRepair)

private def PeriodicProof.repair : PeriodicProof → PeriodicRepair
  | .packedForward repair => repair
  | _ => .none

private def closePeriodicBase (goal : MVarId) (members : Array Name)
    (repair : PeriodicRepair) (atOne := false) : MetaM String := goal.withContext do
  if repair == .none then
    ResidueCases.closeEqualities goal
    return "rfl"
  if (← observing? (ResidueCases.closeEqualities goal)).isSome then return "rfl"
  let mut rules : SimpTheorems := {}
  for member in members do
    let some equations ← getEqnsFor? member | continue
    for equation in equations do
      let some (_, lhs, _) := (← getConstInfo equation).type.eq? | continue
      if lhs.isAppOfArity member 1 then
        let index ← (evalNat lhs.appArg!).run
        if index == some 0 || (repair.usesTwoBase && atOne && index == some 1) then
          rules ← rules.addConst equation
    if atOne then
      if let some (equation, _) ← successorEquation member (mkNatLit 0) then
        rules ← rules.addConst equation
  if atOne then
    for lemma in #[``eq_self, ``ite_true, ``ite_false, ``true_and, ``and_true] do
      rules ← rules.addConst lemma
  let ctx ← Simp.mkContext
    (config := { singlePass := !atOne, dsimp := false, letToHave := false, maxSteps := 256 })
    (simpTheorems := #[rules])
  if let (some residual, _) ← simpTarget goal ctx then
    ResidueCases.closeEqualities residual
  return "equations"

-- Introduce the binder after proof construction so checking the rows still uses
-- the literal states. The exported proof keeps the binder and its references.
private def sharePackedStates (proof states : Expr) : MetaM Expr := do
  let type ← inferType states
  withLetDecl `periodicStates type states fun shared => do
    let body := proof.replace fun term => if term == states then some shared else none
    mkLetFVars #[shared] body

private def needsHistory (candidate : JointGoal) (twoBase : Bool) : MetaM Bool := do
  let current := mkFVar candidate.focus
  let hasLag := fun (body : Expr) => (body.find? fun expr => match expr with
    | .app (.const member _) arg => candidate.members.contains member && isOneRowOlder arg current
    | _ => false).isSome
  for member in candidate.members do
    if let some (_, body) ← successorEquation member current then
      if hasLag body then
        let simplified ← simplifySuccessorGuards { expr := body }
        if hasLag simplified.expr then return true
    else if twoBase && (← successorEquation member current (atTwo := true)).isSome then
      return true
  return false

private def projectPeriodicConclusion (candidate : JointGoal) (proof : Expr)
    (period : Nat) (tracked : Option Nat) : MetaM Expr := candidate.goal.withContext do
  if tracked == candidate.outputModulus then return proof
  let some m := candidate.outputModulus | throwError "missing requested modulus"
  let some modulus := tracked | throwError "missing tracked modulus"
  -- The induction proof can share a table by let binding. Keep the projection
  -- on the concrete table so elaboration can reduce its finite checks.
  let some (_, observed, table) := (← whnf (← inferType proof)).eq?
    | throwError "expected a root equality"
  let some (call, _) := ResidueCases.literalMod? observed | throwError "expected a root remainder"
  let (d, k) := (mkNatLit m, mkNatLit modulus)
  let divides ← proveNatDivides d k
  let projected := mkAppN (mkConst ``ResidueTransition.smallerRemainder)
    #[k, d, call, table, divides, proof]
  let equality ← mkFreshExprSyntheticOpaqueMVar
    (mkNatEq (observeValue (some m) table) candidate.rhs)
  let focus := mkFVar candidate.focus
  let checkWork ← IO.mkRef ({} : ResidueTransition.CheckWork)
  unless ← ResidueTransition.closeSuccessor equality.mvarId! focus period checkWork do
    ResidueCases.closeSuccessor equality.mvarId! focus period
  mkEqTrans projected equality

private def provePeriodicHistory (candidate : JointGoal) (conjuncts : Array Expr)
    (states : Expr) (period : Nat) (work : IO.Ref ScheduleWork)
    (checkWork : IO.Ref ResidueTransition.CheckWork) (repair : PeriodicRepair)
    (tracked : Option Nat) : MetaM Unit :=
  candidate.goal.withContext do
    let focus := mkFVar candidate.focus
    let bundle := conjuncts.pop.toList.foldr (fun p q => mkApp2 (mkConst `And) p q) conjuncts.back!
    let motive ← mkLambdaFVars #[focus] bundle
    let zero ← mkFreshExprSyntheticOpaqueMVar (motive.beta #[mkNatLit 0])
    let one ← mkFreshExprSyntheticOpaqueMVar (motive.beta #[mkApp (mkConst `Nat.succ) (mkNatLit 0)])
    work.modify (fun state => { state with periodicBase := "miss" })
    let zeroProof ← closePeriodicBase zero.mvarId! candidate.members repair
    let oneProof ← closePeriodicBase one.mvarId! candidate.members repair (atOne := true)
    let baseProof := if zeroProof == "equations" || oneProof == "equations" then "equations" else "rfl"
    work.modify (fun state => { state with periodicBase := baseProof, periodicSuccessor := "miss" })
    let step ← withLocalDeclD `older (mkConst `Nat) fun older => do
      let current := mkApp (mkConst `Nat.succ) older
      let next := mkApp (mkConst `Nat.succ) current
      withLocalDeclD `olderIH (motive.beta #[older]) fun olderIH =>
        withLocalDeclD `currentIH (motive.beta #[current]) fun currentIH => do
          let goal ← mkFreshExprSyntheticOpaqueMVar (motive.beta #[next])
          let rewritten ← rewriteSuccessorGoal goal.mvarId! candidate.members current currentIH
            (simplifyGuards := true) (older := some (older, olderIH))
            (twoBase := repair.usesTwoBase) (outputModulus := tracked)
            (products := repair.usesProducts) (guards := repair.remainderGuards period)
          work.modify (fun state => { state with periodicSuccessor := "rewritten" })
          let shared ← if repair != .history then do
            work.modify (fun state => { state with periodicProof := "history_table" })
            ResidueTransition.closeHistorySuccessor rewritten older period states checkWork
          else pure false
          unless shared do
            work.modify (fun state => { state with periodicProof := "history" })
            ResidueCases.closeSuccessor rewritten older period (twoSteps := true)
          mkLambdaFVars #[older, olderIH, currentIH] (← instantiateMVars goal)
    let proof := mkApp5 (mkConst ``ResidueCases.twoRowInduction) motive zero one step focus
    let proof ← mkAppM `And.left #[proof]
    let proof ← sharePackedStates (← instantiateMVars proof) states
    let proof ← projectPeriodicConclusion candidate proof period tracked
    candidate.goal.assign proof

private def tryPeriodic (candidate : JointGoal) (work : IO.Ref ScheduleWork)
    (method : PeriodicProof) : TacticM Bool := do
  let some period := periodicModulus? candidate | return false
  work.modify (fun state => { state with periodicModulus := period })
  let original ← Tactic.saveState
  let checkWork ← IO.mkRef ({} : ResidueTransition.CheckWork)
  let counts ← IO.mkRef (0, 0)
  let result ← measureStage (some work) (fun state n => { state with periodicRaw := n }) do
    tryCatchRuntimeEx (boundedAttempt 200000 do
      let repair := method.repair
      let (columns, history, tracked) ←
          measureStage (some work) (fun state n => { state with periodicSamplingRaw := n }) do
        let twoBase := repair.usesTwoBase
        let history ← if repair.usesHistory then needsHistory candidate twoBase else pure false
        let tracked ← if repair == .liftedModulus then do
          let some m := candidate.outputModulus | pure none
          let modulus ← liftGuardModuli candidate m history twoBase
          if modulus != m then
            work.modify (fun state => { state with periodicLift := some (m, modulus) })
          pure (some modulus)
        else pure candidate.outputModulus
        let columns ← match method with
          | .packedForward _ =>
            forwardPeriodicSamples candidate period counts history twoBase repair.usesProducts
              (repair.remainderGuards period) tracked
          | _ => directPeriodicSamples candidate period
        return (columns, history, tracked)
      let usePacked := method matches .packed | .packedLet | .packedForward _
      let (conjuncts, packed) := periodicEquations candidate period columns usePacked tracked
      work.modify (fun state => { state with periodicFit := true })
      let goals ← getUnsolvedGoals
      if history then
        let some states := packed | throwError "missing packed periodic states"
        provePeriodicHistory candidate conjuncts states period work checkWork repair tracked
        setGoals (goals.drop 1)
        return
      let (witness, #[base, step], _) ← setupBundle candidate.focus candidate.members conjuncts
        | throwError "expected two Nat induction branches"
      let #[predecessor, _] := step.fields | throwError "missing Nat induction hypothesis"
      work.modify (fun state => { state with periodicBase := "miss" })
      let baseProof ← closePeriodicBase base.mvarId candidate.members repair
      work.modify (fun state => { state with periodicBase := baseProof, periodicSuccessor := "miss" })
      let successor ← rewriteSuccessor step candidate.members
        (simplifyGuards := repair == .guards || repair.usesHistory)
        (outputModulus := tracked)
        (products := repair.usesProducts) (guards := repair.remainderGuards period)
      work.modify (fun state => { state with periodicSuccessor := "rewritten" })
      let shared ← match method with
        | .table =>
          work.modify (fun state => { state with periodicProof := "table" })
          ResidueTransition.closeSuccessor successor predecessor period checkWork
        | .packed | .packedLet | .packedForward _ =>
          work.modify (fun state => { state with periodicProof := "packed" })
          let some states := packed | throwError "missing packed periodic states"
          ResidueTransition.closePackedSuccessor successor predecessor period states checkWork
        | .residue => pure false
      unless shared do
        work.modify (fun state => { state with periodicProof := "residue" })
        ResidueCases.closeSuccessor successor predecessor period
      let proof ← mkAppM `And.left #[witness]
      let proof ← match method, packed with
        | .packedLet, some states | .packedForward _, some states =>
          sharePackedStates (← instantiateMVars proof) states
        | _, _ => pure proof
      let proof ← projectPeriodicConclusion candidate proof period tracked
      candidate.goal.assign proof
      setGoals (goals.drop 1))
      (fun e => if e.isMaxRecDepth then pure none else throw e)
  let check ← checkWork.get
  let (steps, fallback) ← counts.get
  work.modify fun state =>
    { state with
      periodicCheck := check
      periodicSteps := steps
      periodicFallback := fallback }
  if result.isSome then
    work.modify (fun state => { state with periodicClosed := true })
    return true
  original.restore (restoreInfo := true)
  return false

private def solve (mode : JointMode) : TacticM Unit := withMainContext do
  if ← tryOrdinary then return
  proveJointGoal mode (← findJointGoal)

private def scheduledGoal (work : IO.Ref ScheduleWork) (twoBase := false)
    (allowRemainder := false) : TacticM JointGoal :=
  measureStage (some work) (fun state n => { state with gate := n }) do
    let candidate ← findJointGoal twoBase allowRemainder
    work.modify (fun state => { state with members := candidate.members.size })
    return candidate

/-- Detect direct cancellation of every companion occurrence in the root successor body. -/
private def cancelsCompanions (candidate : JointGoal) : MetaM Bool := do
  let some (_, body) ← successorEquation candidate.members[0]! (mkFVar candidate.focus)
    | return false
  let companions := candidate.members.toList.drop 1
  let before := body.getUsedConstants
  unless companions.any before.contains do return false
  let after := (body.replace fun term => (selfSubtraction? term).map fun _ => mkNatLit 0).getUsedConstants
  return !companions.any after.contains

private def proveRootBase (goal : MVarId) (root : Name) : MetaM Unit := do
  let some equations ← getEqnsFor? root | throwError "expected root equations"
  let some equation ← equations.findM? (fun equation => do
    let some (_, lhs, _) := (← getConstInfo equation).type.eq? | return false
    unless lhs.isAppOfArity root 1 do return false
    return (← (evalNat lhs.appArg!).run) == some 0)
    | throwError "expected a root zero equation"
  let result ← goal.rewrite (← goal.getType) (mkConst equation)
  unless result.mvarIds.isEmpty do throwError "root zero equation introduced new goals"
  (← goal.replaceTargetEq result.eNew result.eqProof).refl

private inductive HelperExpansion where
  | reflection
  | rewrite
  | composed

private def proveRoot (candidate : JointGoal) (helper : Option (HelperExpansion × IO.Ref Bool)) :
    TacticM Bool := do
  let goals ← getUnsolvedGoals
  let root := candidate.members[0]!
  let #[base, step] ← candidate.goal.induction candidate.focus `Nat.rec
    | throwError "expected two Nat induction branches"
  let some (Expr.fvar predecessor) := step.fields[0]? | return false
  let rewriteBudget := helper.bind fun (method, used) => if method matches .rewrite then some used else none
  let reflectBudget := helper.bind fun (method, used) => if method matches .rewrite then none else some used
  let composed := helper.any fun (method, _) => method matches .composed
  let rewritten ← rewriteSuccessor step #[root] (cancel := true) (unfolded := rewriteBudget)
  unless ← AffineNormalization.prove rewritten predecessor reflectBudget composed do return false
  proveRootBase base.mvarId root
  setGoals (goals.drop 1)
  return true

private def tryRoot (candidate : JointGoal) (work : IO.Ref ScheduleWork) (method : Option HelperExpansion) :
    TacticM Bool := do
  let helper ← method.mapM fun method => do
    let used ← IO.mkRef false
    pure (method, used)
  let result ← measureStage (some work) (fun state n => { state with rootRaw := n }) do
    tryCatchRuntimeEx (boundedAttempt 30000 (proveRoot candidate helper))
      (fun e => if e.isMaxRecDepth then pure none else throw e)
  let closed := result == some true
  let helperUnfolded ← match helper with
    | some (_, flag) => flag.get
    | none => pure false
  work.modify (fun state => { state with root := some closed, helperUnfolded })
  return closed

private def scanCancellation (candidate : JointGoal) (work : IO.Ref ScheduleWork) : TacticM Bool := do
  let cancels ← measureStage (some work) (fun state n => { state with cancellationRaw := n })
    (cancelsCompanions candidate)
  work.modify (fun state => { state with cancellation := some cancels })
  return cancels

private def tryOnCancellation (candidate : JointGoal) (original : Tactic.SavedState)
    (work : IO.Ref ScheduleWork) (detour : TacticM Bool) : TacticM Bool := do
  unless ← scanCancellation candidate work do return false
  let joint ← Tactic.saveState
  original.restore (restoreInfo := true)
  if ← detour then return true
  joint.restore (restoreInfo := true)
  return false

private inductive Schedule where
  | ordinaryFirst
  | jointFirst
  | cancellation
  | root
  | rootUnfold
  | rootRewrite
  | rootComposed
  | rootEarly
  | rootPeriodic
  | rootPeriodicTable
  | rootPeriodicPacked
  | rootPeriodicPackedLet
  | rootPeriodicPackedForward
  | rootPeriodicZero
  | rootPeriodicGuards
  | rootPeriodicHistory
  | rootPeriodicHistoryTable
  | rootPeriodicTwoBase
  | rootPeriodicRemainder
  | rootPeriodicPolynomial
  | rootPeriodicConditional
  | rootPeriodicRecursiveGuard
  | rootPeriodicLiftedModulus
  deriving BEq

private def Schedule.usesRoot : Schedule → Bool
  | .root | .rootUnfold | .rootRewrite | .rootComposed | .rootEarly
  | .rootPeriodic | .rootPeriodicTable | .rootPeriodicPacked | .rootPeriodicPackedLet
  | .rootPeriodicPackedForward | .rootPeriodicZero | .rootPeriodicGuards
  | .rootPeriodicHistory | .rootPeriodicHistoryTable | .rootPeriodicTwoBase
  | .rootPeriodicRemainder | .rootPeriodicPolynomial | .rootPeriodicConditional
  | .rootPeriodicRecursiveGuard | .rootPeriodicLiftedModulus => true
  | _ => false

private def Schedule.helperExpansion : Schedule → Option HelperExpansion
  | .rootUnfold => some .reflection
  | .rootRewrite => some .rewrite
  | .rootComposed | .rootEarly | .rootPeriodic | .rootPeriodicTable
  | .rootPeriodicPacked | .rootPeriodicPackedLet | .rootPeriodicPackedForward
  | .rootPeriodicZero | .rootPeriodicGuards | .rootPeriodicHistory
  | .rootPeriodicHistoryTable | .rootPeriodicTwoBase | .rootPeriodicRemainder
  | .rootPeriodicPolynomial | .rootPeriodicConditional | .rootPeriodicRecursiveGuard
  | .rootPeriodicLiftedModulus => some .composed
  | _ => none

private def Schedule.periodicMethod : Schedule → Option PeriodicProof
  | .rootPeriodic => some .residue
  | .rootPeriodicTable => some .table
  | .rootPeriodicPacked => some .packed
  | .rootPeriodicPackedLet => some .packedLet
  | .rootPeriodicPackedForward => some (.packedForward .none)
  | .rootPeriodicZero => some (.packedForward .zero)
  | .rootPeriodicGuards => some (.packedForward .guards)
  | .rootPeriodicHistory => some (.packedForward .history)
  | .rootPeriodicHistoryTable => some (.packedForward .historyTable)
  | .rootPeriodicTwoBase => some (.packedForward .twoBase)
  | .rootPeriodicRemainder => some (.packedForward .remainder)
  | .rootPeriodicPolynomial => some (.packedForward .polynomial)
  | .rootPeriodicConditional => some (.packedForward .conditional)
  | .rootPeriodicRecursiveGuard => some (.packedForward .recursiveGuard)
  | .rootPeriodicLiftedModulus => some (.packedForward .liftedModulus)
  | _ => none

private def Schedule.earlyRoot (schedule : Schedule) : Bool :=
  schedule == .rootEarly || schedule.periodicMethod.isSome

private def runSchedule (schedule : Schedule) (work : IO.Ref ScheduleWork) : TacticM String := do
  let ordinary := measureStage (some work) (fun state n => { state with ordinary := n }) tryOrdinary
  if schedule == .ordinaryFirst then
    if ← ordinary then return "ordinary"
    proveJointGoal .narrow (← scheduledGoal work) (some work)
    return "joint"
  let remainder := schedule == .rootPeriodicRemainder || schedule == .rootPeriodicPolynomial ||
    schedule == .rootPeriodicConditional || schedule == .rootPeriodicRecursiveGuard ||
    schedule == .rootPeriodicLiftedModulus
  let candidate ← observing? (scheduledGoal work
    (twoBase := schedule == .rootPeriodicTwoBase || remainder) (allowRemainder := remainder))
  if let some wrapped := candidate.filter (·.outputModulus.isSome) then
    if let some method := schedule.periodicMethod then
      if ← tryPeriodic wrapped work method then return "periodic"
  else if let some candidate := candidate then
    if schedule.earlyRoot then
      if ← scanCancellation candidate work then
        let original ← Tactic.saveState
        if ← tryRoot candidate work schedule.helperExpansion then return "root"
        original.restore (restoreInfo := true)
      else if let some method := schedule.periodicMethod then
        if ← tryPeriodic candidate work method then return "periodic"
    let onStall ← if !schedule.earlyRoot && (schedule == .cancellation || schedule.usesRoot) then do
      let original ← Tactic.saveState
      let detour := if schedule.usesRoot then tryRoot candidate work schedule.helperExpansion else do
        let closed ← ordinary
        work.modify (fun state => { state with ordinaryClosed := closed })
        pure closed
      pure (tryOnCancellation candidate original work detour)
    else pure (pure false)
    if (← observing? (proveJointGoal .narrow candidate (some work) onStall)).isSome then
      let stats ← work.get
      if stats.root == some true then return "root"
      return if stats.ordinaryClosed then "ordinary_fallback" else "joint"
    if schedule == .cancellation && (← work.get).cancellation == some true then
      throwError "the cancellation schedule exhausted its induction attempts"
  unless ← ordinary do throwError "the joint-first schedule exhausted its induction attempts"
  return if candidate.isSome then "ordinary_fallback" else "ordinary"

private def solveScheduled (schedule : Schedule) : TacticM Unit := withMainContext do
  let work ← IO.mkRef ({} : ScheduleWork)
  try
    let route ← runSchedule schedule work
    work.modify (fun state => { state with route })
  finally
    let stats ← work.get
    logInfo m!"atp_joint_schedule_work: {stats.route} {stats.members} {stats.ordinary} {stats.gate} {stats.motive} {stats.setup} {stats.successor} {stats.base}"
    if schedule == .cancellation || schedule.usesRoot then
      let decision := match stats.cancellation with
        | none => "unreached"
        | some false => "survives"
        | some true => "cancelled"
      logInfo m!"atp_joint_cancellation_work: {decision} {stats.cancellationRaw}"
    if schedule.usesRoot then
      let result := match stats.root with
        | none => "unreached"
        | some false => "miss"
        | some true => "closed"
      logInfo m!"atp_joint_root_work: {result} {stats.rootRaw}"
    if schedule.helperExpansion.isSome then
      let unfolded : Nat := if stats.helperUnfolded then 1 else 0
      logInfo m!"atp_joint_helper_work: {unfolded}"
    if schedule.periodicMethod.isSome then
      let outcome :=
        if stats.periodicClosed then "closed"
        else if stats.periodicFit then "miss"
        else if stats.periodicModulus != 0 then "rejected"
        else "unreached"
      logInfo m!"atp_joint_periodic_work: {outcome} {stats.periodicModulus} {stats.periodicRaw}"
      logInfo m!"atp_joint_periodic_sampling: {stats.periodicSamplingRaw} {stats.periodicSteps} {stats.periodicFallback}"
      logInfo m!"atp_joint_periodic_preparation: {stats.periodicBase} {stats.periodicSuccessor}"
      if let some (requested, tracked) := stats.periodicLift then
        logInfo m!"atp_joint_periodic_lift: {requested} {tracked}"
    if schedule.periodicMethod.isSome && schedule != .rootPeriodic then
      logInfo m!"atp_joint_periodic_proof: {stats.periodicProof}"
      logInfo m!"atp_joint_periodic_check: {stats.periodicCheck.boolean} {stats.periodicCheck.shape}"

/-- Run the frozen induction strategy, then try a bounded joint motive for unary Nat functions. -/
elab "induct_auto_joint" : tactic => solve .shared

/-- Shared joint specification with the same arithmetic cleanup as offset inference. -/
elab "induct_auto_joint_omega" : tactic => solve .sharedArithmetic

/-- Infer one base-compatible offset per companion before attempting joint induction. -/
elab "induct_auto_offsets" : tactic => solve .offsets

/-- Fit companion affine forms and test the generic successor obligations first. -/
elab "induct_auto_affine" : tactic => solve (.affine true)

/-- Fit from zero and one, relying on induction to test the fit. -/
elab "induct_auto_affine_two" : tactic => solve (.affine false)

/-- Preserve an affine target's syntax for companions whose inferred slope matches. -/
elab "induct_auto_mixed" : tactic => solve .mixed

/-- Preserve target syntax only when both affine coefficients match. -/
elab "induct_auto_exact_reuse" : tactic => solve .exactReuse

/-- Try reflective normalization on exact reuse's simplified successor equalities. -/
elab "induct_auto_normalize" : tactic => solve .normalize

/-- Rewrite the successor target with just its equations and predecessor equalities. -/
elab "induct_auto_narrow" : tactic => solveScheduled .ordinaryFirst

/-- Prioritize the joint proof when the target belongs to a supported recursive cycle. -/
elab "induct_auto_joint_first" : tactic => solveScheduled .jointFirst

/-- Try ordinary induction between joint stages when the root cancels all companion calls. -/
elab "induct_auto_cancel" : tactic => solveScheduled .cancellation

/-- Test a bounded proof of the root before resuming the suspended joint attempt. -/
elab "induct_auto_root" : tactic => solveScheduled .root

/-- Permit one affine helper unfolding in the bounded root proof. -/
elab "induct_auto_root_unfold" : tactic => solveScheduled .rootUnfold

/-- Rewrite one affine helper with an explicit equality before root reflection. -/
elab "induct_auto_root_rewrite" : tactic => solveScheduled .rootRewrite

/-- Use constructor-wise conversion proofs in the bounded root reflector. -/
elab "induct_auto_root_composed" : tactic => solveScheduled .rootComposed

/-- Try the bounded constructor-wise root proof before fitting companions that syntactically cancel. -/
elab "induct_auto_root_early" : tactic => solveScheduled .rootEarly

/-- Try a checked small-period invariant when recursive companions survive cancellation. -/
elab "induct_auto_periodic" : tactic => solveScheduled .rootPeriodic

/-- Check periodic successor equations with a shared finite transition theorem. -/
elab "induct_auto_periodic_table" : tactic => solveScheduled .rootPeriodicTable

/-- Check transitions directly between precomputed vectors of companion values. -/
elab "induct_auto_periodic_packed" : tactic => solveScheduled .rootPeriodicPacked

/-- Retain one let-bound copy of the packed states in the completed proof. -/
elab "induct_auto_periodic_packed_let" : tactic => solveScheduled .rootPeriodicPackedLet

/-- Sample each successor from the previous vector when its equations allow it. -/
elab "induct_auto_periodic_packed_forward" : tactic => solveScheduled .rootPeriodicPackedForward

elab "induct_auto_periodic_zero" : tactic => solveScheduled .rootPeriodicZero

elab "induct_auto_periodic_guards" : tactic => solveScheduled .rootPeriodicGuards

elab "induct_auto_periodic_history" : tactic => solveScheduled .rootPeriodicHistory

elab "induct_auto_periodic_history_table" : tactic => solveScheduled .rootPeriodicHistoryTable

elab "induct_auto_periodic_two_base" : tactic => solveScheduled .rootPeriodicTwoBase

elab "induct_auto_periodic_remainder" : tactic => solveScheduled .rootPeriodicRemainder

elab "induct_auto_periodic_polynomial" : tactic => solveScheduled .rootPeriodicPolynomial
elab "induct_auto_periodic_conditional" : tactic => solveScheduled .rootPeriodicConditional
elab "induct_auto_periodic_recursive_guard" : tactic => solveScheduled .rootPeriodicRecursiveGuard
elab "induct_auto_periodic_lifted_modulus" : tactic => solveScheduled .rootPeriodicLiftedModulus

/-- Rank distinct joint motives by their bounded successor simplification residuals. -/
elab "induct_auto_probe" : tactic => solve .adaptive

/-- Select a joint representation from one symbolic successor expansion. -/
elab "induct_auto_symbolic" : tactic => solve .symbolic

end ATPResearch.JointInduction
