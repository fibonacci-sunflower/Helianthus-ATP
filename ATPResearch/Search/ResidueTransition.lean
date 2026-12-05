import ATPResearch.Search.ResidueCases

open Lean Meta

namespace ATPResearch.ResidueTransition

theorem addRemainders (modulus a b left right : Nat)
    (ha : a % modulus = left) (hb : b % modulus = right) :
    (a + b) % modulus = (left + right) % modulus := by
  calc
    (a + b) % modulus = (a % modulus + b % modulus) % modulus := Nat.add_mod a b modulus
    _ = (left + right) % modulus := by rw [ha, hb]

theorem mulRemainders (modulus a b left right : Nat)
    (ha : a % modulus = left) (hb : b % modulus = right) :
    (a * b) % modulus = (left * right) % modulus := by
  calc
    (a * b) % modulus = (a % modulus * (b % modulus)) % modulus := Nat.mul_mod a b modulus
    _ = (left * right) % modulus := by rw [ha, hb]

theorem iteRemainders (modulus : Nat) (condition : Prop) [Decidable condition]
    (a b left right : Nat) (ha : a % modulus = left) (hb : b % modulus = right) :
    (if condition then a else b) % modulus = if condition then left else right := by
  by_cases h : condition
  · simpa only [ite_eq_left h] using ha
  · simpa only [ite_eq_right h] using hb

theorem smallerRemainder (modulus divisor a value : Nat)
    (hd : divisor ∣ modulus) (h : a % modulus = value) : a % divisor = value % divisor :=
  (Nat.mod_mod_of_dvd a hd).symm.trans (congrArg (· % divisor) h)

inductive Equations where
  | eq (left right : Nat)
  | and (left right : Equations)

def Equations.holds : Equations → Prop
  | .eq left right => left = right
  | .and left right => left.holds ∧ right.holds

def Equations.check : Equations → Bool
  | .eq left right => Nat.beq left right
  | .and left right => left.check && right.check

theorem Equations.sound (row : Equations) (checked : row.check = true) : row.holds := by
  induction row with
  | eq left right => exact Nat.eq_of_beq_eq_true checked
  | and left right ihLeft ihRight =>
    have checkedBoth := Bool.and_eq_true_iff.mp checked
    exact ⟨ihLeft checkedBoth.1, ihRight checkedBoth.2⟩

private def checkBelow (test : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => test n && checkBelow test n

private theorem checkBelow_sound {test : Nat → Bool} {bound : Nat}
    (checked : checkBelow test bound = true) :
    ResidueCases.Below (fun r => test r = true) bound := by
  induction bound with
  | zero => exact True.intro
  | succ n ih =>
    have both := Bool.and_eq_true_iff.mp checked
    exact ⟨both.1, ih both.2⟩

def checkRows (modulus : Nat) (row : Nat → Nat → Equations) : Bool :=
  checkBelow (fun r => (row r ((r + 1) % modulus)).check) modulus

theorem checkedTransition (n modulus : Nat) (positive : 0 < modulus)
    (row : Nat → Nat → Equations) (checked : checkRows modulus row = true) :
    (row (n % modulus) (n.succ % modulus)).holds := by
  change (row (n % modulus) ((n + 1) % modulus)).holds
  rw [← Nat.mod_add_mod n modulus 1]
  exact Equations.sound _ (ResidueCases.Below.get (Nat.mod_lt n positive) (checkBelow_sound checked))

structure Values where
  first : Nat
  second : Nat
  third : Nat
  deriving Inhabited, ToExpr

def stateAt (states : List Values) (r : Nat) : Values :=
  states.getD r default

private def checkAdjacent (modulus : Nat) (row : Nat → Nat → Values → Values → Equations)
    (first : Values) (r : Nat) (current : Values) : List Values → Bool
  | [] => (row r ((r + 1) % modulus) current first).check
  | next :: rest =>
    (row r ((r + 1) % modulus) current next).check &&
      checkAdjacent modulus row first (r + 1) next rest

def checkPackedRows (modulus : Nat) (row : Nat → Nat → Values → Values → Equations) :
    List Values → Bool
  | [] => true
  | first :: rest => checkAdjacent modulus row first 0 first rest

private theorem checkAdjacent_sound (modulus : Nat) (row : Nat → Nat → Values → Values → Equations)
    (first current : Values) (rest : List Values) (start index : Nat)
    (checked : checkAdjacent modulus row first start current rest = true)
    (within : index < (current :: rest).length) :
    (row (start + index) ((start + index + 1) % modulus)
      ((current :: rest).getD index default)
      (if index < rest.length then rest.getD index default else first)).check = true := by
  induction rest generalizing current start index with
  | nil =>
    have : index = 0 := Nat.lt_one_iff.mp within
    subst index
    simpa [List.getD, checkAdjacent] using checked
  | cons next rest ih =>
    have both := Bool.and_eq_true_iff.mp checked
    cases index with
    | zero => simpa [List.getD] using both.1
    | succ i =>
      have smaller : i < (next :: rest).length := Nat.lt_of_succ_lt_succ within
      have indexEq : start + i.succ = start + 1 + i := by
        rw [Nat.add_succ, Nat.add_right_comm]
      simpa [List.getD, indexEq] using
        ih next (start + 1) i both.2 smaller

theorem checkedPackedTransition (n modulus : Nat) (positive : 0 < modulus)
    (states : List Values) (size : states.length = modulus)
    (row : Nat → Nat → Values → Values → Equations)
    (checked : checkPackedRows modulus row states = true) :
    (row (n % modulus) (n.succ % modulus) (stateAt states (n % modulus))
      (stateAt states (n.succ % modulus))).holds := by
  let r := n % modulus
  have bounded : r < modulus := Nat.mod_lt n positive
  cases states with
  | nil =>
    have emptyModulus : modulus = 0 := size.symm
    exact (Nat.ne_of_gt positive emptyModulus).elim
  | cons first rest =>
    have bound : r < (first :: rest).length := size.symm ▸ bounded
    have adjacent := checkAdjacent_sound modulus row first first rest 0 r checked bound
    have next : (if r < rest.length then rest.getD r default else first) =
        (first :: rest).getD ((r + 1) % modulus) default := by
      by_cases beforeEnd : r < rest.length
      · have : r + 1 < modulus := by simpa [← size] using Nat.succ_lt_succ beforeEnd
        simp [beforeEnd, Nat.mod_eq_of_lt this, List.getD]
      · have atEnd : r = rest.length :=
          Nat.le_antisymm (Nat.le_of_lt_succ bound) (Nat.le_of_not_gt beforeEnd)
        have : r + 1 = modulus := (congrArg Nat.succ atEnd).trans size
        simp [beforeEnd, this, List.getD]
    rw [Nat.zero_add, next] at adjacent
    have step : n.succ % modulus = (r + 1) % modulus := ResidueCases.succMod n modulus r rfl
    rw [step]
    exact Equations.sound _ adjacent

private def checkTriples (test : Nat → Values → Values → Values → Bool) (start : Nat) :
    List Values → Bool
  | older :: tail =>
    match tail with
    | current :: next :: _ => test start older current next && checkTriples test (start + 1) tail
    | _ => true
  | [] => true

private theorem checkTriples_sound (test : Nat → Values → Values → Values → Bool)
    (states : List Values) (start index : Nat)
    (checked : checkTriples test start states = true) (within : index + 2 < states.length) :
    test (start + index) (states.getD index default) (states.getD (index + 1) default)
      (states.getD (index + 2) default) = true := by
  induction states generalizing start index with
  | nil => simp at within
  | cons older tail ih =>
    cases tail with
    | nil => simp at within
    | cons current tail =>
      cases tail with
      | nil => simp at within; omega
      | cons next rest =>
        have both := Bool.and_eq_true_iff.mp checked
        cases index with
        | zero => simpa [List.getD] using both.1
        | succ i =>
          have smaller : i + 2 < (current :: next :: rest).length := by
            simp only [List.length_cons] at within ⊢
            omega
          have offset : start + i.succ = start + 1 + i := by omega
          change test (start + i.succ) ((older :: current :: next :: rest).getD (i + 1) default)
            ((older :: current :: next :: rest).getD ((i + 1) + 1) default)
            ((older :: current :: next :: rest).getD ((i + 2) + 1) default) = true
          rw [offset, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
          exact ih (start + 1) i both.2 smaller

/-- Check each triple in order, appending the first two states to cover wraparound. -/
def checkHistoryRows (modulus : Nat)
    (row : Nat → Nat → Nat → Values → Values → Values → Equations)
    (states : List Values) : Bool :=
  checkTriples (fun r a b c => (row r ((r + 1) % modulus) ((r + 2) % modulus) a b c).check)
    0 (states ++ states.take 2)

private theorem stateAt_wrapped (states : List Values) (i : Nat) (two : 1 < states.length)
    (within : i < states.length + 2) :
    stateAt (states ++ states.take 2) i = stateAt states (i % states.length) := by
  unfold stateAt List.getD
  by_cases h : i < states.length
  · rw [List.getElem?_append_left h, Nat.mod_eq_of_lt h]
  · have past : states.length ≤ i := by omega
    have small : i - states.length < 2 := by omega
    rw [List.getElem?_append_right past, List.getElem?_take_of_lt small,
      Nat.mod_eq_sub_mod past, Nat.mod_eq_of_lt (by omega : i - states.length < states.length)]

theorem checkedHistoryTransition (n modulus : Nat) (atLeastTwo : 1 < modulus)
    (states : List Values) (size : states.length = modulus)
    (row : Nat → Nat → Nat → Values → Values → Values → Equations)
    (checked : checkHistoryRows modulus row states = true) :
    (row (n % modulus) (n.succ % modulus) (n.succ.succ % modulus) (stateAt states (n % modulus))
      (stateAt states (n.succ % modulus)) (stateAt states (n.succ.succ % modulus))).holds := by
  let r := n % modulus
  have bounded : r < modulus := Nat.mod_lt n (by omega)
  have length : (states ++ states.take 2).length = modulus + 2 := by
    simp [size, Nat.min_eq_left (show 2 ≤ modulus by omega)]
  have verified := checkTriples_sound _ _ 0 r checked (by omega : r + 2 < (states ++ states.take 2).length)
  change (row (0 + r) ((0 + r + 1) % modulus) ((0 + r + 2) % modulus)
    (stateAt (states ++ states.take 2) r) (stateAt (states ++ states.take 2) (r + 1))
    (stateAt (states ++ states.take 2) (r + 2))).check = true at verified
  rw [Nat.zero_add] at verified
  have wrapped (i : Nat) (within : i < modulus + 2) :
      stateAt (states ++ states.take 2) i = stateAt states (i % modulus) := by
    simpa only [size] using stateAt_wrapped states i (by omega) (by omega)
  rw [wrapped r (by omega), wrapped (r + 1) (by omega), wrapped (r + 2) (by omega),
    Nat.mod_eq_of_lt bounded] at verified
  have first : n.succ % modulus = (r + 1) % modulus := ResidueCases.succMod n modulus r rfl
  have second : n.succ.succ % modulus = (r + 2) % modulus := by
    rw [ResidueCases.succMod n.succ modulus _ rfl, first, Nat.mod_add_mod]
  rw [first, second]
  exact Equations.sound _ verified

structure CheckWork where
  shape : Nat := 0
  boolean : Nat := 0

private def measureCheck (work : IO.Ref CheckWork) (record : CheckWork → Nat → CheckWork)
    (action : MetaM Bool) : MetaM Bool := do
  let start ← IO.getNumHeartbeats
  try action finally
    let stop ← IO.getNumHeartbeats
    work.modify (fun state => record state (stop - start))

private def checkBoolean (work : IO.Ref CheckWork) (test : Expr) : MetaM Unit := do
  let checked ← measureCheck work (fun state n => { state with boolean := n })
    (isDefEq test (mkConst `Bool.true))
  unless checked do throwError "a finite transition row does not satisfy the periodic invariant"

private partial def quoteEquations (target : Expr) : Option Expr := do
  let target := target.consumeMData.headBeta
  if let some (type, left, right) := target.eq? then
    guard (type.consumeMData.isConstOf `Nat)
    return mkApp2 (mkConst ``Equations.eq) left right
  guard (target.isAppOfArity `And 2)
  let left ← quoteEquations target.appFn!.appArg!
  let right ← quoteEquations target.appArg!
  return mkApp2 (mkConst ``Equations.and) left right

/-- Check a closed transition function. Return false when the goal has dependencies beyond the residues. -/
def closeSuccessor (goal : MVarId) (predecessor : Expr) (period : Nat)
    (work : IO.Ref CheckWork) : MetaM Bool :=
  goal.withContext do
    let nat := mkConst `Nat
    let successor := mkApp (mkConst `Nat.succ) predecessor
    let target ← instantiateMVars (← goal.getType)
    let row ← withLocalDeclD `current nat fun current => withLocalDeclD `next nat fun next => do
      let abstracted := target.replace fun term => do
        let (arg, modulus) ← ResidueCases.literalMod? term
        guard (modulus == period)
        if arg == predecessor then some current
        else if arg == successor then some next
        else none
      let some equations := quoteEquations abstracted | return none
      return some (← mkLambdaFVars #[current, next] equations)
    let some row := row | return false
    if row.hasFVar || row.hasMVar then return false
    let divisor := mkNatLit period
    let positive := mkApp (mkConst `Nat.zero_lt_succ) (mkNatLit (period - 1))
    checkBoolean work (mkApp2 (mkConst ``checkRows) divisor row)
    let proof := mkApp5 (mkConst ``checkedTransition) predecessor divisor positive row
      (← mkEqRefl (mkConst `Bool.true))
    unless ← isDefEq (← inferType proof) target do
      throwError "the verified transition does not match the successor goal"
    goal.assign proof
    return true

/-- Materialize one vector per residue from the inferred companion columns. -/
def packStates (columns : Array (Array Nat)) (period : Nat) : Expr :=
  let cell := fun column r => ((columns[column]?.getD #[])[r]?).getD 0
  toExpr ((List.range period).map fun r => (⟨cell 0 r, cell 1 r, cell 2 r⟩ : Values))

def packedValue? (states remainder : Expr) (index : Nat) : Option Expr := do
  let fields := #[``Values.first, ``Values.second, ``Values.third]
  let field ← fields[index]?
  return mkApp (mkConst field) (mkApp2 (mkConst ``stateAt) states remainder)

/-- Check adjacent states of the packed invariant directly. -/
def closePackedSuccessor (goal : MVarId) (predecessor : Expr) (period : Nat)
    (states : Expr) (work : IO.Ref CheckWork) : MetaM Bool :=
  goal.withContext do
    let nat := mkConst `Nat
    let valuesType := mkConst ``Values
    let successor := mkApp (mkConst `Nat.succ) predecessor
    let target ← instantiateMVars (← goal.getType)
    let row ← withLocalDeclD `current nat fun current => withLocalDeclD `next nat fun next =>
      withLocalDeclD `currentValues valuesType fun currentValues =>
        withLocalDeclD `nextValues valuesType fun nextValues => do
          let abstracted := target.replace fun term => do
            if term.isAppOfArity ``stateAt 2 && term.appFn!.appArg! == states then
              let (arg, modulus) ← ResidueCases.literalMod? term.appArg!
              guard (modulus == period)
              if arg == predecessor then some currentValues
              else if arg == successor then some nextValues
              else none
            else
              let (arg, modulus) ← ResidueCases.literalMod? term
              guard (modulus == period)
              if arg == predecessor then some current
              else if arg == successor then some next
              else none
          let some equations := quoteEquations abstracted | return none
          return some (← mkLambdaFVars #[current, next, currentValues, nextValues] equations)
    let some row := row | return false
    if row.hasFVar || row.hasMVar then return false
    let divisor := mkNatLit period
    let size ← measureCheck work (fun state n => { state with shape := n })
      (isDefEq (mkApp2 (mkConst `List.length [0]) valuesType states) divisor)
    unless size do throwError "the packed state count does not match the period"
    checkBoolean work (mkApp3 (mkConst ``checkPackedRows) divisor row states)
    let positive := mkApp (mkConst `Nat.zero_lt_succ) (mkNatLit (period - 1))
    let proof := mkAppN (mkConst ``checkedPackedTransition) #[
      predecessor, divisor, positive, states, ← mkEqRefl divisor, row,
      ← mkEqRefl (mkConst `Bool.true)]
    unless ← isDefEq (← inferType proof) target do
      throwError "the verified packed transition does not match the successor goal"
    goal.assign proof
    return true

/-- Reflect the two-row induction step when it depends only on the three residues. -/
def closeHistorySuccessor (goal : MVarId) (older : Expr) (period : Nat)
    (states : Expr) (work : IO.Ref CheckWork) : MetaM Bool :=
  goal.withContext do
    let nat := mkConst `Nat
    let valuesType := mkConst ``Values
    let current := mkApp (mkConst `Nat.succ) older
    let indices := #[older, current, mkApp (mkConst `Nat.succ) current]
    let target ← instantiateMVars (← goal.getType)
    let binders := #[(`older, nat), (`current, nat), (`next, nat),
      (`olderValues, valuesType), (`currentValues, valuesType), (`nextValues, valuesType)]
    let row ← withLocalDeclsDND binders fun args => do
      let abstracted := target.replace fun term => do
        let lookup := term.isAppOfArity ``stateAt 2 && term.appFn!.appArg! == states
        let (index, modulus) ← ResidueCases.literalMod? (if lookup then term.appArg! else term)
        guard (modulus == period)
        let slot ← indices.idxOf? index
        return args[slot + (if lookup then indices.size else 0)]!
      let some equations := quoteEquations abstracted | return none
      return some (← mkLambdaFVars args equations)
    let some row := row | return false
    if row.hasFVar || row.hasMVar then return false
    let divisor := mkNatLit period
    let size ← measureCheck work (fun state n => { state with shape := n })
      (isDefEq (mkApp2 (mkConst `List.length [0]) valuesType states) divisor)
    unless size do throwError "the packed state count does not match the period"
    checkBoolean work (mkApp3 (mkConst ``checkHistoryRows) divisor row states)
    let atLeastTwo := mkApp2 (mkConst `Nat.le_add_right) (mkNatLit 2) (mkNatLit (period - 2))
    let proof := mkAppN (mkConst ``checkedHistoryTransition) #[
      older, divisor, atLeastTwo, states, ← mkEqRefl divisor, row,
      ← mkEqRefl (mkConst `Bool.true)]
    unless ← isDefEq (← inferType proof) target do
      throwError "the verified history transition does not match the successor goal"
    goal.assign proof
    return true

end ATPResearch.ResidueTransition
