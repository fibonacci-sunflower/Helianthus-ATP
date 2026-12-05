import Lean

open Lean Meta

namespace ATPResearch.ResidueCases

theorem twoRowInduction (motive : Nat → Prop) (zero : motive 0) (one : motive 1)
    (step : ∀ n, motive n → motive n.succ → motive n.succ.succ) (n : Nat) : motive n :=
  (Nat.rec (motive := fun k => motive k ∧ motive k.succ) ⟨zero, one⟩
    (fun k ih => ⟨ih.2, step k ih.1 ih.2⟩) n).1

def lookup (table : List Nat) (residue : Nat) : Nat :=
  table.getD residue 0

def Below (predicate : Nat → Prop) : Nat → Prop
  | 0 => True
  | n + 1 => predicate n ∧ Below predicate n

theorem Below.get {predicate : Nat → Prop} {n bound : Nat}
    (lt : n < bound) (proofs : Below predicate bound) : predicate n := by
  induction bound with
  | zero => exact (Nat.not_lt_zero n lt).elim
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lower | rfl
    · exact ih lower proofs.2
    · exact proofs.1

theorem exhaust (n modulus : Nat) (positive : 0 < modulus) (target : Prop)
    (cases : Below (fun residue => n % modulus = residue → target) modulus) : target :=
  (Below.get (Nat.mod_lt n positive) cases) rfl

theorem succMod (n modulus residue : Nat) (eq : n % modulus = residue) :
    (Nat.succ n) % modulus = (residue + 1) % modulus :=
  (Nat.mod_add_mod n modulus 1).symm.trans (congrArg (fun r => (r + 1) % modulus) eq)

private def modArgs? (expr : Expr) : Option (Expr × Expr) :=
  match_expr expr with
  | Nat.mod arg divisor => some (arg, divisor)
  | HMod.hMod _ _ _ inst arg divisor =>
    if inst.isAppOfArity `instHMod 2 && inst.appArg!.isConstOf `Nat.instMod then
      some (arg, divisor)
    else none
  | _ => none

def literalNat? (expr : Expr) : Option Nat :=
  getRawNatValue? expr <|> (match_expr expr with
  | OfNat.ofNat type literal inst =>
    if type.consumeMData.isConstOf `Nat && inst.isAppOfArity `instOfNatNat 1 then
      getRawNatValue? literal
    else none
  | _ => none)

/-- Recognize a Nat remainder with a literal divisor, in either kernel or notation form. -/
def literalMod? (expr : Expr) : Option (Expr × Nat) := do
  let (arg, divisor) ← modArgs? expr
  return (arg, ← literalNat? divisor)

partial def closeEqualities (goal : MVarId) : MetaM Unit := do
  if (← goal.getType').isAppOfArity `And 2 then
    (← goal.constructor).forM closeEqualities
  else
    goal.refl

/-- Check one successor obligation for each possible predecessor residue. -/
def closeSuccessor (goal : MVarId) (predecessor : Expr) (period : Nat)
    (twoSteps : Bool := false) : MetaM Unit :=
  goal.withContext do
    let divisor := mkNatLit period
    let remainder := mkApp2 (mkConst `Nat.mod) predecessor divisor
    let next := mkApp (mkConst `Nat.succ) predecessor
    let nextNext := mkApp (mkConst `Nat.succ) next
    let target ← instantiateMVars (← goal.getType)
    let ctx ← Simp.mkContext (config := { singlePass := true, dsimp := false, letToHave := false })
    let mut cases := mkConst `True.intro
    for residue in [:period] do
      let literal := mkNatLit residue
      let branchProof ← withLocalDeclD `remainder (mkNatEq remainder literal) fun eq => do
        let nextProof := mkApp4 (mkConst ``succMod) predecessor divisor literal eq
        let nextLiteral := mkNatLit ((residue + 1) % period)
        let methods : Simp.Methods := {
          pre := fun expr => do
            let some (arg, modulus) := literalMod? expr | return .continue
            unless modulus == period do return .continue
            if arg == predecessor then return .done { expr := literal, proof? := some eq }
            if arg == next then
              return .done { expr := nextLiteral, proof? := some nextProof }
            if twoSteps && arg == nextNext then
              let proof := mkApp4 (mkConst ``succMod) next divisor nextLiteral nextProof
              return .done { expr := mkNatLit ((residue + 2) % period), proof? := some proof }
            return .continue
        }
        let branch ← mkFreshExprSyntheticOpaqueMVar target
        let (rewritten, _) ← Simp.main target ctx (methods := methods)
        closeEqualities (← applySimpResultToTarget branch.mvarId! target rewritten)
        mkLambdaFVars #[eq] branch
      cases ← mkAppM `And.intro #[branchProof, cases]
    let positive := mkApp (mkConst `Nat.zero_lt_succ) (mkNatLit (period - 1))
    goal.assign (mkApp5 (mkConst ``exhaust) predecessor divisor positive target cases)

end ATPResearch.ResidueCases
