module

meta import all Lean.Elab.Idbg
public import Lean
import Lean.Util.CollectAxioms

open Lean
open Lean.Elab.Command

/-- Check a data-only certificate in the evaluator's environment. -/
elab "#atp_check " path:str : command => liftCoreM do
  let contents ← IO.FS.readFile path.getString
  let proof ← IO.ofExcept (Json.parse contents >>= Idbg.exprFromJson?)
  if proof.hasFVar || proof.hasMVar || proof.hasLooseBVars then
    throwError "certificate is not a closed Lean expression"
  let .defnInfo target ← getConstInfo `atp_target
    | throwError "expected the evaluator's atp_target definition"
  let started ← IO.monoNanosNow
  addDecl (.thmDecl {
    name := `atp_checked_proof
    levelParams := target.levelParams
    type := target.value
    value := proof
  })
  let elapsed := (← IO.monoNanosNow) - started
  let axioms ← collectAxioms `atp_checked_proof
  for axiomName in axioms do
    unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
      throwError "unauthorized axiom {axiomName}"
  let result := Json.mkObj [
    ("proof_nodes", toJson proof.sizeWithoutSharing),
    ("kernel_add_decl_ns", toJson elapsed),
    ("axioms", toJson (axioms.map Name.toString))
  ]
  logInfo m!"atp_verified {result.compress}"
