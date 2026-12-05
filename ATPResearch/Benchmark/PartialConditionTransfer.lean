import ATPResearch.Search.Partial
import Lean.Elab.Tactic.Omega

open Lean Meta Elab Tactic Command

private def probeEntailment (label : Name) (proposition : Term)
    (script : TSyntax ``Lean.Parser.Tactic.tacticSeq) (report : String) : CommandElabM Unit := do
  let type ← liftTermElabM do
    let type ← Term.elabTermEnsuringType proposition (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars type
  let proof ← liftTermElabM <| tryCatchRuntimeEx (observing? do
    let root ← mkFreshExprSyntheticOpaqueMVar type
    let goals ← Tactic.run root.mvarId! (withRecover false (evalTactic script))
    unless goals.isEmpty do throwError "open entailment"
    instantiateMVars root)
    (fun error => if error.isMaxHeartbeat || error.isMaxRecDepth then pure none else throw error)
  if let some value := proof then
    unless value.hasMVar || value.hasSorry do
      liftCoreM <| addDecl (.thmDecl {
        name := label, levelParams := [], type, value
      })
      logInfo m!"{report} {label}"

/-- Bounded entailment probe for ranking experiments. A miss is inconclusive. -/
elab "#atp_probe_entailment " label:ident proposition:term : command => do
  let script ← `(tacticSeq|
    intro h
    first
    | assumption
    | simpa only [or_false, and_true, Classical.not_and_iff_not_or_not, not_or] using h
    | (simp_all [Classical.not_and_iff_not_or_not]; done)
    | solve_by_elim (maxDepth := 4) [And.left, And.right, Or.inl, Or.inr]
    | (rcases h with h | h) <;>
        solve_by_elim (maxDepth := 4) [And.left, And.right, Or.inl, Or.inr])
  probeEntailment label.getId proposition script "atp_entails"

/-- Check unresolved entailments separately with a caller-supplied heartbeat limit. -/
elab "#atp_probe_arithmetic " label:ident proposition:term : command => do
  unless (← getEnv).contains label.getId do
    let script ← `(tacticSeq| intros; omega)
    probeEntailment label.getId proposition script "atp_arithmetic_entails"
