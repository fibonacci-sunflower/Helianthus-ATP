import Lean.Elab.Tactic.Basic

open Lean Elab Tactic

/-- Measure tactic evaluation before the theorem is submitted to the kernel. -/
elab "atp_profile " tactics:tacticSeq : tactic => do
  let startTime ← IO.monoNanosNow
  let startHeartbeats ← IO.getNumHeartbeats
  try
    evalTactic tactics
  finally
    let heartbeats := (← IO.getNumHeartbeats) - startHeartbeats
    let elapsed := (← IO.monoNanosNow) - startTime
    logInfo m!"atp_tactic_work: {heartbeats} {elapsed}"
