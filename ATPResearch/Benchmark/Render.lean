import Lean

open Lean Elab Command

/-- Render the kernel-checked proof as an ordinary Lean theorem. -/
elab "#atp_render " file:str : command => do
  let .thmInfo proof ← liftCoreM <| getConstInfo `atp_checked_proof
    | throwError "expected a checked certificate"
  let term ← liftTermElabM <| withOptions (fun opts =>
    pp.maxSteps.set opts 1000000 |>.setBool `pp.analyze true
      |>.setBool `pp.proofs true |>.setBool `pp.deepTerms true
      |>.setBool `pp.fullNames true |>.setBool `pp.privateNames true
      |>.setBool `pp.letVarTypes true |>.setBool `pp.fieldNotation false) do
    return (← PrettyPrinter.ppExpr proof.value).pretty
  let levels := if proof.levelParams.isEmpty then "" else
    ".{" ++ String.intercalate ", " (proof.levelParams.map Name.toString) ++ "}"
  let indented := String.intercalate "\n" ((term.splitOn "\n").map ("  " ++ ·))
  IO.FS.writeFile file.getString s!"theorem atp_proof{levels} : atp_target{levels} :=\n{indented}\n"
