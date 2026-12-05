module

meta import all Lean.Elab.Idbg
public import Lean

open Lean
open Lean.Elab.Command

-- Tactics can generate auxiliary theorems and safe definitions such as match splitters.
-- The checked kernel environment includes declarations realized inside tactic branches.
private meta partial def inlineLocalDeclarations (env : Kernel.Environment) (proof : Expr) : Expr :=
  proof.replace fun
    | .const name levels =>
      if env.const2ModIdx.contains name then none else
        match env.find? name with
        | some (.thmInfo theoremInfo) =>
          some <| inlineLocalDeclarations env
            (theoremInfo.value.instantiateLevelParams theoremInfo.levelParams levels)
        | some (.defnInfo definition) =>
          match definition.safety with
          | .safe => some <| inlineLocalDeclarations env
            (definition.value.instantiateLevelParams definition.levelParams levels)
          | _ => none
        | _ => none
    | _ => none

/-- Export a theorem from a candidate-side Lean session as a data-only certificate. -/
elab "#atp_export " theoremName:ident path:str : command => liftCoreM do
  let .thmInfo proof ← getConstInfo theoremName.getId
    | throwError "expected a theorem"
  let value := inlineLocalDeclarations (← getEnv).toKernelEnv proof.value
  IO.FS.writeFile path.getString (Idbg.exprToJson value).compress
