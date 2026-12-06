"""Compare the CLI portfolio with and without disjunct lookup on a pinned Mathlib slice."""

import argparse
import json
import os
import subprocess
import tempfile
from pathlib import Path
from types import SimpleNamespace

from atp import PORTFOLIO, PROOF_IMPORTS, run_lean, search

MODULES = (
    "Mathlib.Data.Nat.Prime.Infinite",
    "Mathlib.Data.Set.Basic",
    "Mathlib.NumberTheory.Real.Irrational",
)
MATHLIB_REVISION = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
CASES = (
    ("prime-left", "∀ n : Nat, (∃ p, n ≤ p ∧ Nat.Prime p) ∨ Nat.Prime 1",
     True, "intro n; exact Or.inl (Nat.exists_infinite_primes n)"),
    ("set-right", "∀ s t u : Set Nat, False ∨ s ∩ (t ∪ u) = (s ∩ t) ∪ (s ∩ u)",
     True, "intro s t u; exact Or.inr (Set.inter_union_distrib_left s t u)"),
    ("irrational-right", "Irrational (Real.sqrt 1) ∨ Irrational (Real.sqrt 2)",
     True, "exact Or.inr irrational_sqrt_two"),
    ("prime-reversed-bound", "∀ n : Nat, (∃ p, p ≤ n ∧ Nat.Prime p) ∨ False",
     False, """intro claim
rcases claim 0 with ⟨p, bound, prime⟩ | impossible
· have := prime.two_le
  omega
· exact impossible"""),
    ("set-wrong-connective", "∀ s t u : Set Nat, s ∩ (t ∪ u) = (s ∩ t) ∩ (s ∩ u) ∨ False",
     False, """intro claim
have instanceProof := claim Set.univ Set.univ ∅
rcases instanceProof with equality | impossible
· have member : 0 ∈ (Set.univ : Set Nat) ∩ (Set.univ ∪ ∅) := by simp
  rw [equality] at member
  simpa using member
· exact impossible"""),
    ("irrational-square-roots", "Irrational (Real.sqrt 0) ∨ Irrational (Real.sqrt 1)",
     False, "simp"),
)


def setup_mathlib(root):
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    if head != MATHLIB_REVISION:
        raise RuntimeError(f"Expected Mathlib at {MATHLIB_REVISION}, got {head}")
    path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=root, text=True).strip()
    os.environ["LEAN_PATH"] = os.pathsep.join(filter(None, (path, os.environ.get("LEAN_PATH"))))


def check_case(directory, case, positive, script, timeout):
    lines = [*(f"import {module}" for module in case["imports"]), "set_option autoImplicit false"]
    statement = case["statement"]
    target = statement if positive else f"¬ ({statement})"
    lines.append(f"example : {target} := by")
    lines.extend(f"  {line}" for line in script.splitlines())
    file = directory / "Oracle.lean"
    file.write_text("\n".join(lines) + "\n", encoding="utf-8")
    code, output, _ = run_lean(file, timeout)
    if code != 0:
        raise RuntimeError(f"Mathlib oracle did not check (status {code}): {output}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib_root", type=Path)
    parser.add_argument("--timeout", type=float, default=30)
    parser.add_argument("--case", choices=[case[0] for case in CASES], action="append")
    args = parser.parse_args()
    setup_mathlib(args.mathlib_root.resolve())
    portfolios = {
        "former": [name for name in PORTFOLIO if name != "disjunction-library"],
        "current": PORTFOLIO,
        "lookup-only": ["disjunction-library"],
    }
    with tempfile.TemporaryDirectory(prefix="atp-mathlib-disjunctions-") as temp:
        directory = Path(temp)
        for label, statement, valid, script in CASES:
            if args.case and label not in args.case:
                continue
            family = label.split("-", 1)[0]
            module = dict(zip(("prime", "set", "irrational"), MODULES))[family]
            case = {"statement": statement, "imports": [*PROOF_IMPORTS, module]}
            check_case(directory, case, valid, script, args.timeout)
            for mode, solvers in portfolios.items():
                work = directory / label / mode
                work.mkdir(parents=True)
                config = SimpleNamespace(
                    solver=solvers, timeout=args.timeout, heartbeats=200_000, max_nat=0,
                    output_dir=work / "proofs", lean_source=False,
                )
                result = search(case, config, work)
                for key in ("certificate", "replay_file", "replay_command"):
                    result.pop(key, None)
                print(json.dumps({"case": label, "true": valid, "mode": mode, **result}), flush=True)


if __name__ == "__main__":
    main()
