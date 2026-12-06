"""Compare imported theorem lookup strategies on a pinned Mathlib slice."""

import argparse
import json
import os
import subprocess
import tempfile
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

from atp import LEAN, PORTFOLIO, PROOF_IMPORTS, run_lean, search

MODULES = {
    "prime": "Mathlib.Data.Nat.Prime.Infinite",
    "set": "Mathlib.Data.Set.Basic",
    "irrational": "Mathlib.NumberTheory.Real.Irrational",
    "image": "Mathlib.Data.Set.Image",
}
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
    ("image-union", "∀ (f : Nat → Nat) (s t : Set Nat), f '' (s ∪ t) = f '' s ∪ f '' t ∨ False",
     True, "intro f s t; exact Or.inl (Set.image_union f s t)"),
    ("image-wrong-connective",
     "∀ (f : Nat → Nat) (s t : Set Nat), f '' (s ∪ t) = f '' s ∩ f '' t ∨ False",
     False, """intro claim
rcases claim id Set.univ ∅ with equality | impossible
· have member : 0 ∈ id '' ((Set.univ : Set Nat) ∪ ∅) := by simp
  rw [equality] at member
  simpa using member
· exact impossible"""),
    ("image-inter-subset",
     "∀ (f : Nat → Nat) (s t : Set Nat), False ∨ f '' (s ∩ t) ⊆ f '' s ∩ f '' t",
     True, "intro f s t; exact Or.inr (Set.image_inter_subset f s t)"),
    ("image-inter-reversed",
     "∀ (f : Nat → Nat) (s t : Set Nat), False ∨ f '' s ∩ f '' t ⊆ f '' (s ∩ t)",
     False, """intro claim
rcases claim (fun _ => 0) {0} {1} with impossible | subset
· exact impossible
· have member : 0 ∈ (fun _ : Nat => (0 : Nat)) '' ({0} : Set Nat) ∩
      (fun _ : Nat => (0 : Nat)) '' ({1} : Set Nat) := ⟨⟨0, by simp, rfl⟩, ⟨1, by simp, rfl⟩⟩
  obtain ⟨x, hx, _⟩ := subset member
  have zero : x = 0 := by simpa using hx.1
  have one : x = 1 := by simpa using hx.2
  omega"""),
    ("image-inter-injective",
     "∀ (f : Nat → Nat) (s t : Set Nat), Function.Injective f → False ∨ f '' (s ∩ t) = f '' s ∩ f '' t",
     True, "intro f s t hf; exact Or.inr (Set.image_inter hf)"),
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
    former = [name for name in PORTFOLIO if name != "disjunction-library"]
    portfolios = {
        "former": former,
        "current": PORTFOLIO,
        "early-isolated": [*former[:2], "disjunction-library", *former[2:]],
        "lookup-only": ["disjunction-library"],
        "direct-only": ["disjunction-direct"],
    }
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib_root", type=Path)
    parser.add_argument("--timeout", type=float, default=30)
    parser.add_argument("--case", choices=[case[0] for case in CASES], action="append")
    parser.add_argument("--mode", choices=portfolios, action="append")
    parser.add_argument("--measure-rss", action="store_true", help="measure search worker peak RSS with GNU Time")
    args = parser.parse_args()
    setup_mathlib(args.mathlib_root.resolve())
    with tempfile.TemporaryDirectory(prefix="atp-mathlib-disjunctions-") as temp:
        directory = Path(temp)
        for label, statement, valid, script in CASES:
            if args.case and label not in args.case:
                continue
            family = label.split("-", 1)[0]
            module = MODULES[family]
            case = {"statement": statement, "imports": [*PROOF_IMPORTS, module]}
            check_case(directory, case, valid, script, args.timeout)
            for mode in args.mode or portfolios:
                solvers = portfolios[mode]
                work = directory / label / mode
                work.mkdir(parents=True)
                config = SimpleNamespace(
                    solver=solvers, timeout=args.timeout, heartbeats=200_000, max_nat=0,
                    output_dir=work / "proofs", lean_source=False,
                )
                if args.measure_rss:
                    rss = work / "rss.txt"
                    command = ["/usr/bin/time", "-a", "-o", str(rss), "-f", "rss_kib %M", *LEAN]
                    with patch("atp.LEAN", command):
                        result = search(case, config, work)
                    samples = [int(line.split()[1]) for line in rss.read_text().splitlines()
                               if line.startswith("rss_kib ")] if rss.exists() else []
                    result["peak_search_worker_rss_kib"] = max(samples, default=None)
                else:
                    result = search(case, config, work)
                for key in ("certificate", "replay_file", "replay_command"):
                    result.pop(key, None)
                print(json.dumps({"case": label, "true": valid, "mode": mode, **result}), flush=True)


if __name__ == "__main__":
    main()
