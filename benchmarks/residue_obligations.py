"""Compare conditional recovery with and without bounded residue discharge."""

import argparse
import json
import tempfile
import time
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

from atp import run, run_lean, verify


CASES = (
    ("readme-squares", "(∀ n : Nat, (n * n) % 3 ≠ 2) ∧ "
     "(∀ n : Nat, (n * n) % 4 ≠ 3) ∧ (∀ n : Nat, 0 + n = n)"),
    ("fresh-polynomials", "(∀ n : Nat, (n^2 + n) % 2 = 0) ∧ "
     "(∀ n : Nat, (n + 1)^3 % 7 ≠ 2) ∧ (∀ n : Nat, 0 + n = n)"),
    ("false-residue", "(∀ n : Nat, (n * n) % 3 ≠ 1) ∧ "
     "(∀ n : Nat, (n * n) % 4 ≠ 3) ∧ (∀ n : Nat, 0 + n = n)"),
    ("beyond-cap", "(∀ n : Nat, (n * n) % 17 ≠ 3) ∧ "
     "(∀ n : Nat, (n * n) % 4 ≠ 3) ∧ (∀ n : Nat, 0 + n = n)"),
    ("late-square-witness", "(∀ n : Nat, n^2 % 11 ≠ 3) ∧ "
     "(∀ n : Nat, ((n^2 + n)^3 + (n^2 + n)) % 2 ≠ 1) ∧ (∀ n : Nat, 0 + n = n)"),
    ("polynomial-disequality-witness", "(∀ n : Nat, (n^2 + n) % 5 = 0) ∧ "
     "(∀ n : Nat, ((n^2 + n)^3 + (n^2 + n)) % 2 ≠ 1) ∧ (∀ n : Nat, 0 + n = n)"),
    ("empty-existential", "(∀ n : Nat, (n * n) % 4 ≠ 3) ∧ "
     "(∀ n : Nat, (n * n) % 17 ≠ 3) ∧ (∀ n : Nat, 0 + n = n)"),
    ("existential-beyond-cap", "(∀ n : Nat, (n * n) % 17 ≠ 1) ∧ "
     "(∀ n : Nat, ((n^2 + n)^3 + (n^2 + n)) % 2 ≠ 1) ∧ (∀ n : Nat, 0 + n = n)"),
    ("rank-negated-universal", "(∀ n : Nat, n^2 % 11 ≠ 3) ∧ (∀ n : Nat, 0 + n = n)"),
    ("rank-empty-existential", "(∀ n : Nat, (n^2 + n) % 5 = 0) ∧ "
     "(∀ n : Nat, (n * n) % 4 ≠ 3) ∧ (∀ n : Nat, 0 + n = n)"),
    ("rank-cube-witness", "(∀ n : Nat, (n + 1)^3 % 7 ≠ 6) ∧ "
     "(∀ n : Nat, (n * n) % 4 ≠ 3) ∧ (∀ n : Nat, 0 + n = n)"),
    ("screen-cube-witness", "(∀ n : Nat, n^3 % 9 ≠ 8) ∧ "
     "(∀ n : Nat, (n * n) % 4 ≠ 3) ∧ (∀ n : Nat, 0 + n = n)"),
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", choices=[label for label, _ in CASES], action="append")
    comparison = parser.add_mutually_exclusive_group()
    comparison.add_argument("--alternative", action="store_true",
                        help="compare single-condition discharge with one optional alternative")
    comparison.add_argument("--feasibility", action="store_true",
                            help="compare the backup policy with and without a feasibility screen")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="atp-residue-obligations-") as temp:
        for label, statement in CASES:
            if args.case and label not in args.case:
                continue
            for enabled in (False, True):
                config = SimpleNamespace(
                    solver=["rfl"], imports=[], max_nat=0, timeout=90, heartbeats=200_000,
                    output_dir=Path(temp) / label / str(enabled), lean_source=False,
                    discharge_residues=enabled or args.alternative or args.feasibility,
                    residue_alternative=(enabled and args.alternative) or args.feasibility,
                    residue_feasibility=enabled and args.feasibility,
                )
                started = time.perf_counter()
                with patch("atp.run_lean", wraps=run_lean) as search, patch("atp.verify", wraps=verify) as replays:
                    report, code = run(statement, config)
                elapsed = time.perf_counter() - started
                for key in ("statement_search", "negation_search"):
                    side = report.get(key, {})
                    for proof in (side, side.get("conditional", {})):
                        for field in ("certificate", "replay_file", "replay_command"):
                            proof.pop(field, None)
                print(json.dumps({"case": label, "exit_code": code, "seconds": elapsed,
                                  "lean_workers": search.call_count, "verification_workers": replays.call_count, **report}),
                      flush=True)


if __name__ == "__main__":
    main()
