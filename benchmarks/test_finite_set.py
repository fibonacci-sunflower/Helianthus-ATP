"""Check the finite-set search boundary with Lean at trust level zero."""

import json
import subprocess
import tempfile
import unittest
from pathlib import Path

from benchmarks.run import ALLOWED_AXIOMS, audit


ROOT = Path(__file__).resolve().parents[1]

SOURCE = """import ATPResearch.Search.FiniteSet

example (a b c d : List α) (ha : a ⊆ b ++ c) (hb : b ⊆ d) (hc : c ⊆ d) : a ⊆ d := by
  finite_set_select

example (a b : List α) : ∀ x : α, x ∈ a ++ (b ++ a) ↔ x ∈ b ++ a := by
  finite_set_select

example (a b : List α) (h : a ⊆ b) : ([] ++ a) ⊆ b ∧ True := by
  constructor
  · finite_set_select
  · trivial

example : ¬ (∀ (a b : List Nat), a ⊆ b → b ⊆ a) := by
  intro claim
  have bad := claim [] [1] (List.nil_subset _) (List.mem_cons_self (a := 1) (l := []))
  exact List.not_mem_nil bad

example (a : List Nat) : a.filter (· == 0) ⊆ a := by
  fail_if_success finite_set_select
  exact List.filter_sublist.subset
"""


class FiniteSetTest(unittest.TestCase):
    def check_lean(self, text):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "FiniteSet.lean"
            source.write_text(text, encoding="utf-8")
            result = subprocess.run(
                ["lake", "env", "lean", "-t", "0", "-DwarningAsError=true", str(source)],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            return result.stdout

    def test_union_rules_and_fragment_boundary(self):
        self.check_lean(SOURCE)

    def test_validation_labels_match_independent_oracle(self):
        manifest = ROOT / "benchmarks/data/finite-set-validation.json"
        cases = json.loads(manifest.read_text(encoding="utf-8"))
        oracle = ROOT / "benchmarks/oracles/FiniteSetTransfer.lean"
        lines = [oracle.read_text(encoding="utf-8")]
        for i, case in enumerate(cases):
            self.assertIn(case["expected"], ("true", "false"))
            statement = case["statement"]
            if case["expected"] == "false":
                statement = f"¬ ({statement})"
            lines.append(f"theorem transfer_case_{i} : {statement} := FiniteSetTransferOracle.{case['oracle']}")
            lines.append(f"#print axioms transfer_case_{i}")
        output = self.check_lean("\n".join(lines))
        for i in range(len(cases)):
            axioms = audit(output, f"transfer_case_{i}")
            self.assertIsNotNone(axioms, output)
            self.assertLessEqual(set(axioms), ALLOWED_AXIOMS)


if __name__ == "__main__":
    unittest.main()
