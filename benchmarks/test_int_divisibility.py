"""Check synthesized witnesses and the independent benchmark labels."""

import json
import subprocess
import tempfile
import unittest
from pathlib import Path

from benchmarks.run import ALLOWED_AXIOMS, audit


ROOT = Path(__file__).resolve().parents[1]


class IntDivisibilityTest(unittest.TestCase):
    def check_lean(self, text):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "IntDivisibility.lean"
            source.write_text(text, encoding="utf-8")
            result = subprocess.run(
                ["lake", "env", "lean", "-t", "0", "-DwarningAsError=true", str(source)],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            return result.stdout

    def test_polynomial_witnesses_and_parity_boundary(self):
        output = self.check_lean("""import ATPResearch.Search.IntDivisibility

example (x y : Int) : ((-5 : Int) ∣ (x - y)^2 - (x^2 + y^2) - 3 * x * y) ∧ True := by
  constructor
  · integer_divisibility
  · trivial

example (x y : Int) : (11 : Int) ∣ x * y - y * x := by
  integer_divisibility

example (x : Int) : (2 : Int) ∣ x * (x - 1) := by
  fail_if_success integer_divisibility
  have either : (2 : Int) ∣ x ∨ (2 : Int) ∣ x - 1 := by omega
  exact either.elim Int.dvd_mul_of_dvd_left Int.dvd_mul_of_dvd_right
""")
        self.assertEqual(output.count("atp_integer_divisibility:"), 2)

    def test_development_labels_match_independent_oracle(self):
        self.check_labels("development", "IntDivisibility")

    def test_validation_labels_match_independent_oracle(self):
        self.check_labels("validation", "IntDivisibilityTransfer")

    def check_labels(self, split, oracle_name):
        manifest = ROOT / f"benchmarks/data/int-divisibility-{split}.json"
        cases = json.loads(manifest.read_text(encoding="utf-8"))
        oracle = ROOT / f"benchmarks/oracles/{oracle_name}.lean"
        lines = [oracle.read_text(encoding="utf-8")]
        for i, case in enumerate(cases):
            self.assertIn(case["expected"], ("true", "false"))
            statement = case["statement"]
            if case["expected"] == "false":
                statement = f"¬ ({statement})"
            lines.append(f"theorem int_dvd_case_{i} : {statement} := {oracle_name}Oracle.{case['oracle']}")
            lines.append(f"#print axioms int_dvd_case_{i}")
        output = self.check_lean("\n".join(lines))
        for i in range(len(cases)):
            axioms = audit(output, f"int_dvd_case_{i}")
            self.assertIsNotNone(axioms, output)
            self.assertLessEqual(set(axioms), ALLOWED_AXIOMS)


if __name__ == "__main__":
    unittest.main()
