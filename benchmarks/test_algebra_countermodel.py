"""Check finite countermodel search and independent labels."""

import json
from itertools import product
import subprocess
import tempfile
import unittest
from pathlib import Path

from benchmarks.run import ALLOWED_AXIOMS, audit


ROOT = Path(__file__).resolve().parents[1]


class AlgebraCountermodelTest(unittest.TestCase):
    def check_lean(self, text):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "AlgebraCountermodel.lean"
            source.write_text(text, encoding="utf-8")
            run = subprocess.run(
                ["lake", "env", "lean", "-t", "0", "-DwarningAsError=true", str(source)],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            return run.stdout

    def test_sparse_search_reaches_three_element_countermodel(self):
        output = self.check_lean("""import ATPResearch.Search.AlgebraCountermodel

example : ¬ (∀ (A : Type) (op : A → A → A) (x y z : A), op (op x y) z = op x (op y z)) := by
  algebra_countermodel_total

example : ¬ (∀ (A : Type) (op : A → A → A) (x y : A), op (op (op y x) x) x = op y x) := by
  fail_if_success algebra_countermodel_total
  algebra_countermodel
""")
        models = [json.loads(line.split("atp_algebra_countermodel: ", 1)[1])
                  for line in output.splitlines() if "atp_algebra_countermodel:" in line]
        self.assertEqual([model["size"] for model in models], [2, 3])
        self.assertLess(models[1]["assigned"], len(models[1]["table"]))

    def test_development_labels_match_independent_oracle(self):
        self.check_labels("development", "AlgebraCountermodel")

    def test_validation_labels_match_independent_oracle(self):
        self.check_labels("validation", "AlgebraCountermodelTransfer")

    def test_interchange_holds_on_smaller_carriers(self):
        for size in (1, 2):
            for table in product(range(size), repeat=size * size):
                def op(a, b):
                    return table[a * size + b]

                for x, y in product(range(size), repeat=2):
                    self.assertEqual(op(x, op(op(x, y), x)), op(x, op(op(y, x), x)))

    def check_labels(self, split, oracle_name):
        manifest = ROOT / f"benchmarks/data/algebra-countermodel-{split}.json"
        cases = json.loads(manifest.read_text(encoding="utf-8"))
        oracle = ROOT / f"benchmarks/oracles/{oracle_name}.lean"
        lines = [oracle.read_text(encoding="utf-8")]
        for i, case in enumerate(cases):
            self.assertIn(case["expected"], ("true", "false"))
            target = case["statement"]
            if case["expected"] == "false":
                target = f"¬ ({target})"
            lines.append(f"theorem algebra_label_{i} : {target} := {oracle_name}Oracle.{case['oracle']}")
            lines.append(f"#print axioms algebra_label_{i}")
        output = self.check_lean("\n".join(lines))
        for i in range(len(cases)):
            axioms = audit(output, f"algebra_label_{i}")
            self.assertIsNotNone(axioms, output)
            self.assertLessEqual(set(axioms), ALLOWED_AXIOMS)


if __name__ == "__main__":
    unittest.main()
