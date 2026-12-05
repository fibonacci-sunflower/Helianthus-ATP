"""Integration regression for the certificate handoff (requires lake build)."""

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

if __package__:
    from .run import evaluate, induction_tactic
else:
    from run import evaluate, induction_tactic

ROOT = Path(__file__).resolve().parents[1]
CLI = [sys.executable, str(ROOT / "benchmarks" / "protected.py")]


class ProtectedScoringTest(unittest.TestCase):
    def test_functional_induction_replays_generated_sparse_cases(self):
        cases = json.loads((ROOT / "benchmarks" / "data" / "induction-external-validation.json").read_bytes())
        case = next(entry for entry in cases if entry["id"] == "mcp-48")
        with tempfile.TemporaryDirectory() as directory:
            record = evaluate(
                case["statement"], induction_tactic("induct-functional", case), 30, Path(directory),
                induction_fixture="MiniCodePropsCases", verify_proof=True,
            )
        self.assertEqual(record["status"], "proved", record)
        self.assertGreater(record["verification"]["kernel_add_decl_ns"], 0)

    def test_only_closed_proof_of_frozen_target_scores(self):
        targets = {
            "valid": "∀ p : Prop, p → p",
            "valid-omega": "∀ (a b c : Int), a ≤ b - 2 → b ≤ c → a < c",
            "valid-grind": "∀ (f : Nat → Nat) (a b : Nat), a = b → f (f a) = f (f b)",
            "valid-definition": "∀ x : Nat, x + 0 = x",
            "wrong-type": "True",
            "unfinished": "True ∧ True",
            "local-axiom": "True ∨ False",
            "malformed": "False → False",
            "symlink": "∀ n : Nat, n = n",
            "missing": "False",
        }
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            corpus = root / "corpus.json"
            corpus.write_text(json.dumps([
                {"id": key, "statement": target, "imports": ["Aesop"] if key.startswith("valid") else [],
                 "domain": "smoke", "family": "certificate-regression"}
                for key, target in targets.items()
            ]))
            submissions = root / "certificates"
            submissions.mkdir()
            command = CLI + ["--corpus", str(corpus)]
            prepared = subprocess.check_output(
                command + ["prepare", "valid"], cwd=ROOT, text=True
            )
            candidate = root / "Candidate.lean"
            candidate.write_text(prepared + f"""
theorem good : atp_target := by
  unfold atp_target
  intros
  aesop
#atp_export good "{submissions / 'valid.json'}"
theorem incomplete : True ∧ True := by sorry
#atp_export incomplete "{submissions / 'unfinished.json'}"
axiom localFact : True ∨ False
def hiddenFact : True ∨ False := localFact
theorem withAxiom : True ∨ False := hiddenFact
#atp_export withAxiom "{submissions / 'local-axiom.json'}"
""", encoding="utf-8")
            compiled = subprocess.run(
                ["lake", "env", "lean", str(candidate)], cwd=ROOT,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
            )
            self.assertEqual(compiled.returncode, 0, compiled.stdout)
            prepared = subprocess.check_output(command + ["prepare", "valid-definition"], cwd=ROOT, text=True)
            candidate.write_text(prepared + f"""
def localProof (n : Nat) : n + 0 = n := rfl
theorem good : atp_target := localProof
#atp_export good "{submissions / 'valid-definition.json'}"
""", encoding="utf-8")
            compiled = subprocess.run(
                ["lake", "env", "lean", str(candidate)], cwd=ROOT,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
            )
            self.assertEqual(compiled.returncode, 0, compiled.stdout)
            for tactic in ("omega", "grind"):
                key = f"valid-{tactic}"
                prepared = subprocess.check_output(
                    command + ["prepare", key], cwd=ROOT, text=True
                )
                candidate.write_text(prepared + f"""
theorem good : atp_target := by
  unfold atp_target
  intros
  {tactic}
#atp_export good "{submissions / f'{key}.json'}"
""", encoding="utf-8")
                compiled = subprocess.run(
                    ["lake", "env", "lean", str(candidate)], cwd=ROOT,
                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                )
                self.assertEqual(compiled.returncode, 0, compiled.stdout)
            valid = submissions / "valid.json"
            (submissions / "wrong-type.json").write_bytes(valid.read_bytes())
            (submissions / "malformed.json").write_text("invalid JSON")
            (submissions / "symlink.json").symlink_to(valid)
            output = subprocess.check_output(
                command + ["verify", str(submissions)], cwd=ROOT, text=True
            )
            rows = {row["case"]: row for row in map(json.loads, output.splitlines())}
            self.assertEqual(
                {key: row["status"] for key, row in rows.items()},
                {"valid": "proved", "valid-omega": "proved", "valid-grind": "proved", "valid-definition": "proved",
                 "wrong-type": "rejected", "unfinished": "rejected",
                 "local-axiom": "rejected", "malformed": "rejected",
                 "symlink": "invalid_certificate_file", "missing": "missing_certificate"},
            )
            self.assertGreater(rows["valid"]["proof_nodes"], 0)
            self.assertGreater(rows["valid"]["kernel_add_decl_ns"], 0)


if __name__ == "__main__":
    unittest.main()
