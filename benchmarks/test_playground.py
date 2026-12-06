"""End-to-end tests for user-facing search and proof replay (requires lake build)."""

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CLI = [sys.executable, str(ROOT / "atp.py"), "--json"]
CLOCK = "ATPResearch.Benchmark.MutualNatPeriodicCases"
PERIODIC = ["--import", CLOCK, "--solver", "induct-auto-periodic-table"]
TRUE_TARGET = "∀ n : Nat, ATPResearch.MutualNatPeriodicCases.nextPhase n = (n % 3 + 1) % 3"
FALSE_TARGET = "∀ n : Nat, ATPResearch.MutualNatPeriodicCases.drift n = n % 3"
CONDITIONAL_TARGET = (
    "(∀ n : Nat, (n * n) % 3 ≠ 2) ∧ (∀ n : Nat, (n * n) % 4 ≠ 3) ∧ (∀ n : Nat, 0 + n = n)"
)


class PlaygroundTest(unittest.TestCase):
    def search(self, output_dir, *options, exit_code):
        result = subprocess.run(
            [*CLI, "--output-dir", str(output_dir), *options], cwd=ROOT,
            text=True, capture_output=True, timeout=45,
        )
        self.assertEqual(result.returncode, exit_code, result.stdout + result.stderr)
        return json.loads(result.stdout)

    def replay(self, found, output):
        certificate = Path(found["certificate"])
        self.assertEqual(certificate.parent.parent, output)
        self.assertEqual(certificate.stat().st_size, found["verification"]["certificate_bytes"])
        replay = subprocess.run(found["replay_command"], cwd=ROOT, capture_output=True,
                                text=True, timeout=30)
        self.assertEqual(replay.returncode, 0, replay.stdout + replay.stderr)
        self.assertIn("atp_verified", replay.stdout)

    def replay_source(self, found):
        source = found["proof_source"]
        self.assertEqual(source["status"], "verified", source)
        proof = Path(source["file"])
        certificate = Path(found["certificate"])
        self.assertEqual(proof.parent, certificate.parent)
        contents = proof.read_text(encoding="utf-8")
        self.assertIn("theorem atp_proof", contents)
        self.assertNotIn("#atp_check", contents)
        hidden_certificate = certificate.with_suffix(".hidden")
        certificate.rename(hidden_certificate)
        try:
            replay = subprocess.run(source["command"], cwd=ROOT, capture_output=True, text=True, timeout=30)
            self.assertEqual(replay.returncode, 0, replay.stdout + replay.stderr)
            self.assertIn("'atp_proof'", replay.stdout)
        finally:
            hidden_certificate.rename(certificate)

    def test_periodic_proof_and_refutation_are_replayable(self):
        with tempfile.TemporaryDirectory() as temp:
            directory = Path(temp)
            output = directory / "résultats"
            statement = directory / "goal.txt"
            statement.write_text(TRUE_TARGET + "\n", encoding="utf-8")
            proof = self.search(output, *PERIODIC, "--lean-source", "--statement-file", str(statement), exit_code=0)
            refutation = self.search(output, *PERIODIC, "--lean-source", "--statement", FALSE_TARGET, exit_code=0)
            self.assertEqual(proof["result"], "proved")
            self.assertEqual(proof["statement_search"]["periodic_proof"], "table")
            self.assertEqual(refutation["result"], "disproved")
            self.assertEqual(refutation["negation_search"]["witness"], ["9"])
            for found in (proof["statement_search"], refutation["negation_search"]):
                self.replay(found, output)
                self.replay_source(found)
            self.assertEqual(len(list(output.iterdir())), 2)

    def test_lifted_modulus_proof_source_replays(self):
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp) / "proofs"
            fixture = "ATPResearch.Benchmark.MutualNatLiftedModulusCases"
            target = (
                "∀ n : Nat, ATPResearch.MutualNatLiftedModulusCases.choose n % 3 = "
                "([2, 0, 2] : List Nat).getD (n % 3) 0"
            )
            report = self.search(
                output, "--lean-source", "--import", fixture, "--max-nat", "4",
                "--solver", "induct-auto-periodic-lifted-modulus", "--statement", target, exit_code=0,
            )
            self.assertEqual(report["result"], "proved")
            self.replay_source(report["statement_search"])

    def test_inconclusive_and_invalid_inputs_save_no_certificate(self):
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp) / "proofs"
            opaque = "Classical.choice (show Nonempty Nat from ⟨0⟩) = 0"
            report = self.search(output, "--solver", "rfl", "--statement", opaque, exit_code=1)
            self.assertEqual(report["result"], "inconclusive")
            for key in ("statement_search", "negation_search"):
                self.assertEqual(report[key]["partial_search_status"], "no_verified_result")
            invalid = self.search(output, "--statement", "Nat", exit_code=2)
            self.assertEqual(invalid["result"], "error")
            self.assertFalse(output.exists())

    def test_inconclusive_search_saves_verified_conditions_for_both_polarities(self):
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp) / "proofs"
            report = self.search(output, "--lean-source", "--solver", "rfl", "--statement", CONDITIONAL_TARGET,
                                 exit_code=1)
            self.assertEqual(report["result"], "inconclusive")
            positive = report["statement_search"]["conditional"]
            negative = report["negation_search"]["conditional"]
            self.assertIn("∧", positive["condition"])
            self.assertIn("% 3", positive["condition"])
            self.assertIn("% 4", positive["condition"])
            self.assertNotIn("0 +", positive["condition"])
            self.assertIn("∃", negative["condition"])
            self.assertIn("% 3", negative["condition"])
            self.replay(positive, output)
            self.replay(negative, output)
            self.replay_source(positive)
            self.replay_source(negative)

    def test_library_lookup_reuses_untagged_theorem_on_either_disjunct(self):
        module = "ATPResearch.Benchmark.LibraryLookupCases"
        namespace = "ATPResearch.LibraryLookupCases"
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp) / "proofs"
            cases = (
                (f"{namespace}.Known ∨ {namespace}.Other", ()),
                (f"{namespace}.Other ∨ {namespace}.Known", ("--solver", "disjunction-library")),
            )
            for statement, options in cases:
                with self.subTest(statement=statement):
                    report = self.search(output, "--import", module, "--statement", statement,
                                         *options, exit_code=0)
                    found = report["statement_search"]
                    self.assertEqual(report["result"], "proved")
                    self.assertEqual(found["solver"], "disjunction-library")
                    self.replay(found, output)

    def test_second_pass_can_finish_the_original_proof(self):
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp) / "proofs"
            report = self.search(output, "--solver", "rfl", "--statement", "True ∧ True", exit_code=0)
            self.assertEqual(report["result"], "proved")
            self.assertEqual(report["statement_search"]["discovery"], "partial_search")
            self.assertNotIn("proof_source", report["statement_search"])
            self.assertEqual(len(list(output.iterdir())), 1)

    def test_accumulator_counterexample_exports_original_refutation(self):
        for solver in ("accumulator-counterexample", "accumulator-counterexample-staged"):
            with self.subTest(solver=solver), tempfile.TemporaryDirectory() as temp:
                output = Path(temp) / "proofs"
                report = self.search(
                    output, "--import", "ATPResearch.Benchmark.EquationalHelperScreenCases",
                    "--solver", solver, "--lean-source",
                    "--statement",
                    "∀ xs : List Nat, ATPResearch.EquationalHelperScreenCases.headerAcc xs 0 = xs.sum",
                    exit_code=0,
                )
                self.assertEqual(report["result"], "disproved")
                refutation = report["negation_search"]
                self.assertEqual(refutation["solver"], solver)
                self.assertEqual(refutation["route"], "guided")
                self.assertEqual(refutation["witness"], ["[0, 7]"])
                self.replay(refutation, output)
                self.replay_source(refutation)

    def test_accumulator_counterexample_resumes_shallow_search(self):
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp) / "proofs"
            report = self.search(
                output, "--import", "ATPResearch.Benchmark.EquationalRefutationScheduleCases",
                "--solver", "accumulator-counterexample-resumed", "--lean-source",
                "--statement",
                "∀ xs : List Nat, ATPResearch.EquationalNatAccumulatorCases.sumAcc xs 0 = "
                "ATPResearch.EquationalRefutationScheduleCases.sumWithoutTwos xs",
                exit_code=0,
            )
            self.assertEqual(report["result"], "disproved")
            refutation = report["negation_search"]
            self.assertEqual(refutation["solver"], "accumulator-counterexample-resumed")
            self.assertEqual(refutation["route"], "shallow-resumed")
            self.assertEqual(refutation["witness"], ["[2]"])
            self.replay(refutation, output)
            self.replay_source(refutation)

    def test_accumulator_counterexample_follows_a_forwarding_guard(self):
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp) / "proofs"
            report = self.search(
                output, "--import", "ATPResearch.Benchmark.EquationalHelperScreenCases",
                "--solver", "accumulator-counterexample-forwarding", "--lean-source",
                "--statement",
                "∀ xs : List Nat, ATPResearch.EquationalHelperScreenCases.wrappedAcc xs 0 = xs.sum",
                exit_code=0,
            )
            self.assertEqual(report["result"], "disproved")
            refutation = report["negation_search"]
            self.assertEqual(refutation["route"], "guided")
            self.assertEqual(refutation["witness"], ["[0, 7]"])
            self.replay(refutation, output)
            self.replay_source(refutation)

    def test_depth_two_counterexample_exports_compound_witness(self):
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp) / "proofs"
            fixture = "ATPResearch.Benchmark.EquationalExternalRefutationCases"
            namespace = "ATPResearch.EquationalExternalRefutationCases"
            report = self.search(
                output, "--import", fixture,
                "--solver", "accumulator-counterexample-depth-two", "--lean-source",
                "--statement",
                f"∀ xs : List Nat, {namespace}.takePositive xs = xs.filter {namespace}.positive",
                exit_code=0,
            )
            self.assertEqual(report["result"], "disproved")
            refutation = report["negation_search"]
            self.assertEqual(refutation["route"], "depth-two")
            self.assertEqual(refutation["witness"], ["[0, 1]"])
            self.replay(refutation, output)
            self.replay_source(refutation)


if __name__ == "__main__":
    unittest.main()
