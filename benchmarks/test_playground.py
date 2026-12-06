"""End-to-end tests for user-facing search and proof replay (requires lake build)."""

import json
import re
import shlex
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

from atp import DEFAULT_TIMEOUT, search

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
            text=True, capture_output=True, timeout=4 * DEFAULT_TIMEOUT,
        )
        self.assertEqual(result.returncode, exit_code, result.stdout + result.stderr)
        return json.loads(result.stdout)

    def replay(self, found, output):
        certificate = Path(found["certificate"])
        self.assertEqual(certificate.parent.parent, output)
        self.assertEqual(certificate.stat().st_size, found["verification"]["certificate_bytes"])
        replay = subprocess.run(found["replay_command"], cwd=ROOT, capture_output=True,
                                text=True, timeout=DEFAULT_TIMEOUT)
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
            replay = subprocess.run(source["command"], cwd=ROOT, capture_output=True,
                                    text=True, timeout=DEFAULT_TIMEOUT)
            self.assertEqual(replay.returncode, 0, replay.stdout + replay.stderr)
            self.assertIn("'atp_proof'", replay.stdout)
        finally:
            hidden_certificate.rename(certificate)

    def test_readme_cli_examples(self):
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        commands = re.findall(r"^```sh\n(python3 atp\.py .*?)\n^```$", readme, re.MULTILINE | re.DOTALL)
        expected = [
            ("proved", "statement_search"),
            ("disproved", "negation_search"),
            ("disproved", "negation_search"),
            ("inconclusive", None),
        ]
        self.assertEqual(len(commands), len(expected))
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp)
            for command, (result, polarity) in zip(commands, expected):
                with self.subTest(command=command):
                    options = shlex.split(command.replace("\\\n", ""))[2:]
                    report = self.search(output, *options, exit_code=int(polarity is None))
                    self.assertEqual(report["result"], result)
                    if polarity is None:
                        for side in ("statement_search", "negation_search"):
                            self.assertTrue(Path(report[side]["conditional"]["certificate"]).is_file())
                    else:
                        found = report[polarity]
                        self.assertTrue(Path(found["certificate"]).is_file())
                        if "--lean-source" in options:
                            self.assertEqual(found["proof_source"]["status"], "verified")
                            self.assertTrue(Path(found["proof_source"]["file"]).is_file())

    def test_nat_square_expansion_saves_verified_source(self):
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp)
            report = self.search(
                output, "--lean-source", "--statement", "∀ n : Nat, (n+1)^2 = n^2 + 2*n + 1",
                exit_code=0,
            )
            self.assertEqual(report["result"], "proved")
            self.replay_source(report["statement_search"])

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
                (f"{namespace}.Known ∨ {namespace}.Other", None),
                (f"{namespace}.Other ∨ {namespace}.Known", "disjunction-library"),
                (f"{namespace}.Known ∨ {namespace}.Other", "disjunction-direct"),
                (f"{namespace}.Other ∨ {namespace}.Known", "disjunction-direct"),
            )
            for statement, solver in cases:
                with self.subTest(statement=statement, solver=solver):
                    options = ("--solver", solver) if solver else ()
                    report = self.search(output, "--import", module, "--statement", statement,
                                         *options, exit_code=0)
                    found = report["statement_search"]
                    self.assertEqual(report["result"], "proved")
                    self.assertEqual(found["solver"], solver or "disjunction-library")
                    self.replay(found, output)

    def test_lookup_memory_abort_allows_later_requested_solver(self):
        attempted = []

        def worker(source, _timeout):
            attempted.append(source.read_text(encoding="utf-8"))
            if "atp_disjunction_library" in attempted[-1]:
                return -6, "lean::memory_exception: excessive memory consumption", 0.1
            return 1, ('{"data":"atp_tactic_work: 0 0","severity":"information"}\n'
                       'atp_search_exhausted'), 0.1

        args = SimpleNamespace(solver=["disjunction-library", "omega"],
                               heartbeats=200_000, timeout=30, max_nat=0)
        with tempfile.TemporaryDirectory() as temp, patch("atp.run_lean", side_effect=worker):
            result = search({"statement": "False ∨ False", "imports": []}, args, Path(temp))
        self.assertEqual(result["status"], "resource_limit")
        self.assertIn("memory limit", result["lookup_attempts"][0]["diagnostic"])
        self.assertEqual(len(attempted), 3)
        self.assertNotIn('"omega"', attempted[1])
        self.assertIn('"omega"', attempted[2])
        self.assertIn("maxHeartbeats 150000", attempted[2])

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
