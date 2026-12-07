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
CLOCK = "Helianthus.Benchmark.MutualNatPeriodicCases"
PERIODIC = ["--import", CLOCK, "--solver", "induct-auto-periodic-table"]
TRUE_TARGET = "∀ n : Nat, Helianthus.MutualNatPeriodicCases.nextPhase n = (n % 3 + 1) % 3"
FALSE_TARGET = "∀ n : Nat, Helianthus.MutualNatPeriodicCases.drift n = n % 3"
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
            fixture = "Helianthus.Benchmark.MutualNatLiftedModulusCases"
            target = (
                "∀ n : Nat, Helianthus.MutualNatLiftedModulusCases.choose n % 3 = "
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

    def test_residue_discharge_exports_complete_replayable_proof(self):
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp)
            report = self.search(
                output, "--solver", "rfl", "--discharge-residues", "--statement", CONDITIONAL_TARGET,
                exit_code=0,
            )
            proof = report["statement_search"]
            self.assertEqual(report["result"], "proved")
            self.assertEqual(proof["discovery"], "residue_discharge")
            self.replay(proof, output)

    def test_existential_residue_discharge_exports_replayable_refutation(self):
        statement = CONDITIONAL_TARGET.replace("% 3 ≠ 2", "% 3 ≠ 1")
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp)
            report = self.search(
                output, "--solver", "rfl", "--max-nat", "0", "--discharge-residues",
                "--statement", statement, exit_code=0,
            )
            proof = report["negation_search"]
            self.assertEqual(report["result"], "disproved")
            self.assertEqual(proof["discovery"], "residue_discharge")
            self.replay(proof, output)

    def test_alternative_residue_condition_replays_refutation(self):
        statement = "(∀ n : Nat, n^2 % 11 ≠ 3) ∧ (∀ n : Nat, 0 + n = n)"
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp)
            report = self.search(
                output, "--solver", "rfl", "--max-nat", "0", "--residue-alternative",
                "--statement", statement, exit_code=0,
            )
            proof = report["negation_search"]
            self.assertEqual(report["result"], "disproved")
            self.assertTrue(proof["residue_alternative"]["verified_condition"])
            self.assertEqual(proof["discovery"], "residue_discharge")
            self.replay(proof, output)

    def test_residue_screen_preserves_impossible_verified_fallback(self):
        statement = "(∀ n : Nat, (n*n) % 4 ≠ 3) ∧ (∀ n : Nat, (n*n) % 17 ≠ 3) ∧ (∀ n : Nat, 0 + n = n)"
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp)
            report = self.search(
                output, "--solver", "rfl", "--max-nat", "0", "--residue-feasibility",
                "--statement", statement, exit_code=1,
            )
            negation = report["negation_search"]
            self.assertEqual(report["statement_search"]["residue_feasibility"], "unknown")
            self.assertEqual(negation["residue_feasibility"], "impossible")
            self.replay(negation["conditional"], output)

    def test_library_lookup_reuses_untagged_theorem_on_either_disjunct(self):
        module = "Helianthus.Benchmark.LibraryLookupCases"
        namespace = "Helianthus.LibraryLookupCases"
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
                    self.assertEqual(found["solver"], solver or "library-direct")
                    self.replay(found, output)

    def test_library_lookup_proves_standalone_theorem_and_conjunction(self):
        module = "Helianthus.Benchmark.LibraryLookupCases"
        known = "Helianthus.LibraryLookupCases.Known"
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp)
            for statement in (known, f"{known} ∧ 1 = 1", f"True → ({known} ∧ {known})", f"{known} ↔ True"):
                with self.subTest(statement=statement):
                    report = self.search(output, "--import", module, "--statement", statement, exit_code=0)
                    self.assertEqual(report["result"], "proved")
                    self.assertEqual(report["statement_search"]["solver"], "library-direct")
                    self.replay(report["statement_search"], output)
            disabled = self.search(output, "--import", module, "--statement", known,
                                   "--no-library-lookup", exit_code=1)
            self.assertFalse(disabled["library_lookup"])
            self.assertFalse(set(disabled["solvers"]) & {"library-direct", "disjunction-direct", "disjunction-library"})
            other = "Helianthus.LibraryLookupCases.Other"
            partial = self.search(output, "--import", module, "--statement", f"{known} ∧ {other}",
                                  "--solver", "library-direct", exit_code=1)
            condition = partial["statement_search"]["conditional"]
            self.assertEqual(condition["condition"], other)
            self.assertEqual(condition["solver"], "library conjunction")
            self.replay(condition, output)

    def test_library_application_discharges_a_symbolic_premise(self):
        module = "Helianthus.Benchmark.LibraryLookupCases"
        statement = "∀ n : Nat, n ≤ 4 → Helianthus.LibraryLookupCases.UnderBound n"
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp)
            report = self.search(output, "--import", module, "--statement", statement,
                                 "--solver", "library-premises", exit_code=0)
            proof = report["statement_search"]
            self.assertEqual(proof["solver"], "library-premises")
            self.assertEqual(proof["library_bridge"], "Helianthus.LibraryLookupCases.underBound")
            self.replay(proof, output)

    def test_lookup_gate_keeps_quantified_disjunction_and_skips_its_negation(self):
        module = "Helianthus.Benchmark.LibraryLookupCases"
        namespace = "Helianthus.LibraryLookupCases"
        options = ("--import", module, "--solver", "disjunction-direct",
                   "--statement", f"∀ _ : Bool, {namespace}.Other ∨ {namespace}.Known")
        with tempfile.TemporaryDirectory() as temp:
            report = self.search(Path(temp), *options, exit_code=0)
            ungated = self.search(Path(temp), *options, "--no-gate-lookup", exit_code=0)
        positive, negative = report["statement_search"], report["negation_search"]
        self.assertTrue(report["gate_lookup"])
        self.assertEqual(positive["status"], "verified")
        self.assertEqual(positive["lookup_shape"], "disjunction")
        self.assertEqual(negative["lookup_shape"], "other")
        self.assertEqual(negative["lookup_workers_skipped"], 1)
        self.assertNotIn("lookup_attempts", negative)
        self.assertFalse(ungated["gate_lookup"])
        self.assertEqual(len(ungated["negation_search"]["lookup_attempts"]), 1)

    def test_lookup_memory_abort_allows_later_requested_solver(self):
        attempted = []

        def worker(source, _timeout):
            attempted.append(source.read_text(encoding="utf-8"))
            if "atp_disjunction_library" in attempted[-1]:
                return -6, "lean::memory_exception: excessive memory consumption", 0.1
            return 1, ('{"data":"atp_tactic_work: 0 0","severity":"information"}\n'
                       'atp_search_exhausted'), 0.1

        args = SimpleNamespace(solver=["disjunction-library", "omega"], gate_lookup=True,
                               heartbeats=200_000, timeout=30, max_nat=0)
        with tempfile.TemporaryDirectory() as temp, patch("atp.run_lean", side_effect=worker):
            result = search({"statement": "False ∨ False", "imports": []}, args, Path(temp))
        self.assertEqual(result["status"], "resource_limit")
        self.assertEqual(result["lookup_shape"], "unknown")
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
                    output, "--import", "Helianthus.Benchmark.EquationalHelperScreenCases",
                    "--solver", solver, "--lean-source",
                    "--statement",
                    "∀ xs : List Nat, Helianthus.EquationalHelperScreenCases.headerAcc xs 0 = xs.sum",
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
                output, "--import", "Helianthus.Benchmark.EquationalRefutationScheduleCases",
                "--solver", "accumulator-counterexample-resumed", "--lean-source",
                "--statement",
                "∀ xs : List Nat, Helianthus.EquationalNatAccumulatorCases.sumAcc xs 0 = "
                "Helianthus.EquationalRefutationScheduleCases.sumWithoutTwos xs",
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
                output, "--import", "Helianthus.Benchmark.EquationalHelperScreenCases",
                "--solver", "accumulator-counterexample-forwarding", "--lean-source",
                "--statement",
                "∀ xs : List Nat, Helianthus.EquationalHelperScreenCases.wrappedAcc xs 0 = xs.sum",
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
            fixture = "Helianthus.Benchmark.EquationalExternalRefutationCases"
            namespace = "Helianthus.EquationalExternalRefutationCases"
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
