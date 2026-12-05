"""Regressions for proof-producing equational search after induction."""

import json
import subprocess
import tempfile
import unittest
from pathlib import Path

from benchmarks.run import ALLOWED_AXIOMS, audit

ROOT = Path(__file__).resolve().parents[1]

SOURCE = """import ATPResearch.Search.Equations

example (left right join : List Nat → List Nat)
    (left_eq : ∀ xs, join xs = left xs) (right_eq : ∀ xs, join xs = right xs)
    (xs : List Nat) : left xs = right xs := by
  fail_if_success simp only [left_eq, right_eq]
  equations_meet []

example (xs ys zs : List Nat) : (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs
  all_goals equations_meet [List.nil_append, List.cons_append]

example (_xs : List Nat) : True := by
  fail_if_success
    have : _xs = 0 :: _xs := by equations_meet []
  trivial

example (xs : List Nat) : xs.reverse.length = xs.length := by
  induction xs
  all_goals equations_meet_defeq [List.reverse_nil, List.reverse_cons,
    List.length_nil, List.length_cons, List.length_append]

example (xs : List Nat) : xs.reverse.length = xs.length := by
  induction xs
  all_goals equations_meet_ranked [List.reverse_nil, List.reverse_cons,
    List.length_nil, List.length_cons, List.length_append]

private def oneFromList : Nat := ([0] : List Nat).length
private def oneFromAdd : Nat := 1 + 0

example (left : Nat → Nat) (h : left 0 = Nat.succ oneFromList) :
    left 0 = Nat.succ oneFromAdd := by
  fail_if_success equations_meet []
  equations_meet_defeq []

example (left right : Nat → Nat) (hl : left 0 = Nat.succ oneFromList)
    (hr : right 0 = Nat.succ oneFromAdd) : left 0 = right 0 := by
  fail_if_success equations_meet []
  equations_meet_defeq []

example (left right : Nat → Nat) (hl : left 0 = Nat.succ oneFromList)
    (hr : right 0 = Nat.succ oneFromAdd) : left 0 = right 0 := by
  equations_meet_ranked []

example (_xs : List Nat) : True := by
  fail_if_success
    have : _xs = 0 :: _xs := by equations_meet_defeq []
  trivial

example (_left _right : Nat → Nat) (_hl : _left 0 = Nat.succ oneFromList)
    (_hr : _right 0 = Nat.succ 2) : True := by
  fail_if_success
    have : _left 0 = _right 0 := by equations_meet_defeq []
  fail_if_success
    have : _left 0 = _right 0 := by equations_meet_ranked []
  trivial
"""

ACCUMULATOR_SOURCE = """import ATPResearch.Search.Equations
import ATPResearch.Benchmark.EquationalAccumulatorCases
import ATPResearch.Benchmark.EquationalCases

open ATPResearch.EquationalCases ATPResearch.EquationalAccumulatorCases

example (t : Tree α) : flattenAcc t [] = flatten t := by
  equations_accumulator t [flatten.eq_1, flatten.eq_2, flattenAcc.eq_1, flattenAcc.eq_2,
    List.nil_append, List.cons_append, List.append_assoc]

example (xs : List α) : xs.reverse = reverseAcc xs [] := by
  equations_accumulator xs [reverseAcc.eq_1, reverseAcc.eq_2, List.reverse_nil,
    List.reverse_cons, List.nil_append, List.cons_append, List.append_assoc]

example (xss : List (List α)) : concatAcc xss [] = xss.flatten ∧ xss = xss := by
  constructor
  · equations_accumulator xss [concatAcc.eq_1, concatAcc.eq_2, List.flatten_nil,
      List.flatten_cons, List.append_assoc, List.append_nil, List.nil_append]
  · rfl

private def extend (acc chunk : List α) := acc ++ chunk

private def wrappedConcat : List (List α) → List α → List α
  | [], acc => acc
  | chunk :: rest, acc => wrappedConcat rest (extend acc chunk)

example (xss : List (List α)) : wrappedConcat xss [] = xss.flatten := by
  equations_accumulator xss [wrappedConcat.eq_1, wrappedConcat.eq_2, extend.eq_1,
    List.flatten_nil, List.flatten_cons, List.append_assoc, List.append_nil, List.nil_append]

example (xss : List (List α)) : xss = xss := by
  fail_if_success
    have : concatAcc xss [] = [] := by
      equations_accumulator xss [concatAcc.eq_1, concatAcc.eq_2, List.append_assoc,
        List.append_nil, List.nil_append]
  rfl

example : concatAcc ([[0]] : List (List Nat)) [] ≠ [] := by decide
"""


class EquationsTest(unittest.TestCase):
    def check_lean(self, text):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "Equations.lean"
            source.write_text(text, encoding="utf-8")
            run = subprocess.run(
                ["lake", "env", "lean", "-t", "0", "-DwarningAsError=true", str(source)],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            return run.stdout

    def test_reverse_rewrites_and_constructor_motives(self):
        output = self.check_lean(SOURCE)
        self.assertIn("atp_equation_work: 3 2 2 2 2", output)
        self.assertRegex(output, r"atp_equation_join: \d+ \d+ \d+ 1 0\b")
        self.assertRegex(output, r"atp_equation_join: \d+ \d+ \d+ 0 1\b")
        self.assertRegex(output, r"atp_equation_rank: [1-9]\d* [1-9]\d* \d+ \d+ \d+")

    def test_accumulator_generalization(self):
        output = self.check_lean(ACCUMULATOR_SOURCE)
        self.assertEqual(output.count("atp_accumulator: suffix"), 2)
        self.assertEqual(output.count("atp_accumulator: prefix"), 2)

    def test_nat_accumulators(self):
        source = """import ATPResearch.Search.Equations
import ATPResearch.Benchmark.EquationalNatAccumulatorCases

open ATPResearch.EquationalNatAccumulatorCases

example (xs : List Nat) : sumAcc xs 0 = xs.sum := by
  equations_accumulator xs [sumAcc.eq_1, sumAcc.eq_2, List.sum_nil, List.sum_cons,
    Nat.add_assoc, Nat.zero_add, Nat.add_zero]

example (xs : List Nat) : xs.prod = productAcc xs 1 := by
  equations_accumulator_simp xs [productAcc.eq_1, productAcc.eq_2, List.prod_nil, List.prod_cons,
    Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.one_mul, Nat.mul_one]

example (n : Nat) : factorialAcc n 1 = factorial n := by
  equations_accumulator_simp n [factorialAcc.eq_1, factorialAcc.eq_2, factorial.eq_1,
    factorial.eq_2, Nat.mul_assoc, Nat.one_mul, Nat.mul_one]

example (xs : List Nat) : xs = xs := by
  fail_if_success
    have : sumAcc xs 0 = xs.length := by
      equations_accumulator_simp xs [sumAcc.eq_1, sumAcc.eq_2, List.length_nil, List.length_cons,
        Nat.add_assoc, Nat.zero_add, Nat.add_zero]
  rfl

example : sumAcc [2] 0 ≠ [2].length := by decide
"""
        output = self.check_lean(source)
        self.assertEqual(output.count("atp_accumulator: prefix"), 2)
        self.assertEqual(output.count("atp_accumulator: suffix"), 1)

    def test_hybrid_accumulator_restores_unsolved_branch(self):
        source = """import ATPResearch.Search.Equations
import ATPResearch.Benchmark.EquationalTreeAccumulatorCases
open ATPResearch.EquationalTreeAccumulatorCases

example (t : Tree) : weightAcc t 0 = bridgedWeight t ∧ t = t := by
  constructor
  · fail_if_success
      equations_accumulator_simp t [weightAcc.eq_1, weightAcc.eq_2, bridgedWeight.eq_1,
        bridgedWeight.eq_2, witness_emptyWeight, witness_zero, Nat.add_assoc,
        Nat.add_zero, Nat.zero_add]
    equations_accumulator_hybrid t [weightAcc.eq_1, weightAcc.eq_2, bridgedWeight.eq_1,
      bridgedWeight.eq_2, witness_emptyWeight, witness_zero, Nat.add_assoc,
      Nat.add_zero, Nat.zero_add]
  · rfl

example : weightAcc (.node .empty 2 .empty) 0 ≠ count (.node .empty 2 .empty) := by decide
"""
        output = self.check_lean(source)
        self.assertEqual(output.count("atp_accumulator_branch: open"), 1)
        self.assertEqual(output.count("atp_accumulator_branch: simp"), 1)

    def test_screening_rejects_invariant_and_preserves_original_goal(self):
        source = """import ATPResearch.Search.Equations
import ATPResearch.Benchmark.EquationalAccumulatorScreenCases
open ATPResearch.EquationalAccumulatorScreenCases

example : addAcc .reset 2 ≠ 2 := by decide
example : appendAcc .reset [0] ≠ [0] := by decide

example (t : Steps) : addAcc t 0 = 0 ∧ True := by
  constructor
  · equations_accumulator_screened t
      [addAcc.eq_1, addAcc.eq_2, addAcc.eq_3, Nat.add_zero, Nat.zero_add] with
      induction t <;> simp_all only [addAcc.eq_1, addAcc.eq_2, addAcc.eq_3, Nat.add_zero]
  · trivial

example (t : Steps) : appendAcc t [] = [] := by
  equations_accumulator_screened t
    [appendAcc.eq_1, appendAcc.eq_2, appendAcc.eq_3, List.append_nil, List.nil_append] with
    induction t <;> simp_all only [appendAcc.eq_1, appendAcc.eq_2, appendAcc.eq_3, List.append_nil]
"""
        output = self.check_lean(source)
        self.assertEqual(output.count("atp_accumulator_screen: 4 2 0 0"), 2)

    def test_directed_screen_probes_nested_constructor_patterns(self):
        source = """import ATPResearch.Search.Equations
import ATPResearch.Benchmark.EquationalDirectedScreenCases
open ATPResearch.EquationalDirectedScreenCases

example : resetAcc (.next (.next .stop)) 0 ≠ marker (.next (.next .stop)) := by decide
example : guardedAcc (.next (.next .stop)) 0 ≠ marker (.next (.next .stop)) := by decide
example : hiddenAcc (.next (.next .stop)) 0 ≠ marker (.next (.next .stop)) := by decide

example (t : Path) : guardedAcc t 0 = guardedAcc t 0 := by
  equations_accumulator_screen_directed t
    [guardedAcc.eq_1, guardedAcc.eq_2, guardedAcc.eq_3, guardedAcc.eq_4, guardedAcc.eq_5,
      Nat.add_zero, Nat.zero_add] with
    rfl
"""
        output = self.check_lean(source)
        self.assertIn("atp_accumulator_screen: 2 2 0 0", output)

    def test_helper_screen_uses_reset_patterns_in_both_guard_polarities(self):
        source = """import ATPResearch.Search.Equations
import ATPResearch.Benchmark.EquationalHelperScreenCases
open ATPResearch.EquationalHelperScreenCases

example : headerAcc [0, 7] 0 ≠ ([0, 7] : List Nat).sum := by decide
example : branchAcc (.fork .empty (.fork .empty .empty)) 0 ≠
    weight (.fork .empty (.fork .empty .empty)) := by decide

example (t : Tree) : branchAcc t 0 = branchAcc t 0 := by
  equations_accumulator_screen_helper t
    [branchAcc.eq_1, branchAcc.eq_2, allowBranch.eq_1, allowBranch.eq_2,
      Nat.add_assoc, Nat.add_zero, Nat.zero_add] with
    rfl
"""
        output = self.check_lean(source)
        self.assertIn("atp_accumulator_screen: 2 2 0 0", output)

    def test_nat_counterexample_transport_preserves_append_orientation(self):
        source = """import ATPResearch.Search.Equations
import ATPResearch.Benchmark.EquationalAccumulatorScreenCases
import ATPResearch.Benchmark.EquationalCommutativeScreenCases

open ATPResearch.EquationalAccumulatorScreenCases in
example (t : Steps) : addAcc t 0 = 0 := by
  equations_accumulator_screen_comm t
    [addAcc.eq_1, addAcc.eq_2, addAcc.eq_3, Nat.add_zero, Nat.zero_add] with
    induction t <;> simp_all only [addAcc.eq_1, addAcc.eq_2, addAcc.eq_3, Nat.add_zero]

open ATPResearch.EquationalCommutativeScreenCases

example : scaleAcc [0] 1 ≠ [0].length + 1 := by decide
example : emitAcc (.push .done) [0] ≠ [0] ++ emit (.push .done) := by decide

example (t : Steps) : emitAcc t [] = emit t := by
  equations_accumulator_screen_comm t
    [emitAcc.eq_1, emitAcc.eq_4, emitAcc_push, emit.eq_1, emit.eq_2, emit.eq_3,
      List.append_nil, List.nil_append, List.cons_append, List.append_assoc] with
    fail "the suffix invariant should close"
"""
        output = self.check_lean(source)
        self.assertIn("atp_accumulator_screen: 1 2 0 0", output)
        self.assertIn("atp_accumulator_transported: 1", output)
        self.assertIn("atp_accumulator_transported: 0", output)
        self.assertIn("atp_accumulator: suffix", output)

    def test_original_reprobe_distinguishes_invariant_and_statement(self):
        source = """import ATPResearch.Search.Equations
import ATPResearch.Benchmark.EquationalAccumulatorScreenCases
import ATPResearch.Benchmark.EquationalHelperScreenCases

open ATPResearch.EquationalHelperScreenCases

example : ¬ (∀ xs : List Nat, headerAcc xs 0 = xs.sum) := by
  equations_refute_accumulator

open ATPResearch.EquationalAccumulatorScreenCases in
example : True := by
  fail_if_success
    have : ¬ (∀ t : Steps, addAcc t 0 = 0) := by equations_refute_accumulator
  fail_if_success
    have : ¬ (∀ t : Steps, appendAcc t [] = []) := by equations_refute_accumulator
  trivial
"""
        output = self.check_lean(source)
        self.assertIn('atp_search_witness ["[0, 7]"]', output)

    def test_staged_refutation_uses_both_routes(self):
        source = """import ATPResearch.Search.Equations
import ATPResearch.Benchmark.EquationalNatAccumulatorCases
import ATPResearch.Benchmark.EquationalHelperScreenCases

open ATPResearch.EquationalNatAccumulatorCases
open ATPResearch.EquationalHelperScreenCases

example : ¬ (∀ xs : List Nat, sumAcc xs 0 = xs.length) := by
  equations_refute_accumulator_staged

example : ¬ (∀ xs : List Nat, headerAcc xs 0 = xs.sum) := by
  equations_refute_accumulator_staged
"""
        output = self.check_lean(source)
        self.assertIn("atp_accumulator_refute_route: shallow", output)
        self.assertIn("atp_accumulator_refute_route: guided", output)

    def test_resumed_refutation_reaches_late_shallow_inputs(self):
        source = """import ATPResearch.Search.Equations
import ATPResearch.Benchmark.EquationalRefutationScheduleCases

open ATPResearch.EquationalNatAccumulatorCases
open ATPResearch.EquationalRefutationScheduleCases

example : ¬ (∀ xs : List Nat, sumAcc xs 0 = sumWithoutTwos xs) := by
  equations_refute_accumulator_resumed

example : ¬ (∀ xs : List Nat, xs.sum = sumWithoutTwos xs) := by
  equations_refute_accumulator_resumed
"""
        output = self.check_lean(source)
        self.assertEqual(output.count("atp_accumulator_refute_route: shallow-resumed"), 2)
        self.assertEqual(output.count("atp_refutation_tail_work: 2 "), 2)
        self.assertEqual(output.count('atp_search_witness ["[2]"]'), 2)

    def test_forwarding_guard_exposes_a_deep_witness(self):
        source = """import ATPResearch.Search.Equations
import ATPResearch.Benchmark.EquationalForwardingGuardCases

open ATPResearch.EquationalForwardingGuardCases

example : forwardAcc (.tick (.pass (.tick .stop))) 0 ≠ ticks (.tick (.pass (.tick .stop))) := by
  decide

example : ¬ (∀ t : Tape, forwardAcc t 0 = ticks t) := by
  equations_refute_accumulator_forwarding
"""
        output = self.check_lean(source)
        self.assertIn("atp_accumulator_refute_route: guided", output)
        self.assertIn("atp_accumulator_refute: 1 3", output)

    def check_equation_oracle(self, suite, oracle_name):
        manifest = ROOT / f"benchmarks/data/equational-{suite}-validation.json"
        cases = json.loads(manifest.read_text(encoding="utf-8"))
        oracle = ROOT / f"benchmarks/oracles/{oracle_name}.lean"
        lines = [oracle.read_text(encoding="utf-8")]
        names = []
        for i, case in enumerate(cases):
            name = f"oracle_case_{i}"
            names.append(name)
            self.assertIn(case["expected"], ("true", "false"))
            statement = case["statement"]
            if case["expected"] == "false":
                statement = f"¬ ({statement})"
            lines.append(f"theorem {name} : {statement} := {oracle_name}Oracle.{case['oracle']}")
            lines.append(f"#print axioms {name}")
        output = self.check_lean("\n".join(lines))
        for name in names:
            axioms = audit(output, name)
            self.assertIsNotNone(axioms, output)
            self.assertLessEqual(set(axioms), ALLOWED_AXIOMS)

    def test_external_refutation_manifest_matches_checked_oracle(self):
        self.check_equation_oracle("external-refutation", "ExternalRefutation")

    def test_array_prefix_manifest_matches_checked_oracle(self):
        self.check_equation_oracle("array-prefix", "ArrayPrefix")

    def test_option_offset_manifest_matches_checked_oracle(self):
        self.check_equation_oracle("option-offset", "OptionOffset")

    def test_option_offset_proves_first_index_by_fusion_and_cases(self):
        source = """import ATPResearch.Search.Equations
import ATPResearch.Benchmark.EquationalExternalRefutationCases

open ATPResearch.EquationalExternalRefutationCases

example (xs : List Nat) : firstIndexAux xs 0 = firstIndex xs ∧ True := by
  constructor
  · equations_option_offset xs [firstIndexAux.eq_1, firstIndexAux.eq_2, firstIndex.eq_1,
      firstIndex.eq_2, Nat.add_assoc, Nat.add_zero, Nat.zero_add]
  · trivial

example (xs : List Nat) : firstIndexAux xs 0 = firstIndex xs := by
  equations_option_offset_cases xs [firstIndexAux.eq_1, firstIndexAux.eq_2, firstIndex.eq_1,
    firstIndex.eq_2, Nat.add_assoc, Nat.add_zero, Nat.zero_add]
"""
        output = self.check_lean(source)
        self.assertEqual(output.count("atp_option_offset: fusion"), 1)
        self.assertEqual(output.count("atp_option_offset: cases"), 1)

    def test_array_prefix_infers_when_original_list_is_needed(self):
        source = """import ATPResearch.Search.Equations
import ATPResearch.Benchmark.EquationalExternalRefutationCases
import ATPResearch.Benchmark.EquationalArrayPrefixCases

open ATPResearch.EquationalExternalRefutationCases ATPResearch.EquationalArrayPrefixCases

example (xs : List Nat) : takePositive xs = xs.takeWhile positive := by
  fail_if_success equations_array_view xs [takePositive.eq_1, takePositiveAux.eq_1,
    takePositiveAux.eq_2, List.takeWhile_nil, List.takeWhile_cons]
  equations_array_prefix xs [takePositive.eq_1, takePositiveAux.eq_1,
    takePositiveAux.eq_2, List.takeWhile_nil, List.takeWhile_cons]

example (xs : List α) : copied xs = xs ∧ xs = xs := by
  constructor
  · equations_array_prefix xs [copied.eq_1, copyAux.eq_1, copyAux.eq_2]
  · rfl

example (xs : List Nat) : xs.takeWhile small = takeSmall xs := by
  equations_array_view xs [takeSmall.eq_1, takeSmallAux.eq_1, takeSmallAux.eq_2,
    List.takeWhile_nil, List.takeWhile_cons]

example : True := by
  fail_if_success
    have : ∀ xs : List Nat, takeSmall xs = xs.filter small := by
      intro xs
      equations_array_prefix xs [takeSmall.eq_1, takeSmallAux.eq_1, takeSmallAux.eq_2,
        List.filter_nil, List.filter_cons]
  trivial
"""
        output = self.check_lean(source)
        self.assertEqual(output.count("atp_array_prefix: relational"), 2)
        self.assertEqual(output.count("atp_array_prefix: view"), 1)

    def test_depth_two_refutation_checks_mixed_compound_inputs(self):
        source = """import ATPResearch.Search.Equations
import ATPResearch.Benchmark.EquationalExternalRefutationCases

open ATPResearch.EquationalExternalRefutationCases

example : ¬ (∀ xs : List Nat, takePositive xs = xs.filter positive) := by
  equations_refute_accumulator_depth_two

example : ¬ (∀ t : SExp, fringe t = (fringe t).reverse) := by
  equations_refute_accumulator_depth_two
"""
        output = self.check_lean(source)
        self.assertEqual(output.count("atp_accumulator_refute_route: depth-two"), 2)
        self.assertEqual(output.count("atp_refutation_depth_work: 1 "), 2)
        self.assertIn('atp_search_witness ["[0, 1]"]', output)


if __name__ == "__main__":
    unittest.main()
