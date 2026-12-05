#!/usr/bin/env python3
"""Run one kernel-checked Lean process per benchmark case and baseline."""

import argparse
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import tempfile
import textwrap
import time
from pathlib import Path

if __package__:
    from .protected import verify
else:
    from protected import verify

ROOT = Path(__file__).resolve().parents[1]
BASELINES = {name: f"intros\n    {name}" for name in ("aesop", "omega", "grind")}
SOLVERS = {
    "horn-tabled": "intros\n    horn_tabled",
    "horn-saturate": "intros\n    horn_saturate",
    "horn-demand": "intros\n    horn_demand",
}
FINITE_SET_SOLVERS = {
    "finite-set-select": "finite_set_select",
    "finite-set-aesop": "simp only [List.subset_def, List.mem_append] at *\n    intros\n    aesop",
    "finite-set-grind": "simp only [List.subset_def, List.mem_append] at *\n    intros\n    grind",
}
INT_DIVISIBILITY_SOLVERS = {
    "int-divisibility-quotient": "intros\n    integer_divisibility",
    "int-divisibility-omega": BASELINES["omega"],
    "int-divisibility-grind": BASELINES["grind"],
}
ALGEBRA_COUNTERMODEL_SOLVERS = {
    "algebra-demand": "algebra_countermodel",
    "algebra-total": "algebra_countermodel_total",
}
INDUCTION_SOLVERS = {
    "induct-fixed": "induct_fixed",
    "induct-all": "induct_all",
    "induct-guided": "induct_guided",
    "induct-abstract": "induct_abstract",
    "induct-equations": "induct_equations",
    "induct-auto": "induct_auto",
    "induct-auto-context": "induct_auto_context",
    "induct-auto-wrappers": "induct_auto_wrappers",
    "induct-auto-split": "induct_auto_split",
    "induct-auto-joint": "induct_auto_joint",
    "induct-auto-joint-omega": "induct_auto_joint_omega",
    "induct-auto-offsets": "induct_auto_offsets",
    "induct-auto-affine": "induct_auto_affine",
    "induct-auto-affine-two": "induct_auto_affine_two",
    "induct-auto-mixed": "induct_auto_mixed",
    "induct-auto-exact-reuse": "induct_auto_exact_reuse",
    "induct-auto-normalize": "induct_auto_normalize",
    "induct-auto-narrow": "induct_auto_narrow",
    "induct-auto-joint-first": "induct_auto_joint_first",
    "induct-auto-cancel": "induct_auto_cancel",
    "induct-auto-root": "induct_auto_root",
    "induct-auto-root-unfold": "induct_auto_root_unfold",
    "induct-auto-root-rewrite": "induct_auto_root_rewrite",
    "induct-auto-root-composed": "induct_auto_root_composed",
    "induct-auto-root-early": "induct_auto_root_early",
    "induct-auto-periodic": "induct_auto_periodic",
    "induct-auto-periodic-table": "induct_auto_periodic_table",
    "induct-auto-periodic-packed": "induct_auto_periodic_packed",
    "induct-auto-periodic-packed-let": "induct_auto_periodic_packed_let",
    "induct-auto-periodic-packed-forward": "induct_auto_periodic_packed_forward",
    "induct-auto-periodic-zero": "induct_auto_periodic_zero",
    "induct-auto-periodic-guards": "induct_auto_periodic_guards",
    "induct-auto-periodic-history": "induct_auto_periodic_history",
    "induct-auto-periodic-history-table": "induct_auto_periodic_history_table",
    "induct-auto-periodic-two-base": "induct_auto_periodic_two_base",
    "induct-auto-periodic-remainder": "induct_auto_periodic_remainder",
    "induct-auto-periodic-polynomial": "induct_auto_periodic_polynomial",
    "induct-auto-periodic-conditional": "induct_auto_periodic_conditional",
    "induct-auto-periodic-recursive-guard": "induct_auto_periodic_recursive_guard",
    "induct-auto-periodic-lifted-modulus": "induct_auto_periodic_lifted_modulus",
    "induct-functional": "fun_induction",
    "induct-mutual-functional": "mutual_induct",
    "induct-mutual-residue": "mutual_induct",
    "induct-auto-probe": "induct_auto_probe",
    "induct-auto-symbolic": "induct_auto_symbolic",
}
EQUATION_SOLVERS = {
    "equations-meet": "equations_meet",
    "equations-forward": "equations_forward",
    "equations-simp": "simp only",
    "equations-grind": "grind only",
    "equations-meet-defeq": "equations_meet_defeq",
    "equations-meet-ranked": "equations_meet_ranked",
    "equations-accumulator": "equations_accumulator",
    "equations-accumulator-simp": "equations_accumulator_simp",
    "equations-accumulator-hybrid": "equations_accumulator_hybrid",
    "equations-array-prefix": "equations_array_prefix",
    "equations-array-view": "equations_array_view",
    "equations-option-offset": "equations_option_offset",
    "equations-option-offset-cases": "equations_option_offset_cases",
    "equations-accumulator-screened": "equations_accumulator_screened",
    "equations-accumulator-screen-short": "equations_accumulator_screen_short",
    "equations-accumulator-screen-directed": "equations_accumulator_screen_directed",
    "equations-accumulator-screen-helper": "equations_accumulator_screen_helper",
    "equations-accumulator-screen-comm": "equations_accumulator_screen_comm",
    "equations-refute-accumulator": "equations_refute_accumulator",
    "equations-refute-shallow": "equations_refute_shallow",
    "equations-refute-staged": "equations_refute_accumulator_staged",
    "equations-refute-resumed": "equations_refute_accumulator_resumed",
    "equations-refute-forwarding": "equations_refute_accumulator_forwarding",
    "equations-refute-depth-two": "equations_refute_accumulator_depth_two",
}
EQUATION_REFUTERS = {
    "equations-refute-accumulator", "equations-refute-shallow",
    "equations-refute-staged", "equations-refute-resumed", "equations-refute-forwarding",
    "equations-refute-depth-two",
}
EQUATION_SUITES = {
    "equational", "equational-external", "equational-join", "equational-accumulator",
    "equational-nat-accumulator", "equational-tree-accumulator", "equational-accumulator-screen",
    "equational-accumulator-directed",
    "equational-accumulator-helper",
    "equational-accumulator-comm",
    "equational-refutation-schedule",
    "equational-forwarding-guard",
    "equational-external-refutation",
    "equational-array-prefix",
    "equational-option-offset",
}
ACCUMULATOR_SCREENS = {
    "equations-accumulator-screened",
    "equations-accumulator-screen-short",
    "equations-accumulator-screen-directed",
    "equations-accumulator-screen-helper",
    "equations-accumulator-screen-comm",
}
EQUATION_INDUCTION_FALLBACKS = {
    "equations-accumulator": "equations-meet-defeq",
    "equations-accumulator-simp": "equations-simp",
    "equations-accumulator-hybrid": "equations-meet-defeq",
    "equations-array-prefix": "equations-meet-defeq",
    "equations-array-view": "equations-meet-defeq",
    "equations-option-offset": "equations-meet-defeq",
    "equations-option-offset-cases": "equations-meet-defeq",
    **dict.fromkeys(ACCUMULATOR_SCREENS, "equations-meet-defeq"),
}
ACCUMULATOR_SCREEN_COUNTERS = ("instances", "refuted", "capped", "induction_trials")
EQUATION_COUNTERS = ("states", "expanded", "attempts", "proof_steps", "reverse_steps")
EQUATION_JOIN_COUNTERS = ("checks", "cache_hits", "capped", "endpoint_meets", "interior_meets")
EQUATION_RANK_COUNTERS = ("reductions", "reused_shapes", "capped", "deferred_pairs", "probe_raw")
HORN_COUNTERS = (
    "input_rules", "selected_rules", "agenda_pops", "derived_atoms", "premise_events", "demand_pops",
)
INDUCTION_COUNTERS = (
    "attempts", "parameters", "suggested", "final_generalized", "abstracted", "equation_attempts",
)
JOINT_SOLVERS = {
    "induct-auto-joint", "induct-auto-joint-omega", "induct-auto-offsets",
    "induct-auto-affine", "induct-auto-affine-two", "induct-auto-mixed", "induct-auto-exact-reuse",
    "induct-auto-probe", "induct-auto-symbolic", "induct-auto-normalize", "induct-auto-narrow",
    "induct-auto-joint-first", "induct-auto-cancel", "induct-auto-root", "induct-auto-root-unfold",
    "induct-auto-root-rewrite", "induct-auto-root-composed", "induct-auto-root-early", "induct-auto-periodic",
    "induct-auto-periodic-table", "induct-auto-periodic-packed", "induct-auto-periodic-packed-let",
    "induct-auto-periodic-packed-forward",
    "induct-auto-periodic-zero", "induct-auto-periodic-guards", "induct-auto-periodic-history",
    "induct-auto-periodic-history-table",
    "induct-auto-periodic-two-base",
    "induct-auto-periodic-remainder",
    "induct-auto-periodic-polynomial",
    "induct-auto-periodic-conditional",
    "induct-auto-periodic-recursive-guard",
    "induct-auto-periodic-lifted-modulus",
}
AUTO_INDUCTION_SOLVERS = {
    "induct-auto", "induct-auto-context", "induct-auto-wrappers", "induct-auto-split", *JOINT_SOLVERS,
}
MUTUAL_BASELINES = {"induct-mutual-functional", "induct-mutual-residue"}
AUTO_COUNTERS = ("eligible", "attempts", "winner_context_index", "inferred_heads")
MUTUAL_INDUCTION_FIXTURES = {
    "induction-external-nat": "ExternalNatCases",
    "induction-mutual-nat": "MutualNatValidationCases",
    "induction-mutual-nat-delayed": "MutualNatDelayedCases",
    "induction-mutual-nat-early": "MutualNatEarlyCases",
    "induction-mutual-nat-periodic": "MutualNatPeriodicCases",
}
VALIDATION_FIXTURES = {
    "equational-refutation-schedule": "EquationalRefutationScheduleCases",
    "equational-forwarding-guard": "EquationalForwardingGuardCases",
    "equational-external-refutation": "EquationalExternalRefutationCases",
    "equational-array-prefix": "EquationalArrayPrefixCases",
    "equational-option-offset": "EquationalOptionOffsetCases",
    "equational-accumulator-comm": "EquationalCommutativeScreenCases",
    "equational-accumulator-directed": "EquationalDirectedScreenCases",
    "equational-accumulator-helper": "EquationalHelperScreenCases",
    "equational-accumulator-screen": "EquationalAccumulatorScreenCases",
    "equational-accumulator": "EquationalAccumulatorCases",
    "equational-external": "EquationalCases",
    "equational-join": "EquationalJoinCases",
    "equational-nat-accumulator": "EquationalNatAccumulatorCases",
    "equational-tree-accumulator": "EquationalTreeAccumulatorCases",
    "induction-external": "MiniCodePropsCases",
    "induction-mutual-nat-transition": "MutualNatTransitionCases",
    "induction-mutual-nat-sampling": "MutualNatSamplingCases",
    "induction-mutual-nat-guards": "MutualNatGuardCases",
    "induction-mutual-nat-history": "MutualNatHistoryCases",
    "induction-mutual-nat-history-eight": "MutualNatHistoryEightCases",
    "induction-mutual-nat-two-base": "MutualNatTwoBaseCases",
    "induction-mutual-nat-remainder": "MutualNatRemainderCases",
    "induction-mutual-nat-product": "MutualNatProductCases",
    "induction-mutual-nat-conditional": "MutualNatConditionalCases",
    "induction-mutual-nat-recursive-guard": "MutualNatRecursiveGuardCases",
    "induction-mutual-nat-lifted-modulus": "MutualNatLiftedModulusCases",
    **MUTUAL_INDUCTION_FIXTURES,
}
INDUCTION_FIXTURES = {
    "equational": "EquationalCases",
    "induction": "InductionCases",
    "induction-auto": "InductionCases",
    "induction-transfer": "InductionTransferCases",
    "induction-joint": "JointInductionCases",
    "induction-offset": "JointOffsetCases",
    "induction-affine": "JointAffineCases",
    "induction-representation": "JointMixedCases",
    "induction-exact": "JointExactCases",
    "induction-probe": "JointProbeCases",
    "induction-symbolic": "JointSymbolicCases",
    "induction-normalization": "JointNormalizationCases",
    "induction-successor": "JointSuccessorCases",
    "induction-schedule": "JointScheduleCases",
    "induction-cancellation": "JointCancellationCases",
    "induction-root": "JointRootCases",
    "induction-helper": "JointHelperCases",
    "induction-conversion": "JointConversionCases",
    **VALIDATION_FIXTURES,
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
HEARTBEATS = 200_000


def audit(output, theorem="atp_benchmark"):
    if f"'{theorem}' does not depend on any axioms" in output:
        return []
    match = re.search(rf"'{re.escape(theorem)}' depends on axioms: \[([^\]]*)\]", output)
    if match is None:
        return None
    return sorted(name.strip() for name in match[1].split(","))


def evaluate(
    statement, tactic, timeout, directory, collect_aesop_stats=False, include_horn=False,
    induction_fixture=None, include_joint=False, verify_proof=False, include_equations=False,
    include_finite_set=False, include_int_divisibility=False, include_algebra_countermodel=False,
):
    source = directory / "Case.lean"
    metrics = directory / "rss"
    stats = directory / "aesop.jsonl"
    stats.unlink(missing_ok=True)
    certificate = directory / "exported.json"
    instrumentation = (
        f"set_option aesop.stats.file {json.dumps(str(stats))}\n"
        if collect_aesop_stats else ""
    )
    extra_imports = 'import ATPResearch.Search.Horn\n' if include_horn else ''
    if include_equations:
        extra_imports += 'import ATPResearch.Search.Equations\n'
    if include_finite_set:
        extra_imports += 'import ATPResearch.Search.FiniteSet\n'
    if include_int_divisibility:
        extra_imports += 'import ATPResearch.Search.IntDivisibility\n'
    if include_algebra_countermodel:
        extra_imports += 'import ATPResearch.Search.AlgebraCountermodel\n'
    if verify_proof:
        extra_imports += 'import ATPResearch.Benchmark.Export\n'
        certificate.unlink(missing_ok=True)
    export = f'#atp_export atp_benchmark {json.dumps(str(certificate))}\n' if verify_proof else ""
    if include_joint:
        extra_imports += 'import ATPResearch.Search.JointInduction\n'
    if induction_fixture:
        extra_imports += (
            'import ATPResearch.Search.Induction\n'
            f'import ATPResearch.Benchmark.{induction_fixture}\n'
            f'open ATPResearch.{induction_fixture}\n'
            'set_option linter.unusedSimpArgs false\n'
        )
    # Generated cleanup scripts use the same sequencing for zero, one, or many goals.
    theorem_options = (
        "set_option linter.unreachableTactic false in\n"
        "set_option linter.unnecessarySeqFocus false in\n"
        if induction_fixture in VALIDATION_FIXTURES.values() else ""
    )
    if include_finite_set:
        theorem_options += 'set_option linter.unusedSimpArgs false in\n'
    source.write_text(
        'import Aesop\n'
        'import ATPResearch.Benchmark.Profile\n'
        f'{extra_imports}'
        f'set_option maxHeartbeats {HEARTBEATS}\n'
        f'{instrumentation}'
        f'{theorem_options}'
        f'theorem atp_benchmark : {statement} := by\n  atp_profile\n    {tactic}\n'
        '#print axioms atp_benchmark\n'
        'run_cmd do\n'
        '  let .thmInfo theoremInfo ← Lean.getConstInfo `atp_benchmark\n'
        '    | throwError "expected a theorem"\n'
        '  Lean.logInfo m!"atp_proof_nodes: {theoremInfo.value.sizeWithoutSharing}"\n'
        f'{export}',
        encoding="utf-8",
    )
    metrics.unlink(missing_ok=True)
    command = [
        "/usr/bin/time", "-f", "%M", "-o", str(metrics),
        "lake", "env", "lean", "-DwarningAsError=true", str(source),
    ]
    start = time.perf_counter()
    with subprocess.Popen(
        command, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        text=True, start_new_session=True,
    ) as process:
        try:
            output, _ = process.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.communicate()
            return {
                "status": "timeout", "seconds": time.perf_counter() - start,
                "peak_rss_kib": None, "axioms": None,
                "proof_nodes": None, "aesop_tree_goals": None,
                "aesop_rule_attempts": None, "tactic_heartbeats_raw": None, "tactic_seconds": None,
                "horn_work": None, "equation_work": None, "equation_join_work": None, "equation_rank_work": None,
                "finite_set_work": None,
                "int_divisibility_work": None,
                "algebra_work": None, "algebra_countermodel": None, "algebra_cost": None,
                "induction_work": None, "auto_induction_work": None,
                "retained_secondary_splits": None, "retained_split_goals": None,
                "joint_work": None, "offset_work": None, "affine_work": None, "relative_companions": None,
                "probe_work": None, "symbolic_work": None, "normalization_work": None, "successor_work": None,
                "schedule_work": None, "cancellation_work": None, "root_work": None, "helper_work": None,
                "periodic_work": None, "periodic_proof": None, "periodic_check": None,
                "periodic_sampling": None,
                "periodic_preparation": None, "periodic_lift": None,
                "verification": None,
            }
    elapsed = time.perf_counter() - start
    axioms = audit(output)
    proof_nodes = re.search(r"\batp_proof_nodes: ([0-9]+)\s*$", output, re.MULTILINE)
    tactic_work = re.search(r"\batp_tactic_work: ([0-9]+) ([0-9]+)\s*$", output, re.MULTILINE)
    horn_work = re.search(r"\batp_horn_work: ((?:[0-9]+ ){5}[0-9]+)\s*$", output, re.MULTILINE)
    finite_set_work = re.findall(r"\batp_finite_set: (\d+) (\d+) (\d+)\s*$", output, re.MULTILINE)
    int_divisibility_work = re.search(r"\batp_integer_divisibility: (\d+) (\d+) (\d+) (\d+)\s*$", output, re.MULTILINE)
    algebra_work = re.search(r"\batp_algebra_work: (\d+) (\d+)\s*$", output, re.MULTILINE)
    algebra_cost = re.search(r"\batp_algebra_cost: (\d+) (\d+)\s*$", output, re.MULTILINE)
    algebra_model = re.search(r"\batp_algebra_countermodel: (\{[^\n]*\})\s*$", output, re.MULTILINE)
    equation_work = re.findall(r"\batp_equation_work: ((?:[0-9]+ ){4}[0-9]+)\s*$", output, re.MULTILINE)
    equation_join_work = re.findall(r"\batp_equation_join: ((?:[0-9]+ ){4}[0-9]+)\s*$", output, re.MULTILINE)
    equation_rank_work = re.findall(r"\batp_equation_rank: ((?:[0-9]+ ){4}[0-9]+)\s*$", output, re.MULTILINE)
    accumulator = re.search(r"\batp_accumulator: (prefix|suffix)\s*$", output, re.MULTILINE)
    array_prefix = re.search(r"\batp_array_prefix: (relational|view)\s*$", output, re.MULTILINE)
    option_offset = re.search(r"\batp_option_offset: (fusion|cases)\s*$", output, re.MULTILINE)
    accumulator_branches = re.findall(r"\batp_accumulator_branch: (simp|open|capped)\s*$", output, re.MULTILINE)
    accumulator_screen = re.search(r"\batp_accumulator_screen: ((?:[0-9]+ ){3}[0-9]+)\s*$",
                                   output, re.MULTILINE)
    accumulator_transported = re.search(r"\batp_accumulator_transported: ([0-9]+)\s*$", output, re.MULTILINE)
    accumulator_refute = re.search(r"\batp_accumulator_refute: ([0-9]+) ([0-9]+)\s*$",
                                   output, re.MULTILINE)
    refute_route = re.search(r"\batp_accumulator_refute_route: (shallow(?:-resumed)?|guided|depth-two)\s*$",
                             output, re.MULTILINE)
    original_reused = re.search(r"\batp_original_probe_reused: ([0-9]+)\s*$", output, re.MULTILINE)
    refutation_tail = re.search(r"\batp_refutation_tail_work: ([0-9]+) ([0-9]+)\s*$",
                                output, re.MULTILINE)
    refutation_depth = re.search(r"\batp_refutation_depth_work: ([0-9]+) ([0-9]+)\s*$",
                                 output, re.MULTILINE)
    induction_work = re.search(r"\batp_induction_work: ((?:[0-9]+ ){5}[0-9]+)\s*$", output, re.MULTILINE)
    auto_work = re.search(r"\batp_induction_auto: ((?:[0-9]+ ){3}[0-9]+)\s*$", output, re.MULTILINE)
    split_goals = re.findall(r"\batp_induction_secondary_split: ([0-9]+)\s*$", output, re.MULTILINE)
    joint_work = re.search(r"\batp_joint_work: ([0-9]+) ([01])\s*$", output, re.MULTILINE)
    offset_work = re.search(
        r"\batp_joint_offset_work: (proposed|base_unavailable|base_mismatch) ([0-9]+) ([0-9]+)\s*$",
        output, re.MULTILINE,
    )
    affine_work = re.search(
        r"\batp_joint_affine_work: (proposed|unavailable|target_mismatch|companion_mismatch)\s*$",
        output, re.MULTILINE,
    )
    relative_work = re.search(r"\batp_joint_relative_work: ([0-9]+)\s*$", output, re.MULTILINE)
    probe_work = re.search(
        r"\batp_joint_probe_work: ([0-9]+) ([0-9]+) (exact|standalone|relative|fallback)\s*$",
        output, re.MULTILINE,
    )
    symbolic_work = re.search(
        r"\batp_joint_symbolic_work: ([0-9]+) ([0-9]+) (exact|standalone|relative|fallback)\s*$",
        output, re.MULTILINE,
    )
    normalization_work = re.search(
        r"\batp_joint_normalization_work: ([0-9]+) ([0-9]+)\s*$", output, re.MULTILINE,
    )
    successor_work = re.search(
        r"\batp_joint_successor_work: (broad|narrow|fallback|deferred) ((?:[0-9]+ ){3}[0-9]+)\s*$",
        output, re.MULTILINE,
    )
    schedule_work = re.search(
        r"\batp_joint_schedule_work: (joint|root|periodic|ordinary|ordinary_fallback|failed) ((?:[0-9]+ ){6}[0-9]+)\s*$",
        output, re.MULTILINE,
    )
    cancellation_work = re.search(
        r"\batp_joint_cancellation_work: (unreached|survives|cancelled) ([0-9]+)\s*$",
        output, re.MULTILINE,
    )
    root_work = re.search(
        r"\batp_joint_root_work: (unreached|miss|closed) ([0-9]+)\s*$", output, re.MULTILINE,
    )
    helper_work = re.search(r"\batp_joint_helper_work: ([01])\s*$", output, re.MULTILINE)
    periodic_work = re.search(
        r"\batp_joint_periodic_work: (unreached|rejected|miss|closed) ([0-9]+) ([0-9]+)\s*$",
        output, re.MULTILINE,
    )
    periodic_proof = re.search(
        r"\batp_joint_periodic_proof: (unreached|table|packed|residue|history|history_table)\s*$",
        output, re.MULTILINE,
    )
    periodic_check = re.search(r"\batp_joint_periodic_check: (\d+) (\d+)\s*$", output, re.MULTILINE)
    periodic_sampling = re.search(r"\batp_joint_periodic_sampling: (\d+) (\d+) (\d+)\s*$", output, re.MULTILINE)
    periodic_lift = re.search(r"\batp_joint_periodic_lift: (\d+) (\d+)\s*$", output, re.MULTILINE)
    periodic_preparation = re.search(
        r"\batp_joint_periodic_preparation: (unreached|miss|rfl|equations) (unreached|miss|rewritten)\s*$",
        output, re.MULTILINE,
    )
    if process.returncode:
        status = "lean_error"
    elif axioms is None or not set(axioms) <= ALLOWED_AXIOMS:
        status = "axiom_audit_failed"
    elif proof_nodes is None or tactic_work is None:
        status = "measurement_error"
    else:
        status = "proved"
    rss = metrics.read_text().splitlines()[-1:] if metrics.exists() else []
    record = {"status": status, "seconds": elapsed, "axioms": axioms,
              "peak_rss_kib": int(rss[0]) if rss and rss[0].isdigit() else None,
              "proof_nodes": int(proof_nodes[1]) if status == "proved" else None,
              "tactic_heartbeats_raw": int(tactic_work[1]) if tactic_work else None,
              "tactic_seconds": int(tactic_work[2]) / 1e9 if tactic_work else None,
              "aesop_tree_goals": None, "aesop_rule_attempts": None,
              "horn_work": dict(zip(HORN_COUNTERS, map(int, horn_work[1].split()))) if horn_work else None,
              "finite_set_work": [
                  {"premises": int(total), "visited_premises": int(visited), "known_sets": int(known)}
                  for total, visited, known in finite_set_work
              ] or None,
              "int_divisibility_work": dict(zip(
                  ("atoms", "terms", "synthesis_raw_heartbeats", "equation_raw_heartbeats"),
                  map(int, int_divisibility_work.groups()),
              )) if int_divisibility_work else None,
              "algebra_work": {"visits": int(algebra_work[1]), "branch_nodes": int(algebra_work[2])}
              if algebra_work else None,
              "algebra_cost": {"search_raw_heartbeats": int(algebra_cost[1]),
                               "certificate_raw_heartbeats": int(algebra_cost[2])} if algebra_cost else None,
              "algebra_countermodel": json.loads(algebra_model[1]) if algebra_model else None,
              "equation_work": [
                  dict(zip(EQUATION_COUNTERS, map(int, branch.split()))) for branch in equation_work
              ] if equation_work else None,
              "equation_join_work": [
                  dict(zip(EQUATION_JOIN_COUNTERS, map(int, branch.split()))) for branch in equation_join_work
              ] if equation_join_work else None,
              "equation_rank_work": [
                  dict(zip(EQUATION_RANK_COUNTERS, map(int, branch.split()))) for branch in equation_rank_work
              ] if equation_rank_work else None,
              "equation_accumulator": accumulator[1] if accumulator else None,
              "equation_array_prefix": array_prefix[1] if array_prefix else None,
              "equation_option_offset": option_offset[1] if option_offset else None,
              "equation_accumulator_branches": accumulator_branches or None,
              "equation_accumulator_screen": (
                  dict(zip(ACCUMULATOR_SCREEN_COUNTERS, map(int, accumulator_screen[1].split())))
                  if accumulator_screen else None
              ),
              "equation_accumulator_transported": int(accumulator_transported[1]) if accumulator_transported else None,
              "equation_accumulator_refute": (
                  {"invariant_instances": int(accumulator_refute[1]),
                   "original_instances": int(accumulator_refute[2])} if accumulator_refute else None
              ),
              "equation_refute_route": refute_route[1] if refute_route else None,
              "equation_original_reused": int(original_reused[1]) if original_reused else None,
              "equation_refutation_tail": (
                  {"instances": int(refutation_tail[1]), "raw_heartbeats": int(refutation_tail[2])}
                  if refutation_tail else None
              ),
              "equation_refutation_depth": (
                  {"instances": int(refutation_depth[1]), "raw_heartbeats": int(refutation_depth[2])}
                  if refutation_depth else None
              ),
              "induction_work": (
                  dict(zip(INDUCTION_COUNTERS, map(int, induction_work[1].split()))) if induction_work else None
              ),
              "auto_induction_work": dict(zip(AUTO_COUNTERS, map(int, auto_work[1].split()))) if auto_work else None,
              "retained_secondary_splits": len(split_goals) if status == "proved" else None,
              "retained_split_goals": sum(map(int, split_goals)) if status == "proved" else None,
              "joint_work": {"members": int(joint_work[1]), "closed": joint_work[2] == "1"} if joint_work else None,
              "offset_work": (
                  {"status": offset_work[1], "positive": int(offset_work[2]), "negative": int(offset_work[3])}
                  if offset_work else None
              ),
              "affine_work": affine_work[1] if affine_work else None,
              "relative_companions": int(relative_work[1]) if relative_work else None,
              "probe_work": (
                  {"distinct": int(probe_work[1]), "completed": int(probe_work[2]), "selected": probe_work[3]}
                  if probe_work else None
              ),
              "symbolic_work": (
                  {"distinct": int(symbolic_work[1]), "scored": int(symbolic_work[2]), "selected": symbolic_work[3]}
                  if symbolic_work else None
              ),
              "normalization_work": (
                  {"goals": int(normalization_work[1]), "closed": int(normalization_work[2])}
                  if normalization_work else None
              ),
              "successor_work": (
                  {"route": successor_work[1], **dict(zip(
                      ("narrow_rewrite_raw", "narrow_discharge_raw", "broad_rewrite_raw", "broad_discharge_raw"),
                      map(int, successor_work[2].split()),
                  ))} if successor_work else None
              ),
              "schedule_work": (
                  {"route": schedule_work[1], **dict(zip(
                      ("members", "ordinary_raw", "gate_raw", "motive_raw", "setup_raw", "successor_raw", "base_raw"),
                      map(int, schedule_work[2].split()),
                  ))} if schedule_work else None
              ),
              "cancellation_work": (
                  {"decision": cancellation_work[1], "scan_raw": int(cancellation_work[2])}
                  if cancellation_work else None
              ),
              "root_work": (
                  {"outcome": root_work[1], "attempt_raw": int(root_work[2])}
                  if root_work else None
              ),
              "helper_work": (
                  {"unfolded": int(helper_work[1])} if helper_work else None
              ),
              "periodic_work": (
                  {"outcome": periodic_work[1], "modulus": int(periodic_work[2]),
                   "attempt_raw": int(periodic_work[3])} if periodic_work else None
              ),
              "periodic_proof": periodic_proof[1] if periodic_proof else None,
              "periodic_lift": (
                  {"requested": int(periodic_lift[1]), "tracked": int(periodic_lift[2])}
                  if periodic_lift else None
              ),
              "periodic_check": (
                  {"boolean_raw": int(periodic_check[1]), "shape_raw": int(periodic_check[2])}
                  if periodic_check else None
              ),
              "periodic_sampling": (
                  {"raw": int(periodic_sampling[1]), "steps": int(periodic_sampling[2]),
                   "fallback": int(periodic_sampling[3])}
                  if periodic_sampling else None
              ),
              "periodic_preparation": (
                  {"base": periodic_preparation[1], "successor": periodic_preparation[2]}
                  if periodic_preparation else None
              )}
    if collect_aesop_stats and stats.is_file():
        entries = [json.loads(line) for line in stats.read_text().splitlines()]
        record["aesop_tree_goals"] = sum(
            len({goal["goalId"] for goal in entry["goalStats"]}) for entry in entries
        )
        record["aesop_rule_attempts"] = sum(len(entry["ruleStats"]) for entry in entries)
    if status != "proved":
        record["diagnostics"] = output
    record["verification"] = None
    if verify_proof and status == "proved":
        imports = ["Aesop"]
        if induction_fixture:
            imports.append(f"ATPResearch.Benchmark.{induction_fixture}")
        if include_joint:
            imports.extend(["ATPResearch.Search.AffineNormalization", "ATPResearch.Search.ResidueTransition"])
        proof_data = certificate.read_bytes()
        record["verification"] = verify(
            {"statement": statement, "imports": imports}, proof_data, timeout, directory,
        )
        record["verification"]["certificate_bytes"] = len(proof_data)
        if record["verification"]["status"] != "proved":
            record["status"] = "verification_error"
    return record


def external_residue_cleanup(case):
    period = int(re.findall(r"\bn % ([2-8])\b", case["statement"])[-1])
    definitions = [name for name in case["simp"] if name != "List.getD"]
    rewrites = " | ".join(f"rw [{name}]" for name in definitions)
    residue_cases = " ∨ ".join(f"k % {period} = {r}" for r in range(period))
    branches = " | ".join(["h"] * period)
    residue = [f"first | {rewrites}"]
    if case["representation"] == "direct-port" and case["domain"] == "external-lagged":
        residue.append("rw [Nat.add_mod]")
    residue.extend((
        "simp_all (config := { failIfUnchanged := false }) only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]",
        f"have residue : {residue_cases} := by omega",
        f"rcases residue with {branches}",
        f"all_goals simp only [← Nat.mod_add_mod k {period} 1, ← Nat.mod_add_mod k {period} 2, h] <;> decide",
    ))
    guarded = case["representation"] == "residue-guarded"
    base = f"(simp only [{', '.join(definitions)}] <;> decide)" if guarded else "decide"
    lines = ["first", f"| {base}", "| intro k", "  intros"]
    if guarded:
        lines.extend(("  cases k with", "  | zero => contradiction", "  | succ k =>"))
    lines.extend(("    " if guarded else "  ") + line for line in residue)
    return "\n".join(lines)


def induction_tactic(name, case):
    if name in AUTO_INDUCTION_SOLVERS:
        return f"intros\n    {INDUCTION_SOLVERS[name]}"
    if name == "induct-functional" or name in MUTUAL_BASELINES:
        function = case["function"]
        rewrites = [*case["simp"], "Nat.succ_eq_add_one", "Nat.add_assoc", "Nat.add_comm",
                    "Nat.add_left_comm", "List.reverse_cons", "List.append_assoc"]
        if not all(re.fullmatch(r"[A-Za-z_][\w.']*", symbol) for symbol in [function, *rewrites]):
            raise ValueError(f"invalid functional induction setup for {case['id']}")
        cleanup = (f"simp_all (config := {{ failIfUnchanged := false }}) "
                   f"[{', '.join(rewrites)}] <;> try omega")
        mutual = case["mutual_induction"] if name in MUTUAL_BASELINES else None
        if mutual is None:
            return f"intros\n    (try fun_induction {function}) <;>\n      ({cleanup})"
        rule, motives, index = mutual["rule"], mutual["motives"], mutual["index"]
        if not re.fullmatch(r"[A-Za-z_][\w.']*", rule) or not 1 <= index <= len(motives):
            raise ValueError(f"invalid simultaneous induction setup for {case['id']}")
        bundle = " ∧ ".join(f"(∀ n : Nat, {motive})" for motive in motives)
        projection = ".2" * (index - 1) + (".1" if index < len(motives) else "")
        steps = f"all_goals ({cleanup})"
        if name == "induct-mutual-residue":
            steps = "all_goals\n" + textwrap.indent(external_residue_cleanup(case), "        ")
        return (
            f"intro n\n    have bundle : {bundle} := by\n"
            f"      apply {rule}.mutual_induct\n      {steps}\n"
            f"    exact bundle{projection} n"
        )
    focus = case["focus"]
    rewrites = case["simp"]
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", focus) or not all(
        re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", lemma) for lemma in rewrites
    ):
        raise ValueError(f"invalid induction setup for {case['id']}")
    return (
        f"intro {focus}\n    intros\n    {INDUCTION_SOLVERS[name]} {focus} with\n"
        f"      simp_all (config := {{ failIfUnchanged := false }}) [{', '.join(rewrites)}]"
    )


def equation_tactic(name, case):
    if name in EQUATION_REFUTERS:
        return EQUATION_SOLVERS[name]
    binders = case["binders"]
    focus = case["focus"]
    generalizing = case.get("generalizing", [])
    cases = case.get("cases", [])
    rules = case["equations"]
    if not all(re.fullmatch(r"[A-Za-z_][\w.']*", item)
               for item in [*binders, focus, *generalizing, *cases, *rules]):
        raise ValueError(f"invalid equational setup for {case['id']}")
    induction = f"induction {focus}"
    if generalizing:
        induction += " generalizing " + " ".join(generalizing)
    cleanup_name = EQUATION_INDUCTION_FALLBACKS.get(name, name)
    cleanup_rules = rules
    if cleanup_name == "equations-simp":
        cleanup_rules = [*rules, "*"]
    if cleanup_name == "equations-grind":
        cleanup_rules = [f"= {rule}" for rule in rules]
    rule_list = f'[{", ".join(rules)}]'
    cleanup = f'all_goals {EQUATION_SOLVERS[cleanup_name]} [{", ".join(cleanup_rules)}]'
    fixed = [induction, *(f"all_goals cases {var}" for var in cases), cleanup]
    intro = "intro " + " ".join(binders)
    if name in EQUATION_INDUCTION_FALLBACKS:
        attempt = f"{EQUATION_SOLVERS[name]} {focus} {rule_list}"
        fallback = "\n      ".join(fixed)
        if name in ACCUMULATOR_SCREENS:
            return f"{intro}\n    {attempt} with\n      {fallback}"
        return f"{intro}\n    first\n    | {attempt}\n    | {fallback}"
    return "\n    ".join([intro, *fixed])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--split", choices=("development", "validation"), default="development")
    parser.add_argument("--suite", choices=("public", "horn", "finite-set", "int-divisibility",
                                            "algebra-countermodel", *INDUCTION_FIXTURES), default="public")
    parser.add_argument("--timeout", type=float, default=30)
    parser.add_argument("--baseline", choices=BASELINES, action="append")
    parser.add_argument("--solver", choices=(SOLVERS | INDUCTION_SOLVERS | EQUATION_SOLVERS |
                                             FINITE_SET_SOLVERS | INT_DIVISIBILITY_SOLVERS |
                                             ALGEBRA_COUNTERMODEL_SOLVERS), action="append")
    parser.add_argument("--repeat", type=int, default=1)
    parser.add_argument("--verify", action="store_true", help="replay successful proofs in a separate Lean process")
    args = parser.parse_args()
    if not 0 < args.timeout < float("inf"):
        parser.error("--timeout must be finite and positive")
    if args.repeat < 1:
        parser.error("--repeat must be positive")
    equational = args.suite in EQUATION_SUITES
    finite_set = args.suite == "finite-set"
    int_divisibility = args.suite == "int-divisibility"
    algebra_countermodel = args.suite == "algebra-countermodel"
    if algebra_countermodel and (args.baseline or any(name not in ALGEBRA_COUNTERMODEL_SOLVERS
                                                      for name in args.solver or [])):
        parser.error("algebra-countermodel suite requires its configured comparison solvers")
    if not algebra_countermodel and any(name in ALGEBRA_COUNTERMODEL_SOLVERS for name in args.solver or []):
        parser.error("algebra countermodel solvers require the algebra-countermodel suite")
    if int_divisibility and (args.baseline or any(name not in INT_DIVISIBILITY_SOLVERS for name in args.solver or [])):
        parser.error("integer-divisibility suite requires its configured comparison solvers")
    if not int_divisibility and any(name in INT_DIVISIBILITY_SOLVERS for name in args.solver or []):
        parser.error("integer-divisibility solvers require the int-divisibility suite")
    if finite_set and (args.baseline or any(name not in FINITE_SET_SOLVERS for name in args.solver or [])):
        parser.error("finite-set suite requires solvers with its shared introductions")
    if not finite_set and any(name in FINITE_SET_SOLVERS for name in args.solver or []):
        parser.error("finite-set solvers require the finite-set suite")
    if equational and (args.baseline or any(name not in EQUATION_SOLVERS for name in args.solver or [])):
        parser.error("equational suites require solvers with the shared induction setup")
    if not equational and any(name in EQUATION_SOLVERS for name in args.solver or []):
        parser.error("equational solvers require an equational suite")
    if args.suite != "public" and not (finite_set or int_divisibility or algebra_countermodel):
        split = "validation" if args.suite in VALIDATION_FIXTURES else "development"
        if args.split != split:
            parser.error(f"{args.suite} requires --split {split}")
    if "induct-functional" in (args.solver or []) and args.suite not in VALIDATION_FIXTURES:
        parser.error("functional induction requires a suite with function annotations")
    if "induct-mutual-residue" in (args.solver or []) and args.suite != "induction-external-nat":
        parser.error("the residue-splitting baseline is configured for the external Nat suite")
    if MUTUAL_BASELINES.intersection(args.solver or []) and args.suite not in MUTUAL_INDUCTION_FIXTURES:
        parser.error("simultaneous induction requires a suite with mutual induction motives")
    if args.suite not in INDUCTION_FIXTURES and any(
        name in INDUCTION_SOLVERS for name in args.solver or []
    ):
        parser.error("induction solvers require an induction suite")
    if args.suite in (
        "induction-auto", "induction-joint", "induction-offset", "induction-affine", "induction-representation",
        "induction-exact", "induction-probe", "induction-symbolic", "induction-normalization", "induction-successor",
        "induction-schedule", "induction-cancellation", "induction-root", "induction-helper", "induction-conversion",
    ) and any(
        name in INDUCTION_SOLVERS and name not in AUTO_INDUCTION_SOLVERS for name in args.solver or []
    ):
        parser.error("this suite has no focus or simp annotations")
    if args.suite in VALIDATION_FIXTURES and any(
        name in INDUCTION_SOLVERS and name not in (
            *AUTO_INDUCTION_SOLVERS, "induct-functional", *MUTUAL_BASELINES,
        )
        for name in args.solver or []
    ):
        parser.error("this suite requires automatic or functional induction")
    if args.verify and args.suite not in VALIDATION_FIXTURES and not (
        equational or finite_set or int_divisibility or algebra_countermodel
    ):
        parser.error("certificate replay is unavailable for this suite")
    data_dir = ROOT / "benchmarks" / "data"
    datasets = {
        split: (data_dir / f"{split}.json").read_bytes()
        for split in ("development", "validation")
    }
    case_sets = {split: json.loads(data) for split, data in datasets.items()}
    if args.suite != "public":
        raw_data = (data_dir / f"{args.suite}-{args.split}.json").read_bytes()
        cases = json.loads(raw_data)
        case_sets[args.split].extend(cases)
        if finite_set or int_divisibility or algebra_countermodel:
            other = "development" if args.split == "validation" else "validation"
            case_sets[other].extend(json.loads((data_dir / f"{args.suite}-{other}.json").read_bytes()))
    else:
        raw_data = datasets[args.split]
        cases = case_sets[args.split]
    groups = [{case["family"] for case in rows} for rows in case_sets.values()]
    if args.suite in VALIDATION_FIXTURES:
        for path in data_dir.glob("*-development.json"):
            groups[0].update(case["family"] for case in json.loads(path.read_bytes()))
    if groups[0] & groups[1]:
        parser.error("benchmark families must be disjoint across public splits")
    case_ids = [case["id"] for rows in case_sets.values() for case in rows]
    if len(set(case_ids)) != len(case_ids):
        parser.error("benchmark case IDs must be unique")
    dataset_sha256 = hashlib.sha256(raw_data).hexdigest()
    mutual_motives_sha256 = None
    if MUTUAL_BASELINES.intersection(args.solver or []):
        raw_motives = (ROOT / "benchmarks" / "mutual-induction-motives.json").read_bytes()
        motives = json.loads(raw_motives)
        mutual_motives_sha256 = hashlib.sha256(raw_motives).hexdigest()
        for case in cases:
            case["mutual_induction"] = motives[case["id"]]
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    manifest_sha256 = hashlib.sha256((ROOT / "lake-manifest.json").read_bytes()).hexdigest()
    evaluator_sha256 = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    profile_sha256 = hashlib.sha256((ROOT / "ATPResearch/Benchmark/Profile.lean").read_bytes()).hexdigest()
    verifier_sha256 = hashlib.sha256((ROOT / "benchmarks/protected.py").read_bytes()).hexdigest() if args.verify else None
    checker_sha256 = (
        hashlib.sha256((ROOT / "ATPResearch/Benchmark/Check.lean").read_bytes()).hexdigest()
        if args.verify else None
    )
    exporter_sha256 = (
        hashlib.sha256((ROOT / "ATPResearch/Benchmark/Export.lean").read_bytes()).hexdigest()
        if args.verify else None
    )
    if equational:
        names = args.solver or ["equations-meet", "equations-forward", "equations-simp", "equations-grind"]
    elif finite_set:
        names = args.solver or list(FINITE_SET_SOLVERS)
    elif int_divisibility:
        names = args.solver or list(INT_DIVISIBILITY_SOLVERS)
    elif algebra_countermodel:
        names = args.solver or list(ALGEBRA_COUNTERMODEL_SOLVERS)
    else:
        names = (args.baseline or ([] if args.solver else list(BASELINES))) + (args.solver or [])
    include_equations = any(EQUATION_SOLVERS.get(name, "").startswith("equations_") for name in names)
    equations_sha256 = (
        hashlib.sha256((ROOT / "ATPResearch/Search/Equations.lean").read_bytes()).hexdigest()
        if equational else None
    )
    include_horn = any(name in SOLVERS for name in names)
    include_finite_set = finite_set
    finite_set_sha256 = (
        hashlib.sha256((ROOT / "ATPResearch/Search/FiniteSet.lean").read_bytes()).hexdigest()
        if finite_set else None
    )
    int_divisibility_sha256 = (
        hashlib.sha256((ROOT / "ATPResearch/Search/IntDivisibility.lean").read_bytes()).hexdigest()
        if int_divisibility else None
    )
    algebra_countermodel_sha256 = (
        hashlib.sha256((ROOT / "ATPResearch/Search/AlgebraCountermodel.lean").read_bytes()).hexdigest()
        if algebra_countermodel else None
    )
    include_joint = bool(JOINT_SOLVERS.intersection(names))
    induction_fixture = INDUCTION_FIXTURES.get(args.suite)
    joint_sha256 = (
        hashlib.sha256((ROOT / "ATPResearch/Search/JointInduction.lean").read_bytes()).hexdigest()
        if include_joint else None
    )
    normalization_sha256 = (
        hashlib.sha256((ROOT / "ATPResearch/Search/AffineNormalization.lean").read_bytes()).hexdigest()
        if include_joint else None
    )
    residue_sha256 = (
        hashlib.sha256((ROOT / "ATPResearch/Search/ResidueCases.lean").read_bytes()).hexdigest()
        if include_joint else None
    )
    transition_sha256 = (
        hashlib.sha256((ROOT / "ATPResearch/Search/ResidueTransition.lean").read_bytes()).hexdigest()
        if include_joint else None
    )
    horn_sha256 = (
        hashlib.sha256((ROOT / "ATPResearch/Search/Horn.lean").read_bytes()).hexdigest()
        if include_horn else None
    )
    induction_sha256 = (
        hashlib.sha256((ROOT / "ATPResearch/Search/Induction.lean").read_bytes()).hexdigest()
        if induction_fixture else None
    )
    induction_cases_sha256 = (
        hashlib.sha256((ROOT / "ATPResearch/Benchmark" / f"{induction_fixture}.lean").read_bytes()).hexdigest()
        if induction_fixture else None
    )
    tactics = BASELINES | SOLVERS
    if not cases:
        parser.error(f"{args.split} contains no benchmark cases")
    if shutil.which("lake") is None or not Path("/usr/bin/time").is_file():
        parser.error("Lake and GNU /usr/bin/time are required")
    with tempfile.TemporaryDirectory(prefix="atp-benchmark-") as tmp:
        for repetition in range(1, args.repeat + 1):
            for case in cases:
                for name in dict.fromkeys(names):
                    if equational:
                        tactic = equation_tactic(name, case)
                    elif finite_set:
                        binders = case["binders"]
                        if not binders or not all(re.fullmatch(r"[A-Za-z_][\w']*", binder) for binder in binders):
                            raise ValueError(f"invalid finite-set binders for {case['id']}")
                        tactic = f"intro {' '.join(binders)}\n    {FINITE_SET_SOLVERS[name]}"
                    elif int_divisibility:
                        tactic = INT_DIVISIBILITY_SOLVERS[name]
                    elif algebra_countermodel:
                        tactic = ALGEBRA_COUNTERMODEL_SOLVERS[name]
                    else:
                        tactic = induction_tactic(name, case) if name in INDUCTION_SOLVERS else tactics[name]
                    refutation = name in EQUATION_REFUTERS or algebra_countermodel
                    statement = f"¬ ({case['statement']})" if refutation else case["statement"]
                    record = evaluate(
                        statement, tactic, args.timeout, Path(tmp),
                        collect_aesop_stats=name == "aesop", include_horn=include_horn,
                        induction_fixture=induction_fixture, include_joint=include_joint,
                        verify_proof=args.verify, include_equations=include_equations,
                        include_finite_set=include_finite_set,
                        include_int_divisibility=int_divisibility,
                        include_algebra_countermodel=algebra_countermodel,
                    )
                    print(json.dumps({
                        "split": args.split, "suite": args.suite, "dataset_sha256": dataset_sha256,
                        "toolchain": toolchain, "manifest_sha256": manifest_sha256,
                        "evaluator_sha256": evaluator_sha256, "profile_sha256": profile_sha256,
                        "horn_sha256": horn_sha256,
                        **({"finite_set_sha256": finite_set_sha256} if finite_set else {}),
                        **({"int_divisibility_sha256": int_divisibility_sha256} if int_divisibility else {}),
                        **({"algebra_countermodel_sha256": algebra_countermodel_sha256} if algebra_countermodel else {}),
                        "equations_sha256": equations_sha256,
                        "induction_sha256": induction_sha256, "induction_cases_sha256": induction_cases_sha256,
                        "mutual_motives_sha256": mutual_motives_sha256,
                        "joint_sha256": joint_sha256,
                        "normalization_sha256": normalization_sha256,
                        "residue_sha256": residue_sha256,
                        "transition_sha256": transition_sha256,
                        "verifier_sha256": verifier_sha256, "checker_sha256": checker_sha256,
                        "exporter_sha256": exporter_sha256,
                        "repetition": repetition,
                        "timeout_seconds": args.timeout, "max_heartbeats": HEARTBEATS,
                        "case": case["id"], "domain": case["domain"], "family": case["family"],
                        "baseline": name, **({"polarity": "negative"} if refutation else {}), **record,
                    }), flush=True)


if __name__ == "__main__":
    main()
