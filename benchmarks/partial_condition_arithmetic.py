"""Measure a capped Omega fallback for verified condition ranking."""

import json
import tempfile
from pathlib import Path

from benchmarks.partial_condition_ranking import (
    CASES,
    VALUE,
    comparison_lines,
    probe,
    probe_commands,
    select_condition,
)
from benchmarks.partial_condition_transfer import verified_conditions

TRANSFER_CASES = (
    CASES[1],
    ("scaled-order", "refutation",
     f"¬ (∀ n : Nat, if n = 0 then 2 * {VALUE} 0 ≤ 8 else "
     f"(2 * {VALUE} 0 ≤ 8 ∧ {VALUE} n ≤ {VALUE} 0 + n))"),
    ("affine-order", "refutation",
     f"¬ (∀ n : Nat, if n = 0 then {VALUE} 0 + 3 ≤ {VALUE} 2 else "
     f"({VALUE} 0 + 3 ≤ {VALUE} 2 ∧ {VALUE} n ≤ n + 2))"),
    ("arithmetic-restatement", "proof",
     f"({VALUE} 0 = 0 ∧ ∀ n : Nat, n + 0 = n) ∨ "
     f"(2 * {VALUE} 0 ≤ 4 ∧ ∀ n : Nat, n * 1 = n)"),
    ("incomparable-bounds", "proof",
     f"({VALUE} 0 ≤ 2 ∧ ∀ n : Nat, n = n) ∨ (6 ≤ {VALUE} 0 ∧ ∀ n : Nat, n * 1 = n)"),
    ("opaque-control", "proof", f"{VALUE} 9 = 10"),
)


def summary(pair):
    item, replay = pair
    return {"condition": item["condition"], "nodes": item["obligation_nodes"],
            "bytes": replay["bytes"], "replay_seconds": replay["verification_seconds"]}


def evaluate(statement, directory):
    case, verified, result = verified_conditions(statement, directory)
    if not verified or verified[0][0]["condition"] is None:
        return {**result, "status": "complete" if verified else "open"}
    conditions = [candidate["condition"] for candidate, _ in verified]
    groups = list(comparison_lines(statement, conditions[0], conditions[1:]))
    result.update(incumbent=summary(verified[0]), alternatives=conditions[1:])
    if not groups:
        return {**result, "status": "single"}

    plain_lines = [line for group in groups for line in probe_commands(group)]
    mixed_lines = [line for group in groups for line in probe_commands(group, arithmetic=True)]
    plain, plain_seconds = probe(case, directory, plain_lines)
    mixed, mixed_seconds = probe(case, directory, mixed_lines, report_arithmetic=True)
    if plain is None or mixed is None:
        raise RuntimeError("entailment batch timed out")
    ordinary, arithmetic = mixed
    if ordinary != plain:
        raise RuntimeError(f"propositional outcomes differ: {plain} versus {ordinary}")
    return {
        **result, "status": "compared", "propositional_checks": sorted(plain),
        "arithmetic_checks": sorted(arithmetic), "propositional_seconds": plain_seconds,
        "combined_seconds": mixed_seconds,
        "propositional_choice": summary(select_condition(verified, plain)),
        "combined_choice": summary(select_condition(verified, plain | arithmetic)),
    }


def main():
    for label, polarity, target in TRANSFER_CASES:
        with tempfile.TemporaryDirectory() as work:
            result = evaluate(target, Path(work))
            print(json.dumps({"case": label, "polarity": polarity, **result}), flush=True)


if __name__ == "__main__":
    main()
