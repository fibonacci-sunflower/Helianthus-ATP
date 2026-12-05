"""Compare size-first ranking with a batched, checked weaker-condition rule."""

import json
import tempfile
from pathlib import Path

from benchmarks.partial_condition_transfer import (
    NAMESPACE,
    run_source,
    verified_conditions,
)
from benchmarks.protected import goal_source

VALUE = f"{NAMESPACE}.values"
P = f"{NAMESPACE}.firstValue = 3"
Q = f"{NAMESPACE}.secondValue = 5"
CASES = (
    ("indexed-equality", "refutation",
     f"¬ (∀ n : Nat, if n = 0 then {VALUE} 0 = 3 else "
     f"({VALUE} 0 = 3 ∧ {VALUE} n = n + 3))"),
    ("indexed-order", "refutation",
     f"¬ (∀ n : Nat, if n = 0 then {VALUE} 0 ≤ 2 else "
     f"({VALUE} 0 ≤ 2 ∧ {VALUE} n ≤ n + 2))"),
    ("restatement", "proof",
     f"({P} ∧ ∀ n : Nat, n = n) ∨ (({P} ∨ {Q}) ∧ ∀ n : Nat, n - 0 = n)"),
    ("incomparable", "proof",
     f"({P} ∧ ∀ n : Nat, n ≤ n) ∨ ({Q} ∧ ∀ n : Nat, n * 1 = n)"),
    ("opaque-control", "proof", f"{VALUE} 7 = 8"),
)


def comparison_lines(statement, incumbent, alternatives):
    for index, alternative in enumerate(alternatives, start=1):
        yield [
            (f"weaker{index}", f"({incumbent}) → ({alternative})"),
            (f"reverse{index}", f"({alternative}) → ({incumbent})"),
            (f"restates{index}", f"({statement}) → ({alternative})"),
        ]


def probe_commands(group, *, arithmetic=False):
    for label, claim in group:
        yield "set_option maxHeartbeats 2000 in"
        yield f"#atp_probe_entailment {label} ({claim})"
        if arithmetic:
            yield "set_option maxHeartbeats 1000 in"
            yield f"#atp_probe_arithmetic {label} ({claim})"


def select_condition(verified, checks):
    # Retain the original order among alternatives with a verified improvement.
    for i, pair in enumerate(verified[1:], start=1):
        if f"weaker{i}" in checks and not {f"reverse{i}", f"restates{i}"} & checks:
            return pair
    return verified[0]



def probe(case, directory, lines, *, report_arithmetic=False):
    output, elapsed = run_source(directory, [goal_source(case, "Export"), *lines], allow_timeout=True)
    if output is None:
        return None, elapsed
    ordinary = {line.removeprefix("atp_entails ") for line in output if line.startswith("atp_entails ")}
    if report_arithmetic:
        arithmetic = {line.removeprefix("atp_arithmetic_entails ") for line in output
                      if line.startswith("atp_arithmetic_entails ")}
        return (ordinary, arithmetic), elapsed
    return ordinary, elapsed


def evaluate(statement, directory):
    case, verified, result = verified_conditions(statement, directory)
    if not verified or verified[0][0]["condition"] is None:
        return {**result, "status": "complete" if verified else "open"}
    conditions = [candidate["condition"] for candidate, _ in verified]
    result.update(status="unchanged", baseline=conditions[0], selected=conditions[0],
                  baseline_replay=verified[0][1], selected_replay=verified[0][1],
                  baseline_nodes=verified[0][0]["obligation_nodes"],
                  selected_nodes=verified[0][0]["obligation_nodes"])
    groups = [list(probe_commands(group)) for group in comparison_lines(statement, conditions[0], conditions[1:])]
    if not groups:
        return result

    batched, batch_seconds = probe(case, directory, [line for group in groups for line in group])
    if batched is None:
        raise RuntimeError("batched entailment probe timed out")
    isolated = set()
    isolated_seconds = 0
    for group in groups:
        checked, elapsed = probe(case, directory, group)
        isolated_seconds += elapsed
        if checked is None:
            raise RuntimeError("isolated entailment probe timed out")
        isolated.update(checked)
    if batched != isolated:
        raise RuntimeError(f"batch outcomes differ: {batched} versus {isolated}")

    result.update(checks=sorted(batched), alternatives=conditions[1:], batch_seconds=batch_seconds,
                  isolated_seconds=isolated_seconds, pairs=len(groups))
    candidate, checked = select_condition(verified, batched)
    if candidate is not verified[0][0]:
        result.update(status="weakened", selected=candidate["condition"],
                      selected_replay=checked, selected_nodes=candidate["obligation_nodes"])
    return result


def main():
    for label, polarity, target in CASES:
        with tempfile.TemporaryDirectory() as work:
            result = evaluate(target, Path(work))
            print(json.dumps({"case": label, "polarity": polarity, **result}), flush=True)


if __name__ == "__main__":
    main()
