"""Compare partial-search conditions on a fresh constructed suite."""

import json
import tempfile
from pathlib import Path

from atp import PARTIAL_TACTICS, PROOF_IMPORTS, SIMPLIFY, messages, run_lean
from benchmarks.partial_conditions import FIXTURE, NAMESPACE
from benchmarks.protected import goal_source, verify

P = f"{NAMESPACE}.firstValue = 1"
Q = f"{NAMESPACE}.secondValue = 2"
R = f"{NAMESPACE}.values 3 = 4"
CASES = {
    "arithmetic-disjuncts": f"({P} ∧ ∀ n : Nat, 0 + n = n) ∨ ({Q} ∧ ∀ n : Nat, 1 * n = n)",
    "redundant-disjunct": f"({P} ∧ {R}) ∨ ({P} ∧ ∀ n : Nat, n ≤ n)",
    "conjunction": f"({P} ∨ False) ∧ ({Q} ∨ ({R} ∧ True))",
    "universal": f"∀ n : Nat, {NAMESPACE}.values n ≥ n + 1",
    "opaque-control": R,
}
SCHEDULE = (*PARTIAL_TACTICS, *(
    (f"refute instance {i}", f"atp_refute_at {i}\n{SIMPLIFY}") for i in range(2)
))
IMPORTS = [*PROOF_IMPORTS, FIXTURE, "ATPResearch.Benchmark.PartialConditionTransfer"]


def run_source(directory, lines, *, allow_timeout=False):
    source = directory / "Search.lean"
    source.write_text("\n".join(lines) + "\n", encoding="utf-8")
    code, output, elapsed = run_lean(source, 20)
    if code is None and allow_timeout:
        return None, elapsed
    if code != 0:
        raise RuntimeError(f"Lean status {code}: {output}")
    return list(messages(output, "information")), elapsed


def search_lines(case, directory, indices):
    lines = [goal_source(case, "Export")]
    for index in indices:
        name, tactic = SCHEDULE[index]
        file = json.dumps(str(directory / f"{index}.json"))
        lines.extend(("set_option maxHeartbeats 25000 in",
                      f"#atp_condition c{index} {file} {json.dumps(name)} via"))
        lines.extend(f"  {line}" for line in tactic.splitlines())
    return lines


def replay(case, condition, certificate, directory):
    target = case if condition is None else {
        **case, "statement": f"({condition}) → ({case['statement']})",
    }
    data = certificate.read_bytes()
    return {**verify(target, data, 20, directory), "bytes": len(data)}


def verified_conditions(statement, directory):
    case = {"statement": statement, "imports": IMPORTS}
    output, elapsed = run_source(directory, search_lines(case, directory, range(len(SCHEDULE))))
    candidates = [json.loads(line.removeprefix("atp_partial "))
                  for line in output if line.startswith("atp_partial ")]
    candidates.sort(key=lambda c: (len(c["obligations"]), c["obligation_nodes"],
                                   int(Path(c["file"]).stem)))
    distinct = {}
    for candidate in candidates:
        distinct.setdefault(candidate["condition"], []).append(candidate)
    verified = []
    for condition, variants in distinct.items():
        for item in variants:
            checked = replay(case, condition, Path(item["file"]), directory)
            if checked["status"] == "proved":
                verified.append((item, checked))
                break

    result = {
        "produced": len(candidates), "distinct": len(distinct), "verified": len(verified),
        "search_seconds": elapsed, "checks": [],
    }
    return case, verified, result


def evaluate(statement, directory):
    case, verified, result = verified_conditions(statement, directory)
    if not verified or verified[0][0]["condition"] is None:
        return {**result, "status": "complete" if verified else "open"}
    best, best_replay = verified[0]
    result.update(status="single", best=best["condition"], best_replay=best_replay)
    left = best["condition"]
    for alternative, _ in verified[1:]:
        right = alternative["condition"]
        lines = [goal_source(case, "Export")]
        for label, claim in (
            ("leftRight", f"({left}) → ({right})"),
            ("rightLeft", f"({right}) → ({left})"),
            ("targetJoin", f"({statement}) → (({left}) ∨ ({right}))"),
        ):
            lines.extend(("set_option maxHeartbeats 2000 in",
                          f"#atp_probe_entailment {label} ({claim})"))
        output, seconds = run_source(directory, lines, allow_timeout=True)
        if output is None:
            result["checks"].append({"alternative": right, "timeout": True, "seconds": seconds})
            continue
        checks = [line.removeprefix("atp_entails ") for line in output if line.startswith("atp_entails ")]
        result["checks"].append({"alternative": right, "proved": checks, "seconds": seconds})
        if checks:
            continue
        indices = [int(Path(item["file"]).stem) for item in (best, alternative)]
        path = directory / "joined.json"
        lines = search_lines(case, directory, indices)
        lines.append(f"#atp_join_conditions joined {json.dumps(str(path))} c{indices[0]} c{indices[1]}")
        output, seconds = run_source(directory, lines)
        (joined,) = [json.loads(line.removeprefix("atp_joined_condition "))
                     for line in output if line.startswith("atp_joined_condition ")]
        checked = replay(case, joined["condition"], path, directory)
        if checked["status"] != "proved":
            raise RuntimeError(checked)
        return {**result, "status": "joined", "join": joined, "join_replay": checked,
                "join_batch_seconds": seconds}
    return result


def main():
    for label, statement in CASES.items():
        for polarity, target in (("proof", statement), ("refutation", f"¬ ({statement})")):
            with tempfile.TemporaryDirectory() as work:
                result = evaluate(target, Path(work))
                print(json.dumps({"case": label, "polarity": polarity, **result}), flush=True)


if __name__ == "__main__":
    main()
