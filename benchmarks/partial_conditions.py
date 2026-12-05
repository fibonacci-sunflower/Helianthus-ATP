"""Compare a ranked single condition with a two-condition disjunction."""

import json
import tempfile
from pathlib import Path

from atp import messages, run_lean
from benchmarks.protected import goal_source, verify


FIXTURE = "ATPResearch.Benchmark.PartialConditionsCases"
NAMESPACE = "ATPResearch.PartialConditionsCases"
CASES = (
    (
        "proof",
        f"({NAMESPACE}.firstValue = 0 ∧ ∀ n : Nat, n + 0 = n) ∨ "
        f"({NAMESPACE}.secondValue = 0 ∧ ∀ n : Nat, n * 1 = n)",
        ("apply Or.inl\nsimp", "apply Or.inr\nsimp"),
    ),
    (
        "refutation",
        f"¬ (∀ n : Nat, {NAMESPACE}.values n = n)",
        ("atp_refute_at 0", "atp_refute_at 1"),
    ),
)


def evaluate(label, statement, tactics, directory):
    case = {"statement": statement, "imports": [FIXTURE]}
    source = directory / "Search.lean"
    paths = [directory / f"{name}.json" for name in ("left", "right", "join")]
    commands = [goal_source({**case, "imports": [FIXTURE, "ATPResearch.Search.Partial"]}, "Export")]
    for index, tactic in enumerate(tactics):
        commands.append(f'#atp_condition candidate{index} {json.dumps(str(paths[index]))} "branch {index}" via')
        commands.extend(f"  {line}" for line in tactic.splitlines())
    commands.append(f"#atp_join_conditions joined {json.dumps(str(paths[2]))} candidate0 candidate1")
    commands.extend((
        "/-- error: duplicate sufficient condition -/",
        "#guard_msgs in",
        f"#atp_join_conditions duplicate {json.dumps(str(paths[2]))} candidate0 candidate0",
        "theorem otherTarget : True → True := fun h => h",
        "/-- error: expected a sufficient condition for atp_target -/",
        "#guard_msgs in",
        f"#atp_join_conditions incompatible {json.dumps(str(paths[2]))} candidate0 otherTarget",
    ))
    source.write_text("\n".join(commands) + "\n", encoding="utf-8")

    code, output, elapsed = run_lean(source, 20)
    if code != 0:
        raise RuntimeError(output)
    candidates = [
        json.loads(line.removeprefix("atp_partial "))
        for line in messages(output, "information") if line.startswith("atp_partial ")
    ]
    (joined,) = [
        json.loads(line.removeprefix("atp_joined_condition "))
        for line in messages(output, "information") if line.startswith("atp_joined_condition ")
    ]
    ranked = sorted(candidates, key=lambda item: (len(item["obligations"]), item["obligation_nodes"]))
    entries = [("best single", ranked[0], Path(ranked[0]["file"])),
               ("other single", ranked[1], Path(ranked[1]["file"])),
               ("join", joined, paths[2])]
    for kind, candidate, path in entries:
        data = path.read_bytes()
        condition = candidate["condition"]
        checked = verify({**case, "statement": f"({condition}) → ({statement})"}, data, 20, directory)
        if checked["status"] != "proved":
            raise RuntimeError(f"{label} {kind}: {checked}")
        print(json.dumps({
            "polarity": label, "method": kind, "condition": condition,
            "certificate_bytes": len(data), "construction_ns": candidate["tactic_ns"],
            "batch_seconds": elapsed, **checked,
        }))


def main():
    for label, statement, tactics in CASES:
        with tempfile.TemporaryDirectory() as work:
            evaluate(label, statement, tactics, Path(work))


if __name__ == "__main__":
    main()
