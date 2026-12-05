"""Compare edge-list and indexed BFS with the same Lean certificate checker."""

import hashlib
import json
import tempfile
from pathlib import Path

from atp import messages, run_lean
from benchmarks.protected import goal_source, verify

MODULE = "ATPResearch.Search.GraphReachability"
CUBE = [(u, u ^ (1 << bit)) for u in range(8) for bit in range(3)]
PETERSEN_EDGES = [(u, (u + 1) % 5) for u in range(5)] + [
    (u, u + 5) for u in range(5)
] + [(u + 5, (u + 2) % 5 + 5) for u in range(5)]
PETERSEN = PETERSEN_EDGES + [(v, u) for u, v in PETERSEN_EDGES]
CASES = (
    ("cube-antipodes", CUBE, 0, 7, True),
    ("oriented-cube-reverse", [(u, v) for u, v in CUBE if u < v], 7, 0, False),
    ("petersen", PETERSEN, 0, 8, True),
    ("two-petersens", PETERSEN + [(u + 10, v + 10) for u, v in PETERSEN], 0, 15, False),
    ("duplicate-cube-isolate", CUBE + [CUBE[0]], 0, 8, False),
    ("sparse-labels", [(5000, 6000)], 5000, 6000, True),
)


def evaluate(edges, start, end, positive, tactic, directory):
    edge_term = ", ".join(f"({u}, {v})" for u, v in edges)
    statement = f"ATPResearch.GraphReachability.Reachable [{edge_term}] {start} {end}"
    case = {"statement": statement if positive else f"¬ ({statement})", "imports": [MODULE]}
    file = directory / "proof.json"
    source = directory / "Search.lean"
    source.write_text(goal_source(case, "Export") +
                      f"\nset_option maxRecDepth 4096 in\ntheorem graph_proof : atp_target := by {tactic}\n"
                      f"#atp_export graph_proof {json.dumps(str(file))}\n", encoding="utf-8")
    code, output, elapsed = run_lean(source, 30)
    if code != 0:
        raise RuntimeError(output)
    info = list(messages(output, "information"))
    (cost,) = [line.split()[1:] for line in info if line.startswith("atp_graph_cost ")]
    (evidence,) = [line.split()[1:] for line in info if line.startswith("atp_graph_evidence ")]
    (checker_ns,) = [int(line.split()[1]) for line in info if line.startswith("atp_graph_checker_ns ")]
    runtime = [line.split()[1:] for line in info if line.startswith("atp_graph_runtime ")]
    stages = {}
    if runtime:
        ((decode, search),) = runtime
        stages = {"decode_ns": int(decode), "runtime_search_ns": int(search)}
    encoding = next((line.split()[1] for line in info if line.startswith("atp_graph_encoding ")), "list")
    data = file.read_bytes()
    checked = verify(case, data, 30, directory)
    if checked["status"] != "proved":
        raise RuntimeError(checked)
    return {
        "search_raw": int(cost[0]), "certificate_raw": int(cost[1]), "evidence": evidence, "encoding": encoding,
        "bytes": len(data), "digest": hashlib.sha256(data).hexdigest(),
        "process_seconds": elapsed, "checker_ns": checker_ns, **stages, **checked,
    }


def main():
    for label, *case in CASES:
        with tempfile.TemporaryDirectory() as work:
            directory = Path(work)
            baseline = evaluate(*case, "graph_reachability", directory)
            indexed = evaluate(*case, "graph_reachability_indexed", directory)
            print(json.dumps({"case": label, "baseline": baseline, "indexed": indexed}), flush=True)


if __name__ == "__main__":
    main()
