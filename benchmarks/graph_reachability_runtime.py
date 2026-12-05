"""Measure checked reachability using executable versus reduced BFS."""

import json
import tempfile
from pathlib import Path

from benchmarks.graph_reachability_transfer import CASES, evaluate

# A constructed full-component traversal with more edges than the sourced controls.
TWO_CYCLES = [(base + i, base + (i + 1) % 64)
              for base in (0, 64) for i in range(64)]
RUNTIME_CASES = (*CASES, ("two-long-cycles", TWO_CYCLES, 0, 127, False))
REDUCTION_CONTROLS = {"cube-antipodes", "two-petersens"}


def main():
    for label, *case in RUNTIME_CASES:
        with tempfile.TemporaryDirectory() as work:
            directory = Path(work)
            modes = {
                "runtime": "graph_reachability_runtime",
                "runtime_indexed": "graph_reachability_runtime_indexed",
            }
            if label in REDUCTION_CONTROLS:
                modes["reduction"] = "graph_reachability"
            results = {name: evaluate(*case, tactic, directory) for name, tactic in modes.items()}
            if results["runtime"]["digest"] != results["runtime_indexed"]["digest"]:
                raise RuntimeError(f"{label}: expected identical certificates from both executable routes")
            print(json.dumps({"case": label, **results}), flush=True)


if __name__ == "__main__":
    main()
