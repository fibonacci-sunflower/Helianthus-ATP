"""Compare list and bit-mask witnesses for closed reachable sets."""

import json
import tempfile
from pathlib import Path

from benchmarks.graph_reachability_runtime import RUNTIME_CASES, evaluate

LARGE_CYCLES = [(base + i, base + (i + 1) % 128)
                for base in (0, 128) for i in range(128)]
CASES = (
    *(case for case in RUNTIME_CASES if case[0] in {
        "oriented-cube-reverse", "two-petersens", "two-long-cycles",
    }),
    ("two-128-cycles", LARGE_CYCLES, 0, 255, False),
    ("sparse-barrier", [(5000, 6000)], 5000, 0, False),
)


def main():
    for label, *case in CASES:
        with tempfile.TemporaryDirectory() as work:
            directory = Path(work)
            listed = evaluate(*case, "graph_reachability_runtime", directory)
            packed = evaluate(*case, "graph_reachability_bit_barrier", directory)
            expected = "list" if label == "sparse-barrier" else "bits"
            if packed["encoding"] != expected or listed["evidence"] != packed["evidence"]:
                raise RuntimeError(f"unexpected evidence for {label}")
            print(json.dumps({"case": label, "list": listed, "packed": packed}), flush=True)


if __name__ == "__main__":
    main()
