#!/usr/bin/env python3
"""Summarize benchmark JSON Lines by split, baseline, and domain."""

import argparse
import json
from collections import defaultdict
from pathlib import Path
from statistics import median


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="+", type=Path)
    args = parser.parse_args()

    groups = defaultdict(list)
    configurations = {}
    seen = set()
    for path in args.files:
        for line in path.read_text(encoding="utf-8").splitlines():
            row = json.loads(line)
            split = row["split"]
            dataset = (row.get("suite", "public"), split)
            config = tuple(row[key] for key in (
                "dataset_sha256", "evaluator_sha256", "manifest_sha256",
                "toolchain", "max_heartbeats", "timeout_seconds",
            )) + tuple(row.get(key) for key in (
                "profile_sha256", "horn_sha256", "induction_sha256", "induction_cases_sha256", "joint_sha256",
                "mutual_motives_sha256", "residue_sha256", "transition_sha256",
            ))
            if configurations.setdefault(dataset, config) != config:
                parser.error(f"incompatible runs for {dataset}")
            key = (*dataset, row["baseline"], row["case"], row["repetition"])
            if key in seen:
                parser.error(f"duplicate run {key}")
            seen.add(key)
            groups[(*dataset, row["baseline"], row["domain"])].append(row)

    print(
        "suite\tsplit\tbaseline\tdomain\tproved/runs\tmedian_seconds\tmedian_peak_rss_KiB"
        "\tmedian_tactic_seconds\tmedian_tactic_heartbeats_raw\tmedian_proof_nodes"
    )
    for (suite, split, baseline, domain), rows in sorted(groups.items()):
        proved = sum(row["status"] == "proved" for row in rows)
        metrics = []
        for field, precision in (
            ("seconds", ".3f"), ("peak_rss_kib", ".0f"), ("tactic_seconds", ".6f"),
            ("tactic_heartbeats_raw", ".1f"), ("proof_nodes", ".1f"),
        ):
            values = [row[field] for row in rows if row.get(field) is not None]
            metrics.append(format(median(values), precision) if values else "NA")
        print(suite, split, baseline, domain, f"{proved}/{len(rows)}", *metrics, sep="\t")


if __name__ == "__main__":
    main()
