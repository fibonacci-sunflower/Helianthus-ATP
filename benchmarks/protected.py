#!/usr/bin/env python3
"""Prepare individual goals and verify data-only Lean certificates."""

import argparse
import hashlib
import json
import os
import re
import signal
import stat
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CASE_ID = re.compile(r"[A-Za-z0-9][A-Za-z0-9_-]*")
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")
MAX_CERTIFICATE_BYTES = 8 * 1024 * 1024
HEARTBEATS = 1_000_000
LEAN_MEMORY_MB = 3072
TRUE_INTRO = b'{"const":{"str":[{"str":[null,"True"]},"intro"]},"levels":[]}'


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def load_cases(corpus):
    raw = corpus.read_bytes()
    cases = json.loads(raw)
    if not isinstance(cases, list) or not cases:
        raise ValueError("the evaluator corpus must be a nonempty case list")
    public = [
        case
        for path in (ROOT / "benchmarks" / "data").glob("*.json")
        for case in json.loads(path.read_bytes())
    ]
    ids = {case["id"] for case in public}
    statements = {" ".join(case["statement"].split()) for case in public}
    public_families = {case["family"] for case in public}
    for case in cases:
        if not isinstance(case, dict) or not all(
            isinstance(case.get(key), str) and case[key].strip()
            for key in ("id", "domain", "family", "statement")
        ):
            raise ValueError("every case needs an ID, domain, family and statement")
        case_id = case["id"]
        if not CASE_ID.fullmatch(case_id) or case_id in ids:
            raise ValueError(f"invalid or repeated case ID {case_id!r}")
        statement = " ".join(case["statement"].split())
        if statement in statements or case["family"] in public_families:
            raise ValueError(f"duplicate statement or public benchmark family in {case_id!r}")
        imports = case.get("imports")
        if not isinstance(imports, list) or any(
            not isinstance(module, str) or not MODULE.fullmatch(module) for module in imports
        ):
            raise ValueError(f"invalid import list in {case_id!r}")
        ids.add(case_id)
        statements.add(statement)
    return {case["id"]: case for case in cases}, sha256(raw)


def goal_source(case, helper):
    imports = "".join(f"import {module}\n" for module in case["imports"])
    return (
        imports + f"import ATPResearch.Benchmark.{helper}\n\n"
        "set_option autoImplicit false\n"
        "set_option Elab.async false\n"
        f"set_option maxHeartbeats {HEARTBEATS}\n\n"
        f"abbrev atp_target : Prop :=\n  ({case['statement']})\n"
    )


def read_certificate(directory_fd, name):
    # The descriptor is relative to the staged directory and cannot follow a symlink.
    fd = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=directory_fd)
    with os.fdopen(fd, "rb") as handle:
        if not stat.S_ISREG(os.fstat(handle.fileno()).st_mode):
            raise ValueError("certificate is not a regular file")
        data = handle.read(MAX_CERTIFICATE_BYTES + 1)
    if len(data) > MAX_CERTIFICATE_BYTES:
        raise ValueError("certificate exceeds the byte limit")
    return data


def verify(case, data, timeout, directory):
    certificate = directory / "certificate.json"
    certificate.write_bytes(data)
    source = directory / "Verify.lean"
    source.write_text(
        goal_source(case, "Check") + f"\n#atp_check {json.dumps(str(certificate))}\n",
        encoding="utf-8",
    )
    command = [
        "lake", "env", "lean", "-t", "0", "-j", "1", "-M", str(LEAN_MEMORY_MB),
        "-DwarningAsError=true", "--json", str(source),
    ]
    started = time.perf_counter()
    with subprocess.Popen(
        command, cwd=ROOT, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, text=True, start_new_session=True,
    ) as process:
        try:
            output, _ = process.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.communicate()
            return {"status": "verification_timeout", "verification_seconds": time.perf_counter() - started}
    result = {"verification_seconds": time.perf_counter() - started}
    if process.returncode:
        return {**result, "status": "rejected"}
    reports = [
        message["data"].removeprefix("atp_verified ")
        for line in output.splitlines()
        if line.startswith("{")
        for message in [json.loads(line)]
        if message.get("severity") == "information"
        and message.get("data", "").startswith("atp_verified ")
    ]
    if len(reports) != 1:
        raise RuntimeError("trusted Lean checker did not emit exactly one verification result")
    return {**result, "status": "proved", **json.loads(reports[0])}


def score(cases, corpus_hash, submissions, timeout):
    provenance = {
        "corpus_sha256": corpus_hash,
        "manifest_sha256": sha256((ROOT / "lake-manifest.json").read_bytes()),
        "verifier_sha256": sha256(Path(__file__).read_bytes()),
        "lean_checker_sha256": sha256((ROOT / "ATPResearch/Benchmark/Check.lean").read_bytes()),
        "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "verification_timeout_seconds": timeout,
        "verification_heartbeats": HEARTBEATS,
        "max_lean_memory_mb": LEAN_MEMORY_MB,
    }
    directory_fd = os.open(submissions, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        with tempfile.TemporaryDirectory(prefix="atp-private-") as tmp:
            directory = Path(tmp)
            probe = verify({"imports": [], "statement": "True"}, TRUE_INTRO, timeout, directory)
            if probe["status"] != "proved":
                raise RuntimeError("trusted Lean verification self-check failed; run lake build")
            for case in cases.values():
                certificate_hash = None
                try:
                    data = read_certificate(directory_fd, f"{case['id']}.json")
                except FileNotFoundError:
                    result = {"status": "missing_certificate"}
                except (OSError, ValueError):
                    result = {"status": "invalid_certificate_file"}
                else:
                    certificate_hash = sha256(data)
                    result = verify(case, data, timeout, directory)
                print(json.dumps({
                    **provenance, "case": case["id"], "domain": case["domain"],
                    "family": case["family"], "certificate_sha256": certificate_hash,
                    **result,
                }), flush=True)
    finally:
        os.close(directory_fd)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--corpus", required=True, type=Path, help="evaluator-owned case JSON")
    actions = parser.add_subparsers(dest="action", required=True)
    prepare = actions.add_parser("prepare", help="emit exactly one assigned case")
    prepare.add_argument("case_id")
    check = actions.add_parser("verify", help="score staged CASE_ID.json certificates")
    check.add_argument("submissions", type=Path)
    check.add_argument("--timeout", type=float, default=30)
    args = parser.parse_args()
    try:
        cases, corpus_hash = load_cases(args.corpus)
        if args.action == "prepare":
            if args.case_id not in cases:
                parser.error("unknown case ID")
            print(goal_source(cases[args.case_id], "Export"), end="")
        else:
            if not 0 < args.timeout < float("inf"):
                parser.error("--timeout must be finite and positive")
            score(cases, corpus_hash, args.submissions, args.timeout)
    except (OSError, ValueError, RuntimeError) as error:
        parser.exit(1, f"{parser.prog}: {error}\n")


if __name__ == "__main__":
    main()
