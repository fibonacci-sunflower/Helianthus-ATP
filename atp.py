#!/usr/bin/env python3
"""Search for a Lean proof of a proposition and of its negation."""

import argparse
import json
import os
import re
import shlex
import shutil
import signal
import subprocess
import tempfile
import time
from itertools import groupby
from pathlib import Path

from benchmarks.protected import LEAN_MEMORY_MB, MODULE, ROOT, goal_source, verify
from benchmarks.run import ALLOWED_AXIOMS, AUTO_INDUCTION_SOLVERS, BASELINES, SOLVERS, audit, induction_tactic


PROOF_IMPORTS = (
    "Aesop",
    "ATPResearch.Search.Horn",
    "ATPResearch.Search.JointInduction",
    "ATPResearch.Search.Playground",
    "ATPResearch.Benchmark.Profile",
)
TACTICS = {**BASELINES, **SOLVERS, "rfl": "intros\nrfl", "decide": "decide"}
TACTICS.update({name: induction_tactic(name, {}) for name in AUTO_INDUCTION_SOLVERS})
ACCUMULATOR_REFUTERS = {
    "accumulator-counterexample": "equations_refute_accumulator",
    "accumulator-counterexample-staged": "equations_refute_accumulator_staged",
    "accumulator-counterexample-resumed": "equations_refute_accumulator_resumed",
    "accumulator-counterexample-forwarding": "equations_refute_accumulator_forwarding",
    "accumulator-counterexample-depth-two": "equations_refute_accumulator_depth_two",
}
TACTICS.update(ACCUMULATOR_REFUTERS)
TACTICS["disjunction-library"] = "atp_disjunction_library"
TACTICS["disjunction-direct"] = "atp_disjunction_direct"
LOOKUP_SOLVERS = {"disjunction-library", "disjunction-direct"}
PORTFOLIO = (
    "rfl", "decide", "induct-auto-periodic-table", "horn-demand", "omega", "grind", "aesop",
    "disjunction-library",
)
LEAN = ["lake", "env", "lean", "-t", "0", "-j", "1", "-M", str(LEAN_MEMORY_MB)]
DEFAULT_TIMEOUT = 90
SIMPLIFY = "simp_all (config := { failIfUnchanged := false })"
PARTIAL_TACTICS = (
    ("simplification", f"intros\n{SIMPLIFY}"),
    ("conjunction splitting", f"intros\nrepeat' apply And.intro\nall_goals {SIMPLIFY}"),
    ("left disjunct", f"intros\napply Or.inl\n{SIMPLIFY}"),
    ("right disjunct", f"intros\napply Or.inr\n{SIMPLIFY}"),
    ("ranked induction", "intros\natp_induct_partial 0"),
    ("alternate induction", "intros\natp_induct_partial 1"),
    ("Aesop", "aesop (config := { terminal := false, warnOnNonterminal := false, maxRuleApplications := 64 })"),
    ("refute left conjunct", f"atp_refute_conjunct 0\n{SIMPLIFY}"),
    ("refute right conjunct", f"atp_refute_conjunct 1\n{SIMPLIFY}"),
)


def run_lean(source, timeout):
    started = time.perf_counter()
    with subprocess.Popen(
        [*LEAN, "--json", str(source)], cwd=ROOT, stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, start_new_session=True,
    ) as process:
        try:
            output, _ = process.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            output, _ = process.communicate()
            return None, output, time.perf_counter() - started
        except KeyboardInterrupt:
            os.killpg(process.pid, signal.SIGKILL)
            raise
    return process.returncode, output, time.perf_counter() - started


def messages(output, severity=None):
    for line in output.splitlines():
        if line.startswith("{"):
            try:
                message = json.loads(line)
            except json.JSONDecodeError:
                continue
            if isinstance(message.get("data"), str) and (severity is None or message.get("severity") == severity):
                yield message["data"]


def search_source(case, certificate, args, solvers, heartbeats, *, sample):
    tactics = [("counterexample", f"atp_counterexample {args.max_nat}")] if sample else []
    tactics.extend((name, TACTICS[name]) for name in solvers)
    lines = [
        goal_source(case, "Export").rstrip(),
        f"set_option maxHeartbeats {heartbeats} in",
        "theorem atp_search_proof : atp_target := by",
        "  atp_profile",
        "    atp_try_search",
        "      first",
    ]
    for name, tactic in tactics:
        lines.append(f"      | atp_attempt {json.dumps(name)} =>")
        lines.extend(f"          {line.strip()}" for line in tactic.splitlines())
    lines.append(f"#atp_export atp_search_proof {json.dumps(str(certificate), ensure_ascii=False)}")
    return "\n".join(lines) + "\n"


def render_proof(case, certificate, timeout):
    with tempfile.TemporaryDirectory(prefix="atp-source-") as temp:
        directory = Path(temp)
        renderer = directory / "Render.lean"
        theorem = directory / "Theorem.txt"
        candidate = directory / "Proof.lean"
        preamble = goal_source(case, "Check")
        driver = (
            "import ATPResearch.Benchmark.Render\n" + preamble
            + "\nset_option maxRecDepth 4096\n"
            + f"#atp_check {json.dumps(str(certificate), ensure_ascii=False)}\n"
        )
        diagnostic = "Lean could not render the verified certificate"
        for options in ("", "set_option pp.all true\n"):
            theorem.unlink(missing_ok=True)
            renderer.write_text(
                driver + options + f"#atp_render {json.dumps(str(theorem), ensure_ascii=False)}\n",
                encoding="utf-8",
            )
            code, _, _ = run_lean(renderer, timeout)
            if code != 0 or not theorem.is_file():
                if code is None:
                    diagnostic = "Lean source rendering timed out"
                continue
            source = (
                preamble + "\nset_option maxRecDepth 4096\n\n"
                + theorem.read_text(encoding="utf-8") + "\n#print axioms atp_proof\n"
            )
            candidate.write_text(source, encoding="utf-8")
            code, output, _ = run_lean(candidate, timeout)
            axioms = audit("\n".join(messages(output, "information")), theorem="atp_proof")
            if code == 0 and axioms is not None and set(axioms) <= ALLOWED_AXIOMS:
                return source, None
            diagnostic = "Lean source verification timed out" if code is None else "Lean rejected the rendered proof"
        return None, diagnostic


def save_proof(case, data, args):
    output_dir = args.output_dir
    output_dir.mkdir(parents=True, exist_ok=True)
    directory = Path(tempfile.mkdtemp(prefix="proof-", dir=output_dir))
    certificate = directory / "certificate.json"
    replay = directory / "Verify.lean"
    try:
        certificate.write_bytes(data)
        replay.write_text(
            goal_source(case, "Check") + f"\n#atp_check {json.dumps(str(certificate), ensure_ascii=False)}\n",
            encoding="utf-8",
        )
    except (OSError, KeyboardInterrupt):
        shutil.rmtree(directory, ignore_errors=True)
        raise
    saved = {
        "certificate": str(certificate),
        "replay_file": str(replay),
        "replay_command": [*LEAN, str(replay)],
    }
    if args.lean_source:
        try:
            source, diagnostic = render_proof(case, certificate, args.timeout)
            if source is not None:
                proof = directory / "Proof.lean"
                staged = directory / ".Proof.lean.tmp"
                try:
                    staged.write_text(source, encoding="utf-8")
                    staged.replace(proof)
                finally:
                    staged.unlink(missing_ok=True)
                saved["proof_source"] = {"status": "verified", "file": str(proof), "command": [*LEAN, str(proof)]}
            else:
                saved["proof_source"] = {"status": "unavailable", "diagnostic": diagnostic}
        except OSError as error:
            saved["proof_source"] = {"status": "unavailable", "diagnostic": str(error)}
    return saved


def search_worker(case, args, directory, solvers, heartbeats, *, sample, isolated):
    source = directory / "Search.lean"
    certificate = directory / "exported.json"
    certificate.unlink(missing_ok=True)
    source.write_text(search_source(case, certificate, args, solvers, heartbeats, sample=sample), encoding="utf-8")
    code, output, elapsed = run_lean(source, args.timeout)
    result = {"search_seconds": elapsed}
    witness = None
    for message in messages(output):
        if match := re.fullmatch(r"atp_tactic_work: (\d+) (\d+)", message):
            result["raw_heartbeats"] = int(match[1])
            result["tactic_seconds"] = int(match[2]) / 1e9
        elif message.startswith("atp_search_found "):
            result["solver"] = message.removeprefix("atp_search_found ")
        elif message.startswith("atp_search_witness "):
            witness = json.loads(message.removeprefix("atp_search_witness "))
        elif message.startswith("atp_joint_schedule_work: "):
            result["route"] = message.split()[1]
        elif message.startswith("atp_accumulator_refute_route: "):
            result["route"] = message.removeprefix("atp_accumulator_refute_route: ")
        elif message.startswith("atp_joint_periodic_proof: "):
            result["periodic_proof"] = message.split()[1]
    if code is None:
        return {**result, "status": "timeout"}
    if code != 0:
        if isolated and any(marker in output for marker in ("lean::memory_exception", "excessive memory consumption")):
            return {**result, "status": "resource_limit", "diagnostic": "Library lookup reached Lean's memory limit."}
        if "atp_search_exhausted" in output:
            return {**result, "status": "exhausted"}
        if any(hint in output for hint in ("maximum number of heartbeats", "maximum recursion depth")):
            return {**result, "status": "resource_limit"}
        return {**result, "status": "error", "diagnostic": "\n".join(messages(output, "error")) or output.strip()}
    if "solver" not in result or not certificate.is_file():
        return {**result, "status": "error", "diagnostic": "Lean returned no proof certificate"}
    data = certificate.read_bytes()
    checked = verify(case, data, args.timeout, directory)
    result["verification"] = {**checked, "certificate_bytes": len(data)}
    if checked["status"] != "proved":
        return {**result, "status": "verification_failed"}
    if witness is not None:
        result["witness"] = witness
    return {**result, "status": "verified", **save_proof(case, data, args)}


def search(case, args, directory):
    stages = [(lookup is not None, list(names)) for lookup, names in
              groupby(args.solver or PORTFOLIO, key=lambda name: name if name in LOOKUP_SOLVERS else None)]
    if stages[0][0]:
        stages.insert(0, (False, []))
    remaining = args.heartbeats
    totals = {"search_seconds": 0.0}
    lookups = []
    status = "exhausted"
    for index, (isolated, solvers) in enumerate(stages):
        if remaining == 0:
            status = "resource_limit"
            break
        # An isolated worker that aborts may never report a heartbeat count.
        # Reserve only part of the budget so later requested tactics can still run.
        budget = min(50_000, max(1, remaining // 2)) if isolated else remaining
        result = search_worker(case, args, directory, solvers, budget, sample=index == 0, isolated=isolated)
        for metric in ("search_seconds", "raw_heartbeats", "tactic_seconds"):
            if metric in result:
                totals[metric] = totals.get(metric, 0) + result[metric]
        if isolated:
            lookups.append({key: result[key] for key in
                            ("status", "search_seconds", "raw_heartbeats", "diagnostic") if key in result})
        if result["status"] in ("verified", "verification_failed", "error"):
            return {**result, **totals, **({"lookup_attempts": lookups} if lookups else {})}
        if result["status"] != "exhausted":
            status = result["status"]
        used = (result["raw_heartbeats"] + 999) // 1000 if "raw_heartbeats" in result else budget
        remaining = max(0, remaining - min(budget, used))
    return {**totals, "status": status, **({"lookup_attempts": lookups} if lookups else {})}


def search_partial(case, args, directory):
    directory.mkdir()
    tactics = list(PARTIAL_TACTICS)
    tactics.extend((
        f"refute instance {index}", f"atp_refute_at {index}\n{SIMPLIFY}",
    ) for index in range(min(args.max_nat, 1) + 1))
    source = directory / "Partial.lean"
    preamble = goal_source({
        **case, "imports": [*case["imports"], "ATPResearch.Search.Partial"],
    }, "Export")
    lines = [preamble.rstrip()]
    paths = {}
    for index, (method, tactic) in enumerate(tactics):
        certificate = directory / f"candidate-{index}.json"
        paths[str(certificate)] = index
        lines.extend((
            f"set_option maxHeartbeats {min(args.heartbeats, 25_000)} in",
            f"#atp_condition atp_candidate_{index} {json.dumps(str(certificate), ensure_ascii=False)} "
            f"{json.dumps(method)} via",
            *(f"  {line}" for line in tactic.splitlines()),
        ))
    source.write_text("\n".join(lines) + "\n", encoding="utf-8")
    code, output, elapsed = run_lean(source, args.timeout)
    candidates = [
        json.loads(message.removeprefix("atp_partial "))
        for message in messages(output, "information") if message.startswith("atp_partial ")
    ]
    ranked = sorted(
        (candidate for candidate in candidates if candidate["file"] in paths),
        key=lambda candidate: (
            len(candidate["obligations"]), candidate["obligation_nodes"], paths[candidate["file"]],
        ),
    )
    replay_deadline = time.perf_counter() + args.timeout
    for candidate in ranked:
        remaining = replay_deadline - time.perf_counter()
        if remaining <= 0:
            return elapsed, "verification_timeout", None
        data = Path(candidate["file"]).read_bytes()
        condition = candidate["condition"]
        proof_case = case if condition is None else {
            **case, "statement": f"(\n{condition}\n) → (\n{case['statement']}\n)",
        }
        checked = verify(proof_case, data, remaining, directory)
        if checked["status"] == "proved":
            finding = {
                "condition": condition,
                "obligations": candidate["obligations"],
                "solver": candidate["method"],
                "attempt_seconds": candidate["tactic_ns"] / 1e9,
                "verification": {**checked, "certificate_bytes": len(data)},
            }
            return elapsed, "verified", (finding, proof_case, data)
    if code is None:
        return elapsed, "timeout", None
    return elapsed, "no_verified_result", None


def recover_partial(cases, report, args, directory):
    findings = {}
    for key, case in cases.items():
        elapsed, status, found = search_partial(case, args, directory / key)
        report[key]["partial_search_seconds"] = elapsed
        report[key]["partial_search_status"] = status
        if found:
            findings[key] = found
    completed = {key for key, (finding, _, _) in findings.items() if finding["condition"] is None}
    for key, (finding, case, data) in findings.items():
        if completed and key not in completed:
            report[key]["partial_search_status"] = "conditional_superseded"
            continue
        saved = save_proof(case, data, args)
        side = report[key]
        if key in completed:
            side.update(
                status="verified", solver=finding["solver"], verification=finding["verification"],
                discovery="partial_search",
                **saved,
            )
        else:
            side["conditional"] = {**finding, **saved}


def run(statement, args):
    solver_imports = (
        ("ATPResearch.Search.Equations",)
        if ACCUMULATOR_REFUTERS.keys() & set(args.solver or ())
        else ()
    )
    imports = list(dict.fromkeys((*PROOF_IMPORTS, *solver_imports, *args.imports)))
    report = {
        "statement": statement,
        "imports": args.imports,
        "solvers": list(args.solver or PORTFOLIO),
        "timeout_seconds": args.timeout,
        "heartbeats": args.heartbeats,
        "max_nat": args.max_nat,
        "toolchain": (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip(),
    }
    with tempfile.TemporaryDirectory(prefix="atp-playground-") as temp:
        directory = Path(temp)
        prepare = directory / "Target.lean"
        prepare.write_text(
            "".join(f"import {module}\n" for module in imports) +
            "set_option autoImplicit false\n" +
            f"#atp_prepare_prop {json.dumps(statement, ensure_ascii=False)}\n",
            encoding="utf-8",
        )
        code, output, report["preparation_seconds"] = run_lean(prepare, args.timeout)
        if code != 0:
            details = "\n".join(messages(output, "error")) or output.strip()
            if code is None:
                details = (
                    f"Statement preparation timed out after {args.timeout:g} seconds while loading imports "
                    "or elaborating the proposition. Use --timeout SECONDS to allow more time."
                    + (f"\n{details}" if details else "")
                )
            return {
                **report, "result": "error",
                "diagnostic": details,
            }, 2
        cases = {
            "statement_search": {"imports": imports, "statement": statement},
            "negation_search": {"imports": imports, "statement": f"¬(\n{statement}\n)"},
        }
        for key, case in cases.items():
            report[key] = search(case, args, directory)
        if all(report[key]["status"] in ("exhausted", "resource_limit", "timeout") for key in cases):
            recover_partial(cases, report, args, directory)
    positive, negative = (report[key]["status"] for key in ("statement_search", "negation_search"))
    if positive == negative == "verified":
        report["result"] = "error"
        report["diagnostic"] = "Both polarities verified. Inspect the imported environment."
        return report, 2
    if "verified" in (positive, negative):
        report["result"] = "proved" if positive == "verified" else "disproved"
        return report, 0
    if {"verification_failed", "error"}.intersection((positive, negative)):
        report["result"] = "error"
        return report, 2
    report["result"] = "inconclusive"
    return report, 1


def display_proof(found, label="Proof"):
    checked = found["verification"]
    print(f"  Replay       {checked['status']} in {checked['verification_seconds']:.3f} s")
    if checked["status"] == "proved":
        print(f"  {label:<12} {found['certificate']}")
        print(f"               {checked['proof_nodes']:,} nodes, {checked['certificate_bytes']:,} bytes")
        print(f"  Axioms       {', '.join(checked['axioms']) or 'none'}")
        print(f"  Recheck      {shlex.join(found['replay_command'])}")
    if source := found.get("proof_source"):
        if source["status"] == "verified":
            print(f"  Lean source  {source['file']}")
            print(f"  Check source {shlex.join(source['command'])}")
        else:
            print(f"  Lean source  {source['diagnostic']}")


def display(report):
    print(f"Result  {report['result']}")
    if "diagnostic" in report:
        print(report["diagnostic"])
    for key, label in (("statement_search", "Statement"), ("negation_search", "Negation")):
        side = report.get(key)
        if side is None:
            continue
        seconds = side["search_seconds"]
        if side.get("discovery") == "partial_search":
            seconds += side["partial_search_seconds"]
        print(f"\n{label}  {side['status'].replace('_', ' ')} in {seconds:.3f} s")
        if "tactic_seconds" in side:
            print(f"  Tactic time  {side['tactic_seconds']:.3f} s, {side['raw_heartbeats']:,} raw heartbeats")
        if "solver" in side:
            print(f"  Solver       {side['solver']}")
        if "route" in side and side["route"] != "failed":
            route = side["route"]
            if side.get("periodic_proof") in ("table", "packed", "residue", "history", "history_table"):
                route += f" ({side['periodic_proof'].replace('_', ' ')})"
            print(f"  Route        {route}")
        if "witness" in side:
            print(f"  Witness      {', '.join(side['witness'])}")
        if "diagnostic" in side:
            print(side["diagnostic"])
        if "verification" in side:
            display_proof(side)
        for lookup in side.get("lookup_attempts", []):
            if diagnostic := lookup.get("diagnostic"):
                print(f"  Lookup       {diagnostic}")
            elif lookup["status"] == "timeout":
                print(f"  Lookup       Timed out after {lookup['search_seconds']:.3f} s")
        if "partial_search_seconds" in side:
            print(f"  Partial search  {side['partial_search_seconds']:.3f} s")
        if conditional := side.get("conditional"):
            print(f"  Verified conditional proof from {conditional['solver']}")
            print(f"  Sufficient condition for the {label.lower()}")
            for line in conditional["condition"].splitlines():
                print(f"    {line}")
            display_proof(conditional, "Conditional")
        elif side.get("partial_search_status") == "no_verified_result":
            print("  No useful verified condition found")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--statement", help="a Lean term of type Prop")
    inputs.add_argument("--statement-file", type=Path, help="file containing a single Lean proposition")
    parser.add_argument("--import", dest="imports", action="append", default=[], metavar="MODULE",
                        help="import a built Lean module; repeat for multiple modules")
    parser.add_argument("--solver", choices=sorted(TACTICS), action="append",
                        help="run the chosen tactics in order; repeat this option to build a portfolio")
    parser.add_argument("--timeout", type=float, default=DEFAULT_TIMEOUT,
                        help="seconds per Lean process, including startup (default %(default)s)")
    parser.add_argument("--heartbeats", type=int, default=200_000, help="Lean heartbeat budget per search")
    parser.add_argument("--max-nat", type=int, default=32, help="largest Nat witness to sample (default 32)")
    parser.add_argument("--output-dir", type=Path, default=ROOT / "results" / "proofs",
                        help="directory for independently verified proofs")
    parser.add_argument("--lean-source", action="store_true", help="also save a rechecked Lean proof term")
    parser.add_argument("--json", action="store_true", help="emit machine-readable results")
    args = parser.parse_args()
    if not 0 < args.timeout < float("inf") or args.heartbeats < 1 or args.max_nat < 0:
        parser.error("timeout and heartbeats must be positive, and max-nat must be nonnegative")
    if any(not MODULE.fullmatch(module) for module in args.imports):
        parser.error("each --import must be a Lean module name")
    if shutil.which("lake") is None:
        parser.error("Lake is required; run lake build after installing the pinned Lean toolchain")
    try:
        statement = (args.statement if args.statement_file is None
                     else args.statement_file.read_text(encoding="utf-8")).strip()
        if not statement:
            parser.error("the proposition is empty")
        args.output_dir = args.output_dir.resolve()
        report, code = run(statement, args)
    except (OSError, RuntimeError, ValueError) as error:
        report, code = {"result": "error", "diagnostic": str(error)}, 2
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    else:
        display(report)
    return code


if __name__ == "__main__":
    raise SystemExit(main())
