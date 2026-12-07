"""Compare proof search on symbolic HashMap update chains with certificate replay."""

import argparse
import json
import tempfile
from pathlib import Path

from atp import messages, run_lean
from benchmarks.protected import goal_source, verify

IMPORTS = ["Helianthus.Search.FiniteMap", "Helianthus.Benchmark.Profile"]
REWRITES = (
    "Std.HashMap.getElem?_insert, Std.HashMap.getElem?_erase, Std.HashMap.getElem?_empty, "
    "beq_iff_eq, ite_eq_left, ite_eq_right, ite_true, ite_false, ite_self"
)
REWRITE = f"simp only [{REWRITES}, *]"
ARMS = {
    "rewrite": f"intros; {REWRITE}",
    "contextual-rewrite": f"intros; simp (config := {{ contextual := true }}) only [{REWRITES}, *]",
    "grind": "intros; grind",
    "query-split": "finite_map_lookup 64",
}


def binders(keys):
    return f"∀ (m : Std.HashMap Nat Nat) ({keys} : Nat), "


def reordered(width):
    keys = [f"k{i}" for i in range(width)]

    def lookup(order):
        chain = "m"
        for key in order:
            chain = f"({chain}.insert {key} v)"
        return f"{chain}[q]?"

    statement = (
        f"∀ (m : Std.HashMap Nat Nat) ({' '.join(keys)} q v : Nat), "
        f"{lookup(keys)} = {lookup(keys[::-1])}"
    )
    # Lay the subsequent case split inside the preceding miss branch.
    proof = [f"intro m {' '.join(keys)} q v"]
    for index, key in enumerate(keys):
        prefix = "" if index == 0 else "  " * (index - 1) + "· "
        proof.append(f"{prefix}by_cases h{index} : {key} = q")
        proof.append(f"{'  ' * index}· {REWRITE}")
    proof.append(f"{'  ' * (width - 1)}· {REWRITE}")
    return f"reversed-writes-{width}", statement, True, "\n".join(proof)


CASES = (
    ("latest-write", binders("a q v w") + "(m.insert a v |>.insert a w)[q]? = (m.insert a w)[q]?",
     True, f"intro m a q v w; by_cases h : a = q <;> {REWRITE}"),
    ("erase-then-insert-apart",
     binders("a b q v") + "a ≠ b → (m.erase a |>.insert b v)[q]? = (m.insert b v |>.erase a)[q]?",
     True, f"intro m a b q v hne; by_cases ha : a = q <;> by_cases hb : b = q <;> "
     f"first | ({REWRITE}; done) | (subst_vars; contradiction)"),
    *(reordered(width) for width in (2, 4, 8)),
    ("computed-value",
     binders("q v w") + "(m.insert q (v + w))[q]? = some (w + v)",
     True, "intros; simp [Nat.add_comm]"),
    ("erase-then-insert-may-alias",
     binders("a b q v") + "(m.erase a |>.insert b v)[q]? = (m.insert b v |>.erase a)[q]?",
     False, "intro h; have bad := h ∅ 0 0 0 1; simp at bad"),
    ("distinct-values-may-alias",
     binders("a b q v w") + "(m.insert a v |>.insert b w)[q]? = (m.insert b w |>.insert a v)[q]?",
     False, "intro h; have bad := h ∅ 0 0 0 1 2; simp at bad"),
)



def mixed(label, keys, values, left, right):
    def lookup(updates):
        chain = "m"
        for key, value in updates:
            operation = f"erase {key}" if value is None else f"insert {key} {value}"
            chain = f"({chain}.{operation})"
        return f"{chain}[q]?"

    binders_text = f"{' '.join(keys)} q {values}"
    statement = binders(binders_text) + f"{lookup(left)} = {lookup(right)}"
    cases = " <;> ".join(f"by_cases h{index} : {key} = q" for index, key in enumerate(keys))
    proof = f"intro m {binders_text}; {cases} <;> {REWRITE}"
    return label, statement, True, proof


GROUPED_CASES = (
    reordered(4),
    mixed("mixed-double-runs", "abcd", "v",
          [("a", "v"), ("b", "v"), ("c", None), ("d", None)],
          [("b", "v"), ("a", "v"), ("d", None), ("c", None)]),
    mixed("mixed-three-runs", "abcdef", "v w",
          [("a", "v"), ("b", "v"), ("c", None), ("d", None), ("e", "w"), ("f", "w")],
          [("b", "v"), ("a", "v"), ("d", None), ("c", None), ("f", "w"), ("e", "w")]),
    mixed("mixed-split-runs", "abc", "v",
          [("a", "v"), ("b", None), ("a", "v"), ("c", "v")],
          [("b", None), ("c", "v"), ("a", "v")]),
    mixed("mixed-distinct-value-control", "abc", "v w",
          [("a", "v"), ("b", None), ("a", "w"), ("c", "w")],
          [("b", None), ("c", "w"), ("a", "w")]),
    ("mixed-cross-run-alias",
     binders("a b c q v") +
     "(m.insert a v |>.insert b v |>.erase c)[q]? = (m.erase c |>.insert b v |>.insert a v)[q]?",
     False, "intro h; have bad := h ∅ 0 0 0 0 1; simp at bad"),
    CASES[-1],
)


PROPAGATION_CASES = (
    GROUPED_CASES[2],
    *GROUPED_CASES[3:5],
    mixed("shadowed-erase", "abcd", "v",
          [("a", None), ("b", "v"), ("a", None), ("c", None), ("d", None)],
          [("b", "v"), ("d", None), ("c", None), ("a", None)]),
    mixed("shadowed-write-wide-group", "abcde", "v w",
          [("a", "v"), ("b", None), ("a", "w"), ("c", "w"), ("d", "w"), ("e", "w")],
          [("b", None), ("e", "w"), ("c", "w"), ("d", "w"), ("a", "w")]),
    ("group-miss-computed-value",
     binders("a b q v w z") +
     "(m.insert q (v + w) |>.insert a z |>.insert b z)[q]? = "
     "(m.insert q (w + v) |>.insert a z |>.insert b z)[q]?",
     True, "intro m a b q v w z; rw [Nat.add_comm v w]"),
    ("group-miss-unshadowed-write",
     binders("a b c d q v w") +
     "(m.insert a v |>.insert b w |>.insert c w |>.erase d)[q]? = "
     "(m.insert c w |>.insert b w |>.erase d)[q]?",
     False, "intro h; have bad := h ∅ 0 1 1 1 0 1 2; simp [Std.HashMap.getElem?_insert, "
     "Std.HashMap.getElem?_erase] at bad"),
    GROUPED_CASES[-2],
)


def evaluate(case, tactic, work):
    source = work / "Search.lean"
    certificate = work / "proof.json"
    source.write_text(
        goal_source(case, "Export") + "\nset_option maxHeartbeats 200000 in\n"
        "theorem map_proof : atp_target := by\n  unfold atp_target\n  atp_profile\n"
        + "\n".join(f"    {line}" for line in tactic.splitlines())
        + f"\n#atp_export map_proof {json.dumps(str(certificate))}\n",
        encoding="utf-8",
    )
    code, output, elapsed = run_lean(source, 30)
    row = {"search_seconds": elapsed}
    for info in messages(output, "information"):
        if info.startswith("atp_tactic_work: "):
            _, heartbeats, nanoseconds = info.split()
            row.update(raw_heartbeats=int(heartbeats), tactic_ns=int(nanoseconds))
        elif info.startswith("atp_map_splits "):
            row["splits"] = int(info.split()[1])
    if code != 0:
        return {**row, "status": "timeout" if code is None else "open",
                "diagnostic": "\n".join(messages(output, "error"))}
    data = certificate.read_bytes()
    checked = verify(case, data, 30, work)
    if checked["status"] != "proved":
        raise RuntimeError(checked)
    return {**row, "status": "verified", "certificate_bytes": len(data), "verification": checked}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    suite = parser.add_mutually_exclusive_group()
    suite.add_argument("--grouped", action="store_true", help="run the equal-hit grouping experiment")
    suite.add_argument("--propagation", action="store_true", help="run the grouped-miss experiment")
    args = parser.parse_args()
    if args.propagation:
        cases = PROPAGATION_CASES
        arms = {
            "query-split": ARMS["query-split"],
            "grouped-split": "finite_map_lookup_grouped 64",
            "grouped-propagation": "finite_map_lookup_propagate 64",
        }
    elif args.grouped:
        cases = GROUPED_CASES
        arms = {**ARMS, "grouped-split": "finite_map_lookup_grouped 64"}
    else:
        cases, arms = CASES, ARMS
    for label, statement, valid, oracle in cases:
        case = {"statement": statement, "imports": IMPORTS}
        with tempfile.TemporaryDirectory(prefix="atp-finite-map-") as temp:
            work = Path(temp)
            oracle_case = case if valid else {**case, "statement": f"¬ ({statement})"}
            oracle_result = evaluate(oracle_case, oracle, work)
            if oracle_result["status"] != "verified":
                raise RuntimeError(f"{label} oracle failed: {oracle_result}")
            for name, tactic in arms.items():
                result = evaluate(case, tactic, work)
                if not valid and result["status"] == "verified":
                    raise RuntimeError(f"{name} proved false case {label}")
                print(json.dumps({"case": label, "true": valid, "arm": name, **result}), flush=True)


if __name__ == "__main__":
    main()
