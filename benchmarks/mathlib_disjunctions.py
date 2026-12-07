"""Compare imported theorem lookup strategies on a pinned Mathlib slice."""

import argparse
import json
import os
import subprocess
import tempfile
import time
from itertools import product
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

from atp import LEAN, LOOKUP_SOLVERS, PORTFOLIO, PROOF_IMPORTS, TACTICS, run, run_lean, search

MODULES = {
    "core": None,
    "prime": "Mathlib.Data.Nat.Prime.Infinite",
    "set": "Mathlib.Data.Set.Basic",
    "irrational": "Mathlib.NumberTheory.Real.Irrational",
    "rpow": "Mathlib.Analysis.SpecialFunctions.Pow.Real",
    "image": "Mathlib.Data.Set.Image",
}
MATHLIB_REVISION = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
CASES = (
    ("prime-left", "∀ n : Nat, (∃ p, n ≤ p ∧ Nat.Prime p) ∨ Nat.Prime 1",
     True, "intro n; exact Or.inl (Nat.exists_infinite_primes n)"),
    ("set-right", "∀ s t u : Set Nat, False ∨ s ∩ (t ∪ u) = (s ∩ t) ∪ (s ∩ u)",
     True, "intro s t u; exact Or.inr (Set.inter_union_distrib_left s t u)"),
    ("irrational-right", "Irrational (Real.sqrt 1) ∨ Irrational (Real.sqrt 2)",
     True, "exact Or.inr irrational_sqrt_two"),
    ("irrational-sqrt-three", "Irrational (Real.sqrt 3)",
     True, "apply Nat.Prime.irrational_sqrt\ndecide"),
    ("irrational-sqrt-six", "Irrational (Real.sqrt 6)",
     True, "apply irrational_sqrt_ofNat_iff.mpr\ndecide +kernel"),
    ("irrational-sqrt-four", "Irrational (Real.sqrt 4)",
     False, "intro h\nexact (irrational_sqrt_ofNat_iff.mp h) ⟨2, rfl⟩"),
    ("irrational-symbolic-sqrt",
     "∀ z lo : Int, 0 ≤ lo → lo < z → ¬IsSquare z → Irrational (Real.sqrt (z : Real))",
     True, """intro z lo h₀ hlt hn
exact (irrational_sqrt_intCast_iff_of_nonneg (by omega : 0 ≤ z)).mpr hn"""),
    ("irrational-symbolic-transcendental",
     "∀ x : Real, Transcendental ℚ x → Irrational x",
     True, "intro x h; exact h.irrational"),
    ("irrational-symbolic-missing-sign",
     "∀ z : Int, ¬IsSquare z → Irrational (Real.sqrt (z : Real))",
     False, """intro claim
have bad := claim (-1) (by decide +kernel)
have eq : Real.sqrt ((-1 : Int) : Real) = 0 :=
  Real.sqrt_eq_zero_of_nonpos (by norm_num)
exact not_irrational_zero (eq ▸ bad)"""),
    ("image-symbolic-local-injective",
     "∀ (f : Nat → Nat) (s t : Set Nat), "
     "(∀ x ∈ t, ∀ y ∈ s, f x = f y → x = y) → f '' (s ∩ t) = f '' s ∩ f '' t",
     True, "intro f s t h; exact Set.image_inter_on h"),
    ("image-ranked-sdiff",
     "∀ (f : Nat → Nat) (s t : Set Nat), Function.Injective f → f '' (s \\ t) = f '' s \\ f '' t",
     True, "intro f s t hf; exact Set.image_sdiff hf s t"),
    ("image-ranked-subset-range",
     "∀ (f : Nat → Nat) (s : Set Nat), s ⊆ Set.range f → f '' (f ⁻¹' s) = s",
     True, "intro f s hs; exact Set.image_preimage_eq_of_subset hs"),
    ("irrational-ranked-sqrt-mul",
     "∀ x y : Real, 0 ≤ x → Real.sqrt (x * y) = Real.sqrt x * Real.sqrt y",
     True, "intro x y hx; exact Real.sqrt_mul hx y"),
    ("irrational-ranked-sqrt-div-positive",
     "∀ x y : Real, 0 < y → Real.sqrt (x / y) = Real.sqrt x / Real.sqrt y",
     True, "intro x y hy; exact Real.sqrt_div' x hy.le"),
    ("irrational-ranked-sqrt-mul-unconditional",
     "∀ x y : Real, Real.sqrt (x * y) = Real.sqrt x * Real.sqrt y",
     False, """intro claim
have bad := claim (-1) (-1)
norm_num [Real.sqrt_eq_zero_of_nonpos (by norm_num : (-1 : Real) ≤ 0)] at bad"""),
    ("irrational-order-sqrt-zero",
     "∀ x : Real, x < 0 → Real.sqrt x = 0",
     True, "intro x hx; exact Real.sqrt_eq_zero_of_nonpos hx.le"),
    ("irrational-order-sqrt-zero-missing",
     "∀ x : Real, Real.sqrt x = 0",
     False, "intro h; simpa using h 1"),
    ("irrational-order-bernoulli",
     "∀ x : Real, -1 < x → Real.sqrt (1 + x) ≤ 1 + x / 2",
     True, "intro x hx; exact Real.sqrt_one_add_le hx.le"),
    ("rpow-order-mul",
     "∀ x y z : Real, 0 < x → x ^ (y * z) = (x ^ y) ^ z",
     True, "intro x y z hx; exact Real.rpow_mul hx.le y z"),
    ("rpow-order-div",
     "∀ x y z : Real, 0 < x → 0 < y → (x / y) ^ z = x ^ z / y ^ z",
     True, "intro x y z hx hy; exact Real.div_rpow hx.le hy.le z"),
    ("prime-reversed-bound", "∀ n : Nat, (∃ p, p ≤ n ∧ Nat.Prime p) ∨ False",
     False, """intro claim
rcases claim 0 with ⟨p, bound, prime⟩ | impossible
· have := prime.two_le
  omega
· exact impossible"""),
    ("set-wrong-connective", "∀ s t u : Set Nat, s ∩ (t ∪ u) = (s ∩ t) ∩ (s ∩ u) ∨ False",
     False, """intro claim
have instanceProof := claim Set.univ Set.univ ∅
rcases instanceProof with equality | impossible
· have member : 0 ∈ (Set.univ : Set Nat) ∩ (Set.univ ∪ ∅) := by simp
  rw [equality] at member
  simpa using member
· exact impossible"""),
    ("irrational-square-roots", "Irrational (Real.sqrt 0) ∨ Irrational (Real.sqrt 1)",
     False, "simp"),
    ("image-union", "∀ (f : Nat → Nat) (s t : Set Nat), f '' (s ∪ t) = f '' s ∪ f '' t ∨ False",
     True, "intro f s t; exact Or.inl (Set.image_union f s t)"),
    ("image-wrong-connective",
     "∀ (f : Nat → Nat) (s t : Set Nat), f '' (s ∪ t) = f '' s ∩ f '' t ∨ False",
     False, """intro claim
rcases claim id Set.univ ∅ with equality | impossible
· have member : 0 ∈ id '' ((Set.univ : Set Nat) ∪ ∅) := by simp
  rw [equality] at member
  simpa using member
· exact impossible"""),
    ("image-inter-subset",
     "∀ (f : Nat → Nat) (s t : Set Nat), False ∨ f '' (s ∩ t) ⊆ f '' s ∩ f '' t",
     True, "intro f s t; exact Or.inr (Set.image_inter_subset f s t)"),
    ("image-inter-reversed",
     "∀ (f : Nat → Nat) (s t : Set Nat), False ∨ f '' s ∩ f '' t ⊆ f '' (s ∩ t)",
     False, """intro claim
rcases claim (fun _ => 0) {0} {1} with impossible | subset
· exact impossible
· have member : 0 ∈ (fun _ : Nat => (0 : Nat)) '' ({0} : Set Nat) ∩
      (fun _ : Nat => (0 : Nat)) '' ({1} : Set Nat) := ⟨⟨0, by simp, rfl⟩, ⟨1, by simp, rfl⟩⟩
  obtain ⟨x, hx, _⟩ := subset member
  have zero : x = 0 := by simpa using hx.1
  have one : x = 1 := by simpa using hx.2
  omega"""),
    ("image-inter-injective",
     "∀ (f : Nat → Nat) (s t : Set Nat), Function.Injective f → False ∨ f '' (s ∩ t) = f '' s ∩ f '' t",
     True, "intro f s t hf; exact Or.inr (Set.image_inter hf)"),
    ("image-inter-preimage",
     "∀ (f : Nat → Nat) (s t : Set Nat), f '' (s ∩ f ⁻¹' t) = f '' s ∩ t ∨ False",
     True, "intro f s t; exact Or.inl (Set.image_inter_preimage f s t)"),
    ("image-nested-wrong-connective",
     "∀ (f : Nat → Nat) (s t u : Set Nat), f '' ((s ∪ t) ∩ u) = f '' (s ∩ u) ∩ f '' (t ∩ u)",
     False, """intro claim
have equality := claim id ({0} : Set Nat) ∅ Set.univ
have member : 0 ∈ id '' ((({0} : Set Nat) ∪ ∅) ∩ Set.univ) := by simp
rw [equality] at member
simpa using member"""),
    ("image-square-idempotent",
     "∀ (f : Nat → Nat) (s : Set Nat), f '' (f '' s) = f '' s",
     False, """intro claim
have equality := claim (fun n => if n = 0 then 1 else 0) {0}
simp at equality"""),
    ("image-square-intersection-inclusion",
     "∀ (f : Nat → Nat) (s t : Set Nat), f '' (f '' (s ∩ t)) ⊆ f '' s ∩ f '' t",
     False, """intro claim
let swap (n : Nat) : Nat := if n = 0 then 1 else 0
have subset := claim swap ({0} : Set Nat) {0}
have hit : (0 : Nat) ∈ swap '' (swap '' (({0} : Set Nat) ∩ {0})) := by simp [swap]
have miss := subset hit
simp [swap] at miss"""),
    ("image-cube-vs-first",
     "∀ (f : Nat → Nat) (s : Set Nat), f '' (f '' (f '' s)) = f '' s",
     False, """intro claim
have equality := claim (fun n => if n = 0 then 1 else if n = 1 then 2 else 0) {0}
simp at equality"""),
    ("image-collapse-after-two",
     "∀ (f : Nat → Nat) (s t : Set Nat), f '' (f '' s) ∩ f '' (f '' t) ⊆ "
     "f '' (f '' (s ∩ t)) ∪ (f '' s ∩ f '' t)",
     False, """intro claim
let chain (n : Nat) : Nat := if n = 0 then 1 else 2
have subset := claim chain ({0} : Set Nat) {1}
have hit : (2 : Nat) ∈ chain '' (chain '' ({0} : Set Nat)) ∩
    chain '' (chain '' ({1} : Set Nat)) := by simp [chain]
have miss := subset hit
simp [chain] at miss"""),
    ("image-eighth-vs-second",
     "∀ (f : Nat → Nat) (s : Set Nat), f '' (f '' (f '' (f '' (f '' (f '' (f '' (f '' s))))))) = f '' (f '' s)",
     False, """intro claim
have equality := claim (fun n => if n = 0 then 1 else if n = 1 then 2 else if n = 2 then 3 else 0) {0}
simp at equality"""),
    ("image-eighth-vs-second-wrapped",
     "∀ (f : Nat → Nat) (s : Set Nat), "
     "f '' (f '' (f '' (f '' (f '' (f '' (f '' (f '' s))))))) = f '' (f '' s) ∨ False",
     False, """intro claim
rcases claim (fun n => if n = 0 then 1 else if n = 1 then 2 else if n = 2 then 3 else 0) {0} with eq | bad
· simp at eq
· exact bad"""),
    ("image-square-union",
     "∀ (f : Nat → Nat) (s t : Set Nat), f '' (f '' (s ∪ t)) = f '' (f '' s) ∪ f '' (f '' t)",
     True, "intro f s t; simp only [Set.image_union]"),
    ("image-square-intersection-equality",
     "∀ (f : Nat → Nat) (s : Set Nat), f '' (f '' s) ∩ s = f '' s",
     False, """intro claim
have equality := claim (fun _ => 1) ({0} : Set Nat)
have member : (1 : Nat) ∈ (fun _ => (1 : Nat)) '' ({0} : Set Nat) := by simp
rw [← equality] at member
simpa using member"""),
    ("image-inter-unconditional",
     "∀ (f : Nat → Nat) (s t : Set Nat), f '' (s ∩ t) = f '' s ∩ f '' t",
     False, """intro claim
let collapse : Nat → Nat := fun _ => 0
have eq := claim collapse ({0} : Set Nat) {1}
have hit : (0 : Nat) ∈ collapse '' ({0} : Set Nat) ∩ collapse '' ({1} : Set Nat) := by simp [collapse]
rw [← eq] at hit
simpa [collapse] using hit"""),
    ("image-composition-dropped-inner",
     "∀ (f g : Nat → Nat) (s : Set Nat), f '' (g '' s) = f '' s",
     False, """intro claim
have eq := claim id (fun _ => 1) ({0} : Set Nat)
simpa using eq"""),
    ("image-difference-unconditional",
     "∀ (f : Nat → Nat) (s t : Set Nat), f '' (s \\ t) = f '' s \\ f '' t",
     False, """intro claim
let collapse : Nat → Nat := fun _ => 0
have eq := claim collapse ({0} : Set Nat) {1}
have hit : (0 : Nat) ∈ collapse '' (({0} : Set Nat) \\ {1}) := by
  exact ⟨0, by simp, rfl⟩
rw [eq] at hit
simpa [collapse] using hit"""),
)
HOLDOUT = (
    ("core-nat-square", "∀ n : Nat, (n + 1)^2 = n^2 + 2*n + 1", True, "grind"),
    ("core-int-order", "∀ x y : Int, x + 3 ≤ y → x < y", True, "omega"),
    ("core-list-reverse", "∀ xs : List Nat, xs.reverse.reverse = xs",
     True, "exact List.reverse_reverse"),
    ("core-nat-false", "∀ n : Nat, n + 1 = n", False, "intro h; have := h 0; omega"),
    ("image-preimage-union",
     "∀ (f : Nat → Nat) (s t : Set Nat), False ∨ f ⁻¹' (s ∪ t) = f ⁻¹' s ∪ f ⁻¹' t",
     True, "intro f s t; exact Or.inr Set.preimage_union"),
    ("irrational-neg-equivalence", "∀ x : Real, (Irrational (-x) ↔ Irrational x) ∨ False",
     True, "intro x; exact Or.inl irrational_neg_iff"),
    ("irrational-integer-square-root",
     "∀ z : Int, False ∨ (Irrational (Real.sqrt (z : Real)) ↔ ¬IsSquare z ∧ 0 ≤ z)",
     True, "intro z; exact Or.inr irrational_sqrt_intCast_iff"),
)
ANCHORS = {"irrational-right", "image-wrong-connective"}


def setup_mathlib(root):
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    if head != MATHLIB_REVISION:
        raise RuntimeError(f"Expected Mathlib at {MATHLIB_REVISION}, got {head}")
    path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=root, text=True).strip()
    os.environ["LEAN_PATH"] = os.pathsep.join(filter(None, (path, os.environ.get("LEAN_PATH"))))


def check_case(directory, case, positive, script, timeout):
    lines = [*(f"import {module}" for module in case["imports"]), "set_option autoImplicit false"]
    statement = case["statement"]
    target = statement if positive else f"¬ ({statement})"
    lines.append(f"example : {target} := by")
    lines.extend(f"  {line}" for line in script.splitlines())
    file = directory / "Oracle.lean"
    file.write_text("\n".join(lines) + "\n", encoding="utf-8")
    code, output, _ = run_lean(file, timeout)
    if code != 0:
        raise RuntimeError(f"Mathlib oracle did not check (status {code}): {output}")


def main():
    former = [name for name in PORTFOLIO if name not in LOOKUP_SOLVERS]
    disjunction_portfolio = [*former, "disjunction-direct", "disjunction-library"]
    general = [*former, "disjunction-library"]
    portfolios = {
        "former": former,
        "current": general,
        "early-isolated": [*former[:2], "disjunction-library", *former[2:]],
        "lookup-only": ["disjunction-library"],
        "direct-only": ["disjunction-direct"],
        "direct-first": disjunction_portfolio,
        "gated-direct-first": disjunction_portfolio,
        "production": PORTFOLIO,
        "production-kernel": [*former, "decide-kernel", "library-direct", "disjunction-library"],
        "production-premises": [*former, "library-direct", "library-premises", "disjunction-library"],
        "production-ranked-premises": [*former, "library-direct", "library-premises", "disjunction-library"],
        "premises-only": ["library-premises"],
        "ranked-premises-only": ["library-premises"],
        "ranked-order-only": ["library-premises"],
        "production-ranked-order": [*former, "library-direct", "library-premises", "disjunction-library"],
        "grind-only": ["grind"],
        "gated-general": general,
        "set-refute": ["set-counterexample", *disjunction_portfolio],
        "set-refute-swap": ["set-counterexample-swap", *disjunction_portfolio],
        "set-refute-three": ["set-counterexample-three", *disjunction_portfolio],
        "set-refute-direct": ["set-counterexample-direct", *disjunction_portfolio],
        "gated-set-refute": disjunction_portfolio,
    }
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib_root", type=Path)
    parser.add_argument("--timeout", type=float, default=30)
    parser.add_argument("--case", choices=[case[0] for case in (*CASES, *HOLDOUT)], action="append")
    parser.add_argument("--mode", choices=portfolios, action="append")
    parser.add_argument("--holdout", action="store_true", help="run new cases and two prior controls")
    parser.add_argument("--repeat", type=int, default=1, help="repetitions per case and mode")
    parser.add_argument("--measure-rss", action="store_true", help="measure search worker peak RSS with GNU Time")
    parser.add_argument("--full-cli", action="store_true",
                        help="run preparation, both polarities, and conditional recovery")
    args = parser.parse_args()
    if "gated-set-refute" in (args.mode or ()) and not args.full_cli:
        parser.error("gated-set-refute requires --full-cli")
    if args.repeat < 1:
        parser.error("--repeat must be positive")
    modes = args.mode or ["former", "current", "early-isolated", "lookup-only", "direct-only"]
    cases = CASES
    if args.holdout:
        cases = (*HOLDOUT, *(case for case in CASES if case[0] in ANCHORS))
    elif args.case:
        cases = (*CASES, *HOLDOUT)
    setup_mathlib(args.mathlib_root.resolve())
    with tempfile.TemporaryDirectory(prefix="atp-mathlib-disjunctions-") as temp:
        directory = Path(temp)
        for case_index, (label, statement, valid, script) in enumerate(cases):
            if args.case and label not in args.case:
                continue
            family = label.split("-", 1)[0]
            module = MODULES[family]
            imports = [module] if module else []
            case = {"statement": statement, "imports": [*PROOF_IMPORTS, *imports]}
            check_case(directory, case, valid, script, args.timeout)
            for repeat, offset in product(range(args.repeat), range(len(modes))):
                mode = modes[(offset + (case_index + repeat if args.repeat > 1 else 0)) % len(modes)]
                solvers = portfolios[mode]
                uses_set_refuter = mode.startswith("set-refute")
                work = directory / label / mode / str(repeat + 1)
                work.mkdir(parents=True)
                config = SimpleNamespace(
                    solver=solvers, timeout=args.timeout, heartbeats=200_000,
                    max_nat=32 if args.full_cli else 0, imports=imports,
                    output_dir=work / "proofs", lean_source=False,
                    gate_lookup=mode.startswith(("production", "gated-")) or uses_set_refuter,
                    set_refutation=mode == "gated-set-refute",
                )
                rss = work / "rss.txt"
                command = ["/usr/bin/time", "-a", "-o", str(rss), "-f", "rss_kib %M", *LEAN]
                tactic_overrides = {"decide-kernel": "change atp_target\ndecide +kernel"}
                if mode in {"production-ranked-premises", "ranked-premises-only"}:
                    tactic_overrides["library-premises"] = "atp_library_premises_ranked"
                if mode in {"production-ranked-order", "ranked-order-only"}:
                    tactic_overrides["library-premises"] = "atp_library_premises_ranked_order"
                with (
                    patch("atp.LEAN", command if args.measure_rss else LEAN),
                    patch.dict(TACTICS, tactic_overrides),
                ):
                    if args.full_cli:
                        started = time.perf_counter()
                        result, exit_code = run(statement, config)
                        result.update(total_seconds=time.perf_counter() - started, exit_code=exit_code)
                    else:
                        search_case = case
                        if uses_set_refuter:
                            search_case = {**case, "imports": [*case["imports"], "Helianthus.Search.SetCounterexample"]}
                        result = search(search_case, config, work)
                if args.measure_rss:
                    samples = [int(line.split()[1]) for line in rss.read_text().splitlines()
                               if line.startswith("rss_kib ")] if rss.exists() else []
                    result["peak_search_worker_rss_kib"] = max(samples, default=None)
                    result["measured_lean_workers"] = len(samples)
                sides = (result.get("statement_search", result), result.get("negation_search", {}))
                for side in sides:
                    for proof in (side, side.get("conditional", {})):
                        for key in ("certificate", "replay_file", "replay_command"):
                            proof.pop(key, None)
                print(json.dumps({"case": label, "true": valid, "mode": mode, "repeat": repeat + 1, **result}),
                      flush=True)


if __name__ == "__main__":
    main()
