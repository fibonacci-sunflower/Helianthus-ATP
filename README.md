# Helianthus

Helianthus studies deterministic, resource-efficient proof search that produces Lean-checkable proofs. [AGENTS.md](AGENTS.md) describes the research objectives and phases.

## Research highlights

- **Reusing imported theorems and solving their premises.** A bounded direct scan and a goal-shape check settled eight of nine cases in the Mathlib integration holdout, compared with six for general lookup. An opt-in worker also proved two symbolic irrationality goals that the default portfolio and kernel computation left open. In a later experiment, converting strict local inequalities to weak ones let the worker verify two real-power identities that the default portfolio left open. [Local order experiment](research/LOG.md#phase-4--weaken-local-strict-inequalities-during-premise-solving) · [Mathlib integration experiment](research/LOG.md#integration-decision--separate-the-lookup-gate-from-the-direct-scan) · [Symbolic premise experiment](research/LOG.md#phase-4--compare-library-bridges-with-kernel-computation-on-symbolic-goals) · [Soundness and bounded coverage](research/LOG.md#phase-5--one-step-library-premise-search)
- **Automatic invariants for mutual recursion.** The periodic prover infers companion invariants from a small sample, then proves them by induction for every input. It proved 12 of 13 public Nat targets, compared with 10 for a simultaneous-induction baseline given human-written invariants. On the two parity goals it used about 3% of the baseline's tactic heartbeats and under 1% of its certificate bytes. This shows how inferring the right invariant can both automate the proof and make it cheaper to verify. [Periodic invariant experiment](research/LOG.md#follow-up--periodic-companion-invariants)
- **Less search work and smaller certificates.** Reusing the previous state during sampling cut total tactic heartbeats by 30.9% across nine periodic proofs. In a separate experiment, binding the state list once cut certificate bytes by 67.4% across eight periodic proofs. Both changes preserved coverage in their respective comparisons. This gives two independent ways to reduce the cost of the prover and its output. [Forward sampling](research/LOG.md#follow-up--forward-sampling-of-mutual-recursion) · [Certificate sharing](research/LOG.md#follow-up--a-single-binding-for-the-packed-state-list)
- **Proofs for live lagged and nonlinear recursion.** Two-row induction handles updates that read both the current and older state. A shared transition proof cut certificate bytes by 58.8% across two lagged proofs and brought two period-eight targets within the original search budget. The prover can track a common modulus when the guard and target need different residues. Tracking modulo six let it prove a modulo-three identity for a recurrence that branches on parity. [Lagged transition experiment](research/LOG.md#follow-up--a-shared-proof-for-lagged-residue-transitions) · [Nonlinear remainder experiment](research/LOG.md#follow-up--project-products-of-recursive-values) · [Common modulus experiment](research/LOG.md#follow-up--track-the-least-common-multiple-of-guard-moduli)
- **Demand-driven Horn search.** On a branching implication problem, the solver activated four rules where full saturation activated 69. It agreed with an independent fixed-point oracle on 128 generated finite Horn programs. This is a separate proof-search direction that can avoid spending work on irrelevant branches. [Horn experiment](research/LOG.md#interleaving-goal-expansion-and-horn-propagation)
- **Query-directed proofs for finite-map updates.** Splitting on whether an update key equals the query verified two symbolic write-chain identities that Grind and contextual rewriting left open under the benchmark budgets. This isolates the aliases that affect a particular lookup. Grouping adjacent tests with the same result then cut certificate sizes by 47–52% on two mixed insert-and-erase chains, and propagating the individual key inequalities from a grouped miss recovered two shadowing proofs that grouping alone missed. [Finite-map discovery](research/LOG.md#phase-3--query-directed-lookup-after-finite-map-updates) · [Grouping experiment](research/LOG.md#phase-4--group-finite-map-updates-that-return-the-same-value) · [Lookup semantics and bounded coverage](research/LOG.md#phase-5--grouped-finite-map-lookup-and-miss-propagation)
- **Premise selection for finite-set inclusions.** Backward search proved two Coq-derived append inclusions using about 22–23% of Grind's tactic heartbeats. Lean proves completeness for the extracted append graph and pinpoints the work in the part reached by the search. In a matched control, connecting irrelevant inclusions to the target raised premise visits from two to 15. [Transfer experiment](research/LOG.md#phase-4--validate-finite-set-selection-with-connected-premises) · [Closure and cost theory](research/LOG.md#phase-5--finite-set-closure-and-search-cost)
- **Explicit witnesses for integer divisibility.** Synthesizing polynomial quotients produced certificates 71–85% smaller than direct Grind on four sourced validation adaptations. Checking the witness equation accounted for 91–96% of the quotient tactic's work. Lean now checks a reference certificate that proves divisibility from exact coefficient division and formalizes where divisibility at every integer input goes beyond that test. [Transfer experiment](research/LOG.md#phase-4--validate-integer-divisibility-witness-synthesis) · [Quotient theory](research/LOG.md#phase-5--integer-polynomial-quotient-theory)
- **Small countermodels for algebraic identities.** Assigning operation cells on demand found a checked three-element countermodel in 75 visits on a fresh control. Full-table search hit the shared 4,096-visit cap. For identities over one unconstrained binary operation, Lean proves that filling unused cells preserves the refutation and that exhaustive search finds a countermodel whenever one exists at the chosen carrier size. On a published Sheffer law, the demand-driven table yielded a 10 MB certificate and the full-table result yielded a 43 MB certificate, so the choice of table can substantially affect verification cost. [Transfer and certificate costs](research/LOG.md#phase-4--validate-algebraic-countermodels-and-measure-certificate-cost) · [Lean analysis](research/LOG.md#phase-5--soundness-and-completeness-of-algebraic-countermodels)
- **Checked graph paths and non-reachability.** The graph tactic produces a path or a separating set and checks it against the original directed edges. On a constructed graph with two disconnected 128-cycles, packing the separating set into a bit mask reduced the kernel declaration check from about 2 seconds to 66 milliseconds. This makes non-reachability certificates cheaper to verify when the reachable component is large and has dense vertex labels. [Barrier certificate experiment](research/LOG.md#phase-4--pack-graph-barriers-into-bit-masks)
- **Lean-checked guarantees for proof search.** The theory identifies when a tracked modulus preserves guard remainders, when a return to the initial state certifies a period, and when finite Horn search is complete. For equational search, it proves sufficient conditions for the accumulator, array-prefix, and optional-index invariants. It also shows why a finite set of ground probes can miss a false universal equality. [Periodicity and Horn analysis](research/LOG.md#phase-5--theoretical-analysis) · [Equational analysis](research/LOG.md#phase-5--equational-invariants-and-bounded-refutation)
- **Shorter certificates for list and tree equations.** Adding a bounded conversion check where two rewrite paths meet raised coverage from seven to eight of nine validation goals and produced smaller certificates on all four fresh tree-map and take/drop goals. Lean simplification also proved eight goals and used less tactic work on the fresh split. [Equational search experiment](research/LOG.md#phase-4-follow-up--bounded-definitional-equality-for-rewrite-meetings)
- **Automatic accumulator invariants for induction.** The prover inferred the stronger induction hypotheses needed to verify the original TIP tree-flattening and reversal statements and a separate left-fold concatenation theorem. The approach also proved Nat list sum, list product, and factorial equivalences that fixed induction left open. On weighted tree folds, trying simplification before FIFO preserved coverage and used 70% fewer tactic heartbeats across three proofs. [List experiment](research/LOG.md#phase-4-follow-up--infer-an-append-invariant-before-induction) · [Nat experiment](research/LOG.md#phase-4-follow-up--infer-invariants-for-nat-accumulators) · [Tree experiment](research/LOG.md#phase-4-follow-up--try-simplification-before-fifo-on-accumulator-branches)
- **Inferred invariants for array-backed loops.** The prover used the array's list view to verify a guarded loop. It also verified a prefix routine derived from Lean's standard library and a polymorphic copy loop by inferring how the original input decomposes into the buffered prefix and remaining suffix. Fixed induction and the earlier accumulator solver left all three equations open. Tracking that relation lets induction handle loops that return the original input. [Array prefix experiment](research/LOG.md#phase-4-follow-up--infer-relational-array-prefix-invariants)
- **Automatic proofs for optional indices.** The prover verified an OCaml-derived first-match index and two fresh searches by inferring a shift of the index inside `Option`. Composing the shifts cut tactic heartbeats by about 20–25% across the three proofs compared with splitting on whether the recursive search found a match. This extends the accumulator approach to loops that can return no result. [Optional index experiment](research/LOG.md#phase-4-follow-up--infer-offsets-through-optional-results)
- **Early rejection of invalid accumulator invariants.** Checking concrete inputs cut tactic work by 76–79% on two false controls and skipped induction on invalid strengthenings of two true goals. The prover still verified both original goals. Inspecting helper equations exposed deeper counterexamples. Reusing a checked Nat counterexample across orientations cut tactic work by another 71% on a guarded list fold. [Screening experiment](research/LOG.md#phase-4-follow-up--screen-inferred-invariants-with-concrete-counterexamples) · [Helper experiment](research/LOG.md#phase-4-follow-up--screen-guarded-accumulators-using-helper-equations) · [Commutativity experiment](research/LOG.md#phase-4-follow-up--transport-nat-counterexamples-by-commutativity)
- **Verified refutations of recursive programs.** Rechecking screened inputs against original equations refuted eight of nine false folds, compared with three for shallow sampling. On a suite drawn from external programs, forwarding search refuted two of four false equations. A bounded probe of compound inputs recovered the two missed witnesses and preserved the early shallow costs. [Refutation experiment](research/LOG.md#phase-4-follow-up--recheck-screened-counterexamples-against-the-original-statement) · [External validation](research/LOG.md#phase-4-follow-up--validate-refutation-search-on-external-recursive-programs) · [Depth-two experiment](research/LOG.md#phase-4-follow-up--probe-depth-two-constructor-inputs)

Transfer depends on the problem and its representation. On ten Nat targets drawn from four published families, the shared solver first proved four and annotated Lean induction with explicit residue cases proved nine. The shared solver used about 5% of the annotated baseline's tactic work and 1% of its certificate bytes on the four common successes. Support for two initial values and modular addition raised automatic coverage to six, including parity for the original unbounded Fibonacci recurrence. On 13 independently authored List properties from miniCodeProps, the automatic induction prototype proved one and annotated Lean functional induction proved eight different properties. [External Nat comparison](research/LOG.md#follow-up--external-nat-recurrence-transfer) · [Additive remainder proofs](research/LOG.md#follow-up--periodic-proofs-of-remainders-of-recursive-functions) · [External List comparison](research/LOG.md#follow-up--external-induction-transfer-on-minicodeprops)

## Setup on Linux

Install Git, Python 3.10 or newer, GNU Time, and [Elan](https://github.com/leanprover/elan#installation). From the repository root:

```sh
lake build
mkdir -p results
python3 benchmarks/run.py > results/smoke.jsonl
```

Elan reads `lean-toolchain`. Lake reads the checked-in dependency manifest. The smoke run uses a single process at a time and compares Aesop, Omega, and Grind. A failed tactic is recorded as an individual outcome, so inspect the JSON Lines output for each case's status.

If you already have the pinned Lean release extracted to `.local/lean`, you can use it directly by running `export PATH="$PWD/.local/lean/bin:$PATH"` from the repository root.

## Try proof search on your own statement

After `lake build`, run `python3 atp.py` with `--statement` followed by a Lean term of type `Prop`. Use `--statement-file` to read the term from a file. Put any custom definitions in a Lean module, build it with `lake build My.Module`, and pass `--import My.Module`. Reference names as Lean sees them from that import, including namespace qualifiers. You can also import a named proposition defined with `def` or `abbrev`. Use local Lean code and imports you trust.

The CLI searches the statement and its negation separately in a fixed order. The default portfolio includes the project's periodic table and demand-driven Horn tactics, plus Lean tactics for simpler goals. Pass `--solver` to select a specific tactic, or repeat it to set your own order. On negated universal claims, the tool also tries concrete Nat and Bool inputs and asks Lean to prove the resulting contradiction. That Nat and Bool search is bounded by `--max-nat` (32 by default) and at most 256 instantiations. Each Lean process uses its own `--timeout` (90 seconds by default), including the time to load its imports. Each search also has a `--heartbeats` budget. If statement preparation times out on a cold start or large import, increase `--timeout`.

After ordinary tactics, the default portfolio tries direct lookup of imported theorems. It can close a standalone goal, combine proofs of both conjuncts, introduce binders and implications, try either disjunct, and work on both directions of an equivalence. The conjunction recovery pass can also keep a solved conjunct and return a verified condition for the rest. Pass `--solver library-direct` to select the direct lookup explicitly. It can instantiate theorem arguments and universe levels when their application closes the goal. To search Mathlib, make the module available to the pinned Lean environment and pass it with `--import`. [Mathlib setup](benchmarks/README.md#imported-theorem-lookup-on-mathlib-disjunctions)

For disjunctions the portfolio can fall back to Lean's general library search. The explicit `disjunction-direct` and `disjunction-library` solvers are scoped to disjunctions. The default shape gate skips those workers on confirmed non-disjunctions. Use `--no-gate-lookup` to disable that gate. Lookup workers run in separate Lean processes with at most 50,000 heartbeats and at most half the remaining search budget, rounded up to one heartbeat when needed. The report identifies lookup memory limits and timeouts.

Use `--no-library-lookup` to disable explicit library lookup and library-assisted conjunction recovery. Ordinary tactics stay available and may use imported lemmas or rules. This option can leave goals open that direct reuse would close.

Use `--solver library-premises` to try the experimental one-step library search. It can apply an imported theorem or one direction of an equivalence, then try to close up to two premises using local hypotheses, reflexivity, computation, or Omega. The solver runs in a resource-bounded lookup worker.

For a closed accumulator equality quantified over one input, `--solver accumulator-counterexample` can also find constructor witnesses such as lists and trees. It checks a screened input against the equality as written, including its original seed, before reporting a refutation. The experimental `--solver accumulator-counterexample-staged` tries up to two shallow inputs first, then uses invariant-guided search. Choose `--solver accumulator-counterexample-resumed` to also check the remaining shallow inputs under a separate cap if guided search leaves the goal open. The report identifies the route that found the witness.

`--solver accumulator-counterexample-forwarding` uses the resumed schedule and can also follow one guard helper that forwards its arguments in order.

`--solver accumulator-counterexample-depth-two` adds a bounded probe of compound constructor inputs if that schedule leaves the goal open.

With Mathlib available, use `--import Mathlib.Data.Set.Image --solver set-counterexample` to try refuting universal equalities and inclusions involving unions, intersections, and images of sets of natural numbers. The solver proposes small sets and functions, then checks the differing membership in Lean. A successful run reports the witness and the verified refutation.

Use `--solver set-counterexample-swap` to also try the map that swaps 0 and 1. This can expose failures involving repeated images that the identity and constant maps leave open.

Use `--solver set-counterexample-three` to spend any remaining set-model budget on three points after the swap search. It tries a fixed palette that includes three-cycles and maps that merge distinct inputs. The report identifies the model size used by a verified refutation.

Use `--solver set-counterexample-direct` to try the same staged search with direct construction of membership proofs from finite supports. In a five-case comparison, it verified the same counterexamples with certificates 36–56% smaller. [Set counterexample experiment](research/LOG.md#integration-experiment--build-set-membership-proofs-from-finite-supports)

Use `--set-refutation` to try direct counterexamples alongside the usual portfolio. With extra imports, the negation worker checks for a quantified `Set Nat` equality or inclusion and tries the refuter on supported expressions.

The report shows each side's result and wall time, with tactic time, heartbeats, the winning solver, and witness arguments when available. A found proof is replayed in a fresh Lean process at trust level zero and audited for axiom dependencies. Accepted proofs are saved under `results/proofs/` by default. Each run that finds a proof creates a unique subdirectory containing the data-only `certificate.json` and its `Verify.lean` replay file. The report prints the exact command to recheck it. Use `--output-dir` to change the destination and `--json` for machine-readable output.

Add `--lean-source` to also save `Proof.lean`. It contains the exact proposition and a Lean theorem with the rendered proof term. The CLI rechecks the source and audits its axioms before saving it. The source can then be checked with its Lean imports alone. The report prints the source path and check command, which are also available under `proof_source` in JSON output. This works for proofs, refutations, and conditional results. Generated terms can be long, and Lean may need explicit arguments to recheck them. If rendering fails, the report explains the failure and the verified certificate remains available.

If neither side closes, a bounded second pass tries simplification, logical splitting, ranked induction, and nonterminal Aesop. It can also reduce a refutation to finding a counterexample or refuting one conjunct. The CLI closes the remaining subgoals over their local arguments and assumptions, then combines them into a sufficient condition. From the replayable candidates it prefers fewer remaining obligations, then smaller expressions, with a fixed order for ties. Conditions that repeat the original goal or are immediately refutable are skipped.

A conditional certificate proves `X → G` for the statement or `X → ¬G` for the negation. The report shows `X` and saves the verified implication with its replay file. The condition itself remains open. Some inputs have no useful verified condition. If the second pass closes either goal outright, the CLI reports a complete proof or disproof.

Use `--discharge-residues` to try closing verified conditional obligations about one natural-number variable modulo a literal from 1 to 16. It handles universal and existential polynomial equalities and disequalities, including conjunctions. For universal claims Lean checks every residue class. For existential claims it checks a concrete witness. The CLI independently replays a completed proof or refutation and returns the original verified condition when discharge leaves an obligation open.

Use `--residue-alternative` to allow one more attempt per polarity. After the first attempt fails, the CLI can verify a distinct lower-ranked condition and try discharging it. If neither attempt yields a complete proof, the original verified condition is still available.

Use `--residue-feasibility` to screen those attempts in the existing partial-search worker. The CLI skips discharge for conditions ruled out by the residue table. Unknown conditions remain eligible, and the verified fallback is still available.

Lean proves that the finite residue table decides universal and existential tests on the remainder of a supported polynomial. The search can still stop at its candidate or tactic limits. [Residue coverage analysis](research/LOG.md#phase-5--coverage-and-feasibility-of-conditional-residue-discharge)

Exit code 0 means the statement or its negation was verified. Exit code 1 means the search was inconclusive within its bounds, including runs that return conditional proofs. Exit code 2 signals an input, toolchain, or verification error when neither side was verified.

### Prove a periodic identity

This goal uses the period-three clock. The periodic table solver infers the companion invariants and proves the identity.

```sh
python3 atp.py --lean-source --import Helianthus.Benchmark.MutualNatPeriodicCases \
  --solver induct-auto-periodic-table \
  --statement '∀ n : Nat, Helianthus.MutualNatPeriodicCases.nextPhase n = (n % 3 + 1) % 3'
```

### Refute a false periodic identity

The recurrence initially follows the proposed pattern. The witness search finds `n = 9`, where `drift 9 = 1` and `9 % 3 = 0`. Lean verifies a proof of the negation and the CLI saves that certificate.

```sh
python3 atp.py --import Helianthus.Benchmark.MutualNatPeriodicCases \
  --solver induct-auto-periodic-table \
  --statement '∀ n : Nat, Helianthus.MutualNatPeriodicCases.drift n = n % 3'
```

### Refute a guarded list fold

The header guard resets the accumulator on `[0, 7]`. The solver rechecks that input against the original sum equation and saves a verified refutation.

```sh
python3 atp.py --lean-source --import Helianthus.Benchmark.EquationalHelperScreenCases \
  --solver accumulator-counterexample \
  --statement '∀ xs : List Nat, Helianthus.EquationalHelperScreenCases.headerAcc xs 0 = xs.sum'
```

### Get conditional proofs when search is inconclusive

With the primary search limited to reflexivity, this example leaves two modular-arithmetic claims open. The second pass proves the `0 + n = n` conjunct and verifies that the two square-remainder claims together suffice for the statement. It also verifies that a square congruent to 2 modulo 3 would refute the statement. The CLI reports both conditions and their certificate paths, then exits with code 1.

```sh
python3 atp.py --solver rfl \
  --statement '(∀ n : Nat, (n * n) % 3 ≠ 2) ∧ (∀ n : Nat, (n * n) % 4 ≠ 3) ∧ (∀ n : Nat, 0 + n = n)'
```

## Repository layout

| Path | Purpose |
| --- | --- |
| `atp.py` | Command-line proof and refutation search |
| `Helianthus/` | Lean baseline checks and proof-search implementations |
| `benchmarks/` | Benchmark runner, input datasets, and evaluation protocol |
| `research/` | Research log and future literature and experiment notes |
| `results/` | Ignored local run outputs |

See the [benchmark protocol](benchmarks/README.md) for the current scope and the requirements for protected evaluation.
