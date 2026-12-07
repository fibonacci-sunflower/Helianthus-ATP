# Research log

## Repository setup

- Lean 4, Aesop, and Omega provide a common starting environment for deterministic, kernel-checked proof search.
- Two synthetic development cases exercise the benchmark workflow across propositional logic and natural-number arithmetic. They serve as infrastructure smoke checks.
- The initial Linux build succeeded. Aesop solved both smoke cases, and Omega solved the arithmetic case. The runner also rejected a proof containing `sorry` and reported a forced timeout.
- The literature review, algorithm experiments, and protected benchmark evaluation are pending.

## Phase 1 · Literature review · 2026-12-01

This first pass surveys the areas in AGENTS.md and identifies experiments that could distinguish a search improvement from faster implementation or benchmark tuning. The research questions below are hypotheses. Published success rates use different environments and budgets, so they provide context for experiment design.

### Calculi, decision procedures, and proof complexity

- **First-order resolution.** Robinson's unification-based resolution calculus derives contradictions from clauses. Refutational completeness concerns the calculus under appropriate inference and search conditions. A finite run can exhaust its budget without deciding a problem. Given-clause implementations make clause selection a central performance decision. Candidate measures include selected clauses, generated clauses, and subsumption cost, alongside end-to-end runtime. [Robinson, 1965](https://web.stanford.edu/class/linguist289/robinson65.pdf) · [E system description](https://tptp.org/CASC/JC/SystemDescriptions.html)
- **Superposition and equational reasoning.** Bachmair and Ganzinger combine ordered equational inference, literal selection, and simplification. Their redundancy framework shows how a calculus can justify discarding some inferences and retaining refutational completeness under its hypotheses. Lean tactic pruning needs its own justification, especially when tactic applicability depends on metavariable assignments. [Bachmair and Ganzinger, 1994](https://doi.org/10.1093/logcom/4.3.217)
- **SAT and SMT.** Chaff shows the impact of efficient propagation and branching heuristics. Abstract DPLL and DPLL(T) separate Boolean search from theory reasoning and give a model for sound conflict learning. AVATAR applies SAT-based control to splitting in first-order theorem proving. Lean's `grind` already combines congruence closure, E-matching, and domain solvers, making it an important baseline for any proposed hybrid. A branch cache for Lean would need to track the hypotheses and metavariable assignments that justify reusing a result. [Chaff](https://ieee-ceda.org/media/chaff-engineering-efficient-sat-solver) · [Nieuwenhuis, Oliveras, and Tinelli, 2006](https://homepage.divms.uiowa.edu/~tinelli/papers/NieOT-JACM-06.pdf) · [Voronkov, AVATAR](https://w2.cs.uni-saarland.de/op/f/conferences/VSL2014/VSL2014-pages/proceedings_paper_1048.pdf) · [Lean grind documentation](https://lean-lang.org/doc/reference/latest/The--grind--tactic)
- **Proof complexity.** Cook and Reckhow formalize the comparison of proof systems via proof length and simulation. Atserias and Müller show that automatizing propositional resolution in polynomial time in the size of the shortest refutation would imply P = NP. This motivates fragment-specific claims and separate measurement of search work, final proof size, and checking time. [Cook and Reckhow, 1979](https://www.cs.utoronto.ca/~sacook/homepage/cook_reckhow.pdf) · [Atserias and Müller, 2019](https://arxiv.org/abs/1904.02991)

### Guidance, retrieval, and redundant search

- **Guided proof-tree search.** Aesop already offers configurable best-first search, safe and unsafe rules, and normalization. It explicitly handles metavariables shared across subgoals. HyperTree Proof Search represents a tactic's subgoals jointly and combines search with learned guidance. Lean's tabled typeclass resolution supplies a concrete precedent for sharing work across diamonds and cycles. The remaining project question is whether comparable sharing pays for itself over a broader tactic fragment, given key construction and proof reconstruction costs. [Limperg and From, Aesop](https://people.compute.dtu.dk/ahfrom/aesop-camera-ready.pdf) · [Lample et al., HTPS](https://arxiv.org/abs/2205.11491) · [Selsam, Ullrich, and de Moura, Tabled Typeclass Resolution](https://arxiv.org/abs/2001.04301)
- **Premise selection.** SInE uses symbol-driven relevance in large theories. Lean's MePo is a readily available symbolic comparator. MaSh learns Isabelle fact selection from earlier proofs, while LeanPremise trains retrieval for downstream use by LeanHammer. LeanDojo explicitly studies previously unused premises. Retrieval depends on which declarations are actually accessible, and end-to-end proof success can diverge from premise recall against a single reference proof. [Hoder and Voronkov, SInE](https://www.cs.man.ac.uk/~hoderk/sine/) · [Lean 4.36 MePo source](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/LibrarySuggestions/MePo.lean) · [MaSh](https://www21.in.tum.de/~blanchet/mash2.pdf) · [LeanPremise](https://proceedings.iclr.cc/paper_files/paper/2026/hash/cf6501108fced72ee5c47e2151c4e153-Abstract-Conference.html) · [Yang et al., LeanDojo](https://arxiv.org/abs/2306.15626)
- **Neural proving and learned heuristics.** ENIGMA uses learned given-clause priorities, showing that learned guidance can live inside a conventional prover. ReProver uses retrieval to condition tactic generation. DeepSeek-Prover-V2 uses recursive subgoal decomposition in its training pipeline, while HTPS reports ablations separating aspects of training and search. The project can test retrieval, decomposition, and ranking as separate components so an improvement can be attributed to the change that caused it. [ENIGMA](https://arxiv.org/abs/1701.06532) · [ReProver](https://arxiv.org/abs/2306.15626) · [DeepSeek-Prover-V2](https://arxiv.org/abs/2504.21801) · [HTPS](https://arxiv.org/abs/2205.11491)

### Rewriting, lemma discovery, and induction

- **Rewriting and equality saturation.** Directed normalization can be cheap when a useful orientation exists. Equality saturation retains multiple equivalent forms in e-classes, with rebuilding and analyses in egg. Lean egg already reconstructs equational proofs and considers conditional rewrites in Lean. A serious comparison must account for matching and e-graph growth, condition discharge, explanation extraction, and Lean checking. [Tate et al., Equality Saturation](https://www.cs.cornell.edu/~ross/publications/eqsat/) · [Willsey et al., egg](https://homes.cs.washington.edu/~cnandi/docs/popl21-cr.pdf) · [Rossel et al., Lean egg](https://steuwer.info/files/publications/2026/POPL-Lean-Egg.pdf)
- **Lemma discovery and induction.** HipSpec combines equational conjecture generation, finite counterexample testing, and inductive proof. It uses proved equations as supporting lemmas. Ruler explores rewrite-rule inference with equality saturation and provides a comparator for removing redundant equational candidates. A goal-directed Lean version could use failed induction steps to constrain the candidate grammar. The experiment must charge for every conjecture attempted, including its proof search. Finite tests can eliminate false candidates. Lean must check every retained lemma. [Claessen et al., HipSpec](https://smallbone.se/papers/hipspec-cade.pdf) · [Nandi et al., Ruler](https://homes.cs.washington.edu/~djg/papers/oopsla2021.pdf)

### Algorithm discovery and deterministic execution

- **Algorithm synthesis and evolutionary search.** BliStr automatically searches configurations of E. Syntax-guided synthesis gives a way to define a program grammar and correctness specification. FunSearch demonstrates offline evolutionary discovery of executable programs with an evaluator. For this project, a small grammar of ranking and scheduling policies would make search cost, runtime complexity, and ablations tractable. Comparing against tuned fixed schedules is essential because a good configuration alone says little about a new inference mechanism. [Urban, BliStr](https://arxiv.org/abs/1301.2683) · [Alur et al., SyGuS](https://www.cis.upenn.edu/~alur/SyGuS13.pdf) · [Romera-Paredes et al., FunSearch](https://www.nature.com/articles/s41586-023-06924-6)
- **Derandomization and distillation.** Hinton et al. use teacher predictions to train a smaller model. Analogously, teacher search traces might supervise an integer score or a bounded decision tree evaluated without neural inference. Here deterministic scheduling means stable ordering and reproducible work budgets. Complexity-theoretic derandomization asks whether a randomized algorithm admits an efficient deterministic simulation, a separate claim requiring formal assumptions and analysis. [Hinton, Vinyals, and Dean, 2015](https://arxiv.org/abs/1503.02531) · [Impagliazzo and Wigderson, 2001](https://www.sciencedirect.com/science/article/pii/S0022000001917805)

### Closest precedents for the first experiments

- **State reuse.** HTPS uses a proof hypergraph, and tabled typeclass resolution shares results for recurring subproblems. Recent Lean snapshotting also reuses elaborated states across branches. Snapshotting can reduce replay overhead even if the solver expands the same number of states. Hold the checkpoint mechanism fixed when testing whether tabling reduces expansions and improves end-to-end cost. [HTPS](https://arxiv.org/abs/2205.11491) · [Tabled Typeclass Resolution](https://arxiv.org/abs/2001.04301) · [Shen et al., Keep the Proof State Live](https://arxiv.org/abs/2605.25556)
- **Induction failure.** Ireland and Bundy's proof critics already use failed proof attempts to guide inductive proof. Lean's ACL2-inspired waterfall tactic searches induction schemes and uses simplification and `grind` on leaf goals. The proposed experiment should measure whether a residual-goal grammar yields an advantage over generic enumeration, and include waterfall as an induction-search comparator if a compatible build is available. [Ireland and Bundy, Using Failure to Guide Inductive Proof](https://www.research.ed.ac.uk/en/publications/using-failure-to-guide-inductive-proof/) · [Lean waterfall](https://samth.github.io/waterfall/)

### Competing experiments

| Research question | First controlled comparison | Result that would weaken the hypothesis |
| --- | --- | --- |
| Can proof-state tabling remove enough repeated work to pay for itself? | In a restricted implicational and Horn fragment, run the same rules and agenda with tabling disabled and enabled. Begin with states free of unresolved shared metavariables, preserve local context dependencies, and compare against Aesop. Measure expansions, key overhead, peak memory, and proof checking. | Substantial duplicate counts appear yet elapsed time or memory worsens without an offsetting gain in solved cases. |
| Can deterministic premise retrieval improve proof yield per unit work? | Compare MePo and a rarity-weighted structural index at the same premise counts and with the same downstream prover. Run a fixed list and a widening schedule with comparable total budgets. Evaluate on theorem families and modules outside development, using only accessible declarations. | Ranking gains disappear downstream or disappear on held-out families. |
| Can failed induction goals guide inexpensive lemma discovery? | On recursive Nat and List definitions, compare fixed induction plus simplification, bounded generic equation enumeration, and enumeration constrained by residual goals. Use the same lemma prover and include conjecture enumeration and verification in the budget. | The focused grammar suppresses useful lemmas, or lemma search costs exceed the work saved on the original proof. |

The first two experiments separate changes in search representation from changes in premise supply. The third explores automated abstraction and has a different failure mode. A separate fixed scheduling experiment can establish how much improvement comes from selecting among existing tactics before adding new inference machinery.

For tabling, a restricted calculus is needed to state when two tasks have the same available rules and when a stored proof can be transported. A key derived from pretty-printed goals would lose information about local declarations and shared constraints. Failed searches under a finite budget record only the tried work. A completeness argument would need to state the fragment, the inference rules, and the fairness conditions on search and table reuse.

Before these comparisons, Phase 2 needs operation counts, proof-term and checking metrics, and a way to control proof visibility. Use paired problems, specify deterministic tie-breaking, and record both end-to-end time and search-only work. Include wall-time repetitions for runtime variability and report cost separately from success. Group generated variants by family so closely related instances stay together when allocating splits. The existing two smoke cases verify plumbing and provide no evidence about the hypotheses. A more exhaustive search for equivalent tactics and lemma-generation rules remains necessary before any novelty assessment.

## Phase 2 · Initial public baselines · 2026-12-01

The public corpus now has four development and six validation theorems across propositional logic, arithmetic, equality, and recursive data. The [benchmark protocol](../benchmarks/README.md) records the reproduction commands, measurement definitions, and requirements for a protected evaluator. The runner rejects repeated case IDs and family overlap. It records case, dependency, and evaluator provenance plus checked proof-term size and Aesop search-tree statistics.

On Linux x86-64 (Intel Core i5-2400, Python 3.12.3, Lean 4.36.0), the build passed and the three fixed baselines ran sequentially three times per theorem. Outcomes, proof sizes, and available Aesop counters agreed across all repetitions.

| Baseline | Development solved | Validation solved | Median invocation time, dev / val |
| --- | ---: | ---: | ---: |
| Aesop | 4/4 | 4/6 | 0.751 / 0.764 s |
| Omega | 1/4 | 2/6 | 0.735 / 0.755 s |
| Grind | 4/4 | 5/6 | 0.727 / 0.767 s |

On validation, Aesop missed both arithmetic cases and solved both List cases. Grind solved both arithmetic cases and missed the List map case. Omega solved the two arithmetic cases. The 90 invocations include startup, imports, and instrumentation. These small public splits establish baseline behavior and exercise the metrics. They cannot support a ranking of the tactics or an estimate of generalization.

The runner rejected a proof containing `sorry`, reported a forced timeout, and recorded a proof size for a checked trivial theorem. Separate kernel-check timing, comparable search-work counts for Omega and Grind, a representative corpus, and independently controlled protected evaluation remain open.

## Phase 2 · Protected verification and search measurements · 2026-12-01

The [protected evaluation protocol](../benchmarks/README.md#protected-evaluation) now has a working certificate handoff. The evaluator prepares one proposition from its private corpus. A Lean proof is exported as expression data and checked in a fresh trusted Lean environment against the original proposition and axiom policy. This path accepts no candidate Lean source or compiled modules. It records proof size and the time spent in synchronous kernel declaration acceptance separately from total verification time.

The certificate regression accepted certificates produced by Aesop, Omega, and Grind. It rejected a proof of the wrong proposition, an unfinished proof, a candidate-local axiom, malformed data, and a symlink. It also reported an absent certificate. Network namespace creation is unavailable in this workspace. A protected run still requires a private corpus, an independently controlled evaluator, and a network-disabled worker with resource limits. The local certificate fixtures are public infrastructure checks.

The public baselines now report tactic-only timing and raw Lean heartbeats for all three tactics. Each of the 90 repeated runs reported both metrics. Solved-case counts, proof sizes, and available Aesop counters agreed with the initial run. Raw heartbeat counts differed across repetitions for 13 of 30 case and tactic pairs. The largest within-pair span was 0.175% of the largest count for that pair.

| Baseline | Median tactic time, dev / val | Median raw heartbeats, dev / val |
| --- | ---: | ---: |
| Aesop | 16.34 / 20.25 ms | 51,058.5 / 64,315.5 |
| Omega | 1.25 / 1.38 ms | 4,372 / 4,915 |
| Grind | 3.98 / 8.29 ms | 13,626 / 32,315 |

Medians pool successful and unsuccessful invocations. Aesop's native search instrumentation contributes to its tactic cost. Raw heartbeats measure work across tactics. Aesop's native counters measure its tree and rule attempts, which have no direct counterpart in the other two solvers. These public examples are suitable for infrastructure checks and early development. A representative held-out corpus is needed to support generalization claims.

## Phase 3 · Decision to proceed · 2026-12-01

We are starting algorithm discovery with the infrastructure already working. The initial plan called for a representative corpus and independently controlled protected testing before relying on benchmark comparisons. The public splits are small, no independently owned private corpus has been provisioned, and this workspace could not create a network namespace for an isolated worker. The user chose to proceed with development experiments under those limits. Results from these experiments can guide implementation and expose failure modes. Claims about generalization or improvements across domains still require appropriately held-out evaluation.

### First candidate · Goal-directed Horn saturation

**Hypothesis.** Searching only clauses that can contribute to the target will reduce proof-search work when the local context contains many irrelevant implications. A dense relevant dependency graph may favor full saturation because it avoids building the backward index.

[The Lean implementation](../Helianthus/Search/Horn.lean) reads local propositional facts and nondependent implication chains after introductions. It uses syntactically matching Lean propositions as atoms. `horn_tabled` follows rule premises backward from the target and keeps all producers of reachable atoms. Both it and the control `horn_saturate` then enqueue fact rules in local declaration order. When a rule produces a new atom, the algorithm stores its Lean proof and notifies every occurrence of that atom in a dependent rule. A rule enters the FIFO queue when its unmet-premise count reaches zero. The first witness for an atom is reused, so cycles without a seed reach a fixed point without generating any proofs. `horn_saturate` uses the same engine over all eligible rules. The comparison isolates backward relevance filtering while both variants share witnesses.

Premise counters and bottom-up propagation follow prior work on propositional Horn satisfiability. Backward restriction is related to goal-directed evaluation of logic programs. Lean's existing tabled typeclass resolution is a separate precedent for reuse across cycles and diamonds. This experiment establishes a specialized proof-producing control for later algorithm discovery. [Dowling and Gallier](https://doi.org/10.1016/0743-1066%2884%2990014-1) · [Bancilhon et al., Magic Sets](https://doi.org/10.1145/6012.15399) · [Selsam et al., Tabled Typeclass Resolution](https://arxiv.org/abs/2001.04301)

**Soundness and scope.** Each witness is either an existing local proof or a local implication applied to previously established witnesses. Lean checks the resulting theorem. Each fact is published at most once and each premise occurrence receives at most one notification, so the finite agenda terminates. Induction on the height of a finite Horn derivation shows that all its premises are eventually published and the producing rule becomes ready. The backward restriction preserves all rules in every such derivation rooted at the target. This gives completeness for the extracted finite syntactic Horn program, subject to execution budgets. It provides no completeness guarantee for arbitrary Lean goals. In particular, the solver does no simplification, equality propagation, case splitting, or library search.

The agenda uses expected linear hash-table work in the number of selected rules and premise occurrences, counting expression hash and comparison as single operations. The goal-directed variant also indexes the full rule set and walks the reachable occurrences before saturation. Expression processing, proof construction, and kernel checking contribute additional costs. A proof can share witnesses internally. Its size without sharing can still grow quickly when the same subproof is used by several branches.

**First experiment.** The [synthetic Horn suite](../benchmarks/README.md#phase-3-horn-development-suite) has seven derivable goals and one intentionally underivable cycle. Three sequential repetitions per solver and case produced 72 invocations. Aesop and both Horn tactics solved all seven derivable goals and left the cycle unsolved. The Horn tactics used no axioms on any successful goal. Their proof sizes and search counters were stable across repetitions.

| Development case | Agenda pops, full → goal-directed | Median tactic time, full → goal-directed |
| --- | ---: | ---: |
| 16 irrelevant branches | 21 → 4 | 1.905 → 1.781 ms |
| 64 irrelevant branches | 69 → 4 | 3.978 → 3.094 ms |
| 24-step chain | 25 → 25 | 1.990 → 2.317 ms |
| Six layers of diamonds | 19 → 19 | 1.718 → 2.179 ms |

The 64-branch case also fell from 16,936 to 13,124 raw heartbeats. The relevance pass increased tactic time in all six cases where it kept every rule. On the diamond case Aesop produced 14,615 proof nodes by Lean's size-without-sharing metric, compared with 629 for either Horn tactic. Aesop used its native statistics during the comparison and supports a wider set of inferences. The goal-directed tactic solved zero of four cases in the original public development suite, consistent with its narrow rule language. The public validation split was unused. These results support testing a cheaper way to choose or interleave the two scheduling strategies, while premise retrieval and induction-guided lemma discovery remain separate research directions.

The repository build and certificate regression passed. A certificate produced by `horn_tabled` also passed the separate Lean checker on a temporary smoke case whose evaluator imports omitted the solver module. That checked the handoff protocol using a public fixture.

### Interleaving goal expansion and Horn propagation

The first comparison paid to find the whole backward-reachable rule set before firing facts. The new `horn_demand` tactic makes expansion incremental. It begins with a request for the target and drains the FIFO of ready rules before expanding the next requested atom. Expanding an atom activates each producer in local declaration order and requests the producer's unmet premises. If a premise already has a witness when its rule is activated, it contributes neither a pending count nor a later notification. Repeated unmet premises each contribute a count. This lets an early witness finish the target while other requested atoms are still queued. The idea is related to demand-driven bottom-up logic evaluation. This is a comparison of concrete schedules and costs in Lean. [Tekle, Hristova, and Liu](https://www3.cs.stonybrook.edu/~liu/papers/RulePE-AMAST08.pdf)

Each atom is requested at most once and each producer is activated at most once. A published witness satisfies all registered occurrences exactly once. If the schedule exhausts both queues without a proof, every demanded atom has had its producers activated. For any demanded atom with a finite derivation, induction on derivation height then gives a witness. Premises already present at activation are counted as satisfied, and any later witnesses notify their dependents. This preserves completeness for the same extracted Horn fragment. There is still an upfront scan and head index over all eligible rules, so lazy activation reduces search setup only after this indexing cost.

**Controlled comparison.** The development suite now includes two versions of a cheap proof with a long, unseeded competing producer and a late-subscription regression. All schedules use the same parser, ready-rule engine, and proof construction. Three repetitions of 11 cases with Aesop and the three Horn schedules produced 132 invocations. Each solved all ten derivable cases and left the unseeded cycle unsolved. Proof sizes, solve statuses, and Horn counters agreed across repetitions. All successful Horn proofs had empty axiom dependencies.

| Case | Activated rules, full / filtered / demand | Median raw heartbeats, full / filtered / demand |
| --- | ---: | ---: |
| Short alternative first, depth 48 | 51 / 51 / 3 | 9,879 / 13,848 / 9,421 |
| Long alternative first, depth 48 | 51 / 51 / 4 | 9,879 / 13,848 / 9,491 |
| 64 irrelevant branches | 69 / 4 / 4 | 17,393 / 12,773 / 12,188 |
| 24-step chain | 25 / 25 / 25 | 7,342 / 9,350 / 8,777 |
| Six layers of diamonds | 19 / 19 / 19 | 6,555 / 8,161 / 7,660 |

On the alternative cases all three schedules popped only two ready rules. The algorithmic benefit came from avoiding work registering rules that would never fire. Demand activation was cheaper than the full backward filter by raw heartbeats on all eleven cases in this suite. Full saturation still had the lowest allocation counts on the chain and diamond cases. On the long-first alternative the demand schedule used fewer heartbeats than full saturation, but its median tactic time was 2.146 ms versus 2.076 ms for full saturation and 2.698 ms for the filter. The workload was designed to expose these tradeoffs. It does not estimate their frequency in library proofs.

`lake build` and the certificate regression passed. The three schedules also agreed with an independent fixed-point oracle on 128 deterministically generated finite Horn programs. The development commands and oracle invocation are recorded in the [benchmark protocol](../benchmarks/README.md#phase-3-horn-development-suite).

### Induction from residual argument changes

The second research direction tests how to strengthen induction hypotheses for recursive functions with changing accumulators. The [Lean prototype](../Helianthus/Search/Induction.lean) takes a named Nat or List induction variable and a branch cleanup tactic. All search variants use the same recursor and cleanup. A fixed control holds data parameters constant, and an eager control generalizes all eligible data parameters in the target.

The guided variant first runs induction with fixed parameters. For a residual branch goal, it pairs applications by constant head and arity. An argument position containing the original induction variable must line up with a constructor field from that branch. At other positions, a changed original parameter is proposed for generalization. The tactic restores the saved goal before retrying induction, so the failed derivation cannot contribute assumptions. If needed, it falls back to all eligible parameters. Parameters whose reversion would remove the chosen induction variable stay fixed.

A second variant also considers the first changed compound input, such as `acc + acc`. It asks Lean to abstract that expression from the goal and tries induction with the fresh parameter generalized. The checked proof of the strengthened statement is applied to the original expression. The solver chooses subsets in local declaration order and traverses expressions in a fixed order. It makes at most four attempts: fixed, selective, one abstraction, and eager fallback. It is a bounded heuristic for choosing an induction motive. It can miss useful subsets, other induction variables, or stronger statements requiring a different abstraction.

Failure-guided generalization has precedent in rippling proof critics. SeLFiE also uses changes in recursive arguments to guide generalization in Isabelle/HOL. The experiment here compares observation of residual Lean goals with simple fixed and eager controls. [Ireland and Bundy, Using Failure to Guide Inductive Proof](https://www.research.ed.ac.uk/en/publications/using-failure-to-guide-inductive-proof/) · [Nagashima, Definitional Quantifiers Realise Semantic Reasoning for Proof by Induction](https://arxiv.org/abs/2010.10296)

**Development results.** Nine Nat and List cases with custom recursive definitions were run three times per method, for 135 invocations. Solve outcomes, proof sizes, and induction counters agreed across repetitions.

| Method | Distinct cases proved |
| --- | ---: |
| Default Aesop | 0/9 |
| Fixed parameters | 1/9 |
| Generalize all eligible variables | 7/9 |
| Residual-guided variable generalization | 7/9 |
| Residual-guided generalization with compound abstraction | 9/9 |

On the tagged case with six eligible variables, guided induction generalized only the accumulator. The resulting proof shrank from 49,119 to 40,997 expression nodes without sharing. Including the failed probe, median tactic allocation rose from 2,172,944 to 2,749,526 raw heartbeats. On the two doubled-accumulator cases, abstraction produced checked proofs by strengthening the motive from inputs of the form `acc + acc` or `acc ++ acc` to arbitrary inputs. The existing-variable controls stalled in both cases. The recursive definitions, induction variable, and simplification rules were given to the induction tactics. The default Aesop result is contextual because it was not supplied those induction and cleanup choices.

The Lean build and the induction, Horn, and certificate regressions passed. A proof using compound abstraction also passed the separate certificate checker on a temporary public smoke case. Reproduce the development run using the [induction benchmark protocol](../benchmarks/README.md#phase-3-induction-development-suite).

The measured cost of the failed probe motivates predicting argument updates from recursion equations before attempting induction. That would test whether the observed coverage and proof-size benefits survive without paying for the initial failed branch. The current evidence is limited to hand-designed cases and two inductive types.

### Predicting induction motives from recursion equations

The next Phase 3 experiment tested whether inspecting recursion equations can avoid the failed induction probe. The [equation-guided tactic](../Helianthus/Search/Induction.lean) inspects Lean's equation theorems for registered recursive definitions applied to the chosen induction variable. For direct self-calls, it looks for a recursive argument that appears as a field in the original equation pattern and records other variable arguments that change in that call. It caches this analysis by function name during the tactic call. The recorded positions identify data variables to generalize and, when applicable, one compound expression to abstract from the goal.

The tactic tries the predicted motive once. A missing prediction goes straight to the existing residual-guided search. A failed prediction restores the saved goal and then uses that same search. The case `capWalk n (a - a) = 0` exercises the rollback. Proving the statement for an arbitrary accumulator would make the base case false, whereas fixed induction succeeds after simplification. The prediction uses syntactic changes and can miss recursion behind a wrapper, mutual recursion, or a more complicated decrease. Lean checks the proof with the original proposition, and the fallback bounds the heuristic to one extra speculative attempt.

Predicting argument generalizations by examining recursive equations has precedent in SeLFiE. The implementation here tests that approach against residual-based generalization in Lean and includes abstraction of compound inputs. [Nagashima, Semantics-Aware Generalization Heuristic](https://arxiv.org/html/2010.10296#S5.SS2)

**Results.** Three repetitions of ten development cases with three induction strategies yielded 90 invocations. Equation prediction and residual-guided abstraction each proved 10/10. Eager generalization of existing variables proved 8/10. Seven of the equation predictions succeeded on the first attempt. The fixed-point case rejected the stronger motive and succeeded on the retry, while the nonrecursive wrapper case needed residual guidance. Proof outcomes, proof sizes, and induction counters were stable across repetitions.

| Development case | Median raw heartbeats, residual-guided | Median raw heartbeats, equation-guided |
| --- | ---: | ---: |
| Tagged accumulator with six eligible parameters | 2,749,458 | 1,216,224 |
| Doubled numeric accumulator | 245,829 | 96,977 |
| Doubled List accumulator | 139,505 | 62,485 |
| Fixed-point rollback control | 41,215 | 95,163 |

Equation guidance reduced allocation work on seven cases and increased it on three. The parse and equation scan are charged to the tactic, as is the deliberately failed speculative attempt. The rollback control and the wrapper make the costs of a bad or missing prediction visible. Further Phase 3 work should test this choice of motive on problems whose induction variable and cleanup rules were selected independently of the candidate. [Benchmark protocol](../benchmarks/README.md#phase-3-induction-development-suite)

### Selecting induction variables and unfolding rules from the goal

The previous induction experiments supplied a focus and a simplification recipe for each theorem. The new `induct_auto` tactic reads an introduced goal and builds its own list of eligible Nat and List variables. For each variable it counts distinct recursive functions that use it at an argument position that decreases in a direct self-call. The count includes positions found in equations where no other parameters change. It ranks by this evidence, with local-context order as a deterministic tie-breaker.

For each candidate, the tactic gives `simp_all` the recursive definitions inferred for that variable, along with the same six arithmetic and List rewrites on every case. It reuses the existing equation-guided induction and generalization engine. Failed focus attempts roll back before another focus is tried. The search tries at most three variables. `induct_auto_context` uses the same candidate-specific cleanup and search budget in context order. Holding these fixed isolates the effect of ranking. The tactic uses structural induction on a selected variable. Lean also has a functional induction tactic that follows a function's generated induction principle. [Lean tactic reference](https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/#fun_induction)

The five binder-order challenge cases reuse development definitions and deliberately put a successful focus after other Nat or List variables. They contain no focus or simp annotations. Across three repeats, the ranked tactic solved all five on its first focus attempt. The context-order control solved four, requiring two or three attempts for each, and exhausted its budget before reaching the fourth variable on the remaining case. On the reordered tagged-accumulator goal with focus third, median allocation work fell from 1,128,894 to 162,004 raw heartbeats. The reordering suite is a test of sensitivity to binder order within known families.

On the original ten-case induction suite, both automatic tactics solved 9/10, while `induct_equations` with a supplied focus and simplification rules solved 10/10. All nine automatic successes used the first context candidate, so ranking had no coverage advantage there. The remaining theorem uses a nonrecursive wrapper around `countFrom`. Direct-head analysis therefore left the wrapper out of the inferred simplification rules. Bounded wrapper unfolding is a concrete follow-up. A separate experiment with new definitions and independently specified cleanup rules is still needed to estimate broader usefulness.

The two comparisons totalled 120 invocations. Solve statuses, proof sizes, and search counters agreed across repetitions. The build and the induction, Horn, and certificate tests passed. A separate Lean checker accepted the automatically generated proof of a temporary tagged-accumulator smoke case whose evaluator imports omitted the candidate tactic. [Reproduction commands](../benchmarks/README.md#automatic-induction-setup)

## Phase 4 · First controlled transfer experiment

Phase 3 produced two implemented research directions, Horn proof scheduling and induction setup. Phase 4 begins by evaluating the induction prototype on fresh recursive definitions while keeping both solver sources fixed. The [transfer corpus](../benchmarks/data/induction-transfer-development.json) adds changes to multiple state parameters, List output accumulation, recursive counting, a wrapper, a case-splitting workload, mutual recursion, and a Tree workload. It is a public diagnostic set authored for this experiment. The public validation split and the independent protected evaluator remain outside this comparison.

The planned comparison uses three repetitions per case with default Aesop and Grind, automatic induction with ranking and context order, and equation-guided induction with an explicit focus and rewrite list. Within the two automatic tactics, the order is the only changed setting. The explicit tactic helps diagnose whether disclosed setup information recovers a proof but gets extra information. Predictions before the run are that direct state updates will transfer, a nonrecursive wrapper will impede unfolding, and single-variable Nat/List structural induction with simplification will struggle with missing case splits, mutually recursive invariants, and Tree. Status and kernel acceptance take precedence over timing.

### Frozen comparison

The frozen run used 120 invocations. Solve outcomes, proof sizes, and any reported tactic counters were stable across three repetitions. Ranked and context-order automatic induction both solved the state-swapping sum, List output accumulation, and double-size goals. The explicit setup additionally exposed the wrapper and solved its goal. Default Aesop and Grind solved zero of eight cases. The comparison measures these configurations on eight authored induction problems.

| Method | Cases proved |
| --- | ---: |
| Default Aesop | 0/8 |
| Default Grind | 0/8 |
| Ranked automatic induction | 3/8 |
| Context-order automatic induction | 3/8 |
| Equation-guided induction with supplied setup | 4/8 |

All eight propositions were independently proved in a temporary Lean file outside the benchmark imports. The Boolean state and List-budget cases closed after a case split on a secondary parameter. The mutually recursive count closed using a joint invariant for both functions. The Tree case closed by Tree induction, which the prototype's Nat/List recursor selection excludes. These proofs identify successful interventions for the observed failures. They leave open whether other proof strategies can close the same goals.

The frozen induction source SHA-256 was `9ce4ce1c72fd2fa9e67b4ec7d125666350aa0486d6ab903fd6f6c402b38cce09`. The benchmark dataset and import hashes are recorded in the run output.

### Follow-up · One-step wrapper recognition

The repeated wrapper failure motivated `induct_auto_wrappers`. It inspects one forwarding definition whose body directly calls a registered recursive function with the wrapper's own parameters. It maps the recursive function's decreasing argument back through that forwarding call and adds the wrapper and recursive function to the inferred unfoldings. It retains the same focus budget and structural induction engine. The recognition is bounded to one layer and accepts parameter reordering.

The paired follow-up reran both variants under the same solver revision for 48 invocations with unchanged propositions and fixture imports. Automatic induction solved 3/8 and wrapper-aware induction solved 4/8. Only the wrapper case changed outcome. It produced a checked proof at a median of 112,111 raw heartbeats, versus 121,387 for the original tactic's failed attempt. The other seven cases incurred 117 to 365 additional median raw heartbeats. A single smoke run also solved all ten cases in the earlier induction suite with wrapper recognition enabled. This follow-up targeted an observed weakness and serves as development evidence.

The Lean build and the induction, Horn, and certificate regressions passed. For the remaining transfer failures, secondary case splitting and joint induction hypotheses are distinct hypotheses for the next Phase 4 iteration. [Reproduction commands](../benchmarks/README.md#phase-4-induction-transfer)

### Follow-up · Bounded secondary case splitting

The earlier independent proofs suggest that a single secondary split can close the Boolean-state and List-budget cases. The new variant runs the existing cleanup first and inspects only the remaining goal. It considers a Bool variable occurring in the residual before a List variable, using local-context order within each type. It runs the same cleanup again on the constructor branches and keeps the split only if every branch closes. Otherwise it rolls back and retains the original residual for induction-motive analysis. The variant uses the same wrapper recognition and induction focus budget as the control.

The paired comparison uses the existing eight transfer statements, unchanged, and three repetitions of both methods. The predicted coverage gains are the Bool and List-budget cases. The mutual count and Tree cases exercise failures the change does not target. A repeat of the original ten-case induction suite checks for regressions on earlier goals. The retained-split counters describe the successful proof path. Total tactic time and heartbeats also charge for rolled-back splits and failed induction attempts.

The motivation is a deliberately narrow ablation. Lean's waterfall tactic already combines induction, case analysis, and simplification in a broader search. It provides a relevant comparator once evaluated under the same imports and Lean revision. [Lean waterfall](https://samth.github.io/waterfall/)

| Transfer case | Wrapper control | With secondary split | Median raw heartbeats, control / split |
| --- | ---: | ---: | ---: |
| Boolean state update | Unsolved | Proved | 720,381 / 275,339 |
| List budget | Unsolved | Proved | 231,963 / 257,245 |
| Mutual count | Unsolved | Unsolved | 59,647 / 60,348 |
| Tree mirror | Unsolved | Unsolved | 3,765 / 3,765 |

Coverage moved from 4/8 to 6/8 across 48 paired invocations. Each additional proof retained one split with two constructor goals. The four previously solved transfer cases retained zero splits and incurred 204 to 237 additional median raw heartbeats. The earlier ten-case suite still solved 10/10 with both variants in a paired smoke run. Solve outcomes, proof sizes, and search counters were stable across the repeated transfer runs.

The regression suite passed. It includes independent Boolean and List fixtures and verifies rollback after just one of two speculative constructor branches closes. A temporary public proof using the new tactic passed the separate certificate checker. [Reproduction commands](../benchmarks/README.md#phase-4-induction-transfer)

**Next experiment.** Freeze the wrapper-and-split solver as the control. Derive a candidate joint induction hypothesis from a group of mutually recursive functions and test it on fresh families with two and three cooperating functions. Include negative controls in which the companion invariant is insufficient and charge for strengthening, proof construction, and rollback. Measure coverage against the frozen control and, if compatible with the pinned toolchain, waterfall. This directly tests the remaining mutual-recursion failure while holding the recursor class fixed.

### Follow-up · Joint motives for mutual recursion

The wrapper-and-split solver is the control and its source remains unchanged. The candidate runs that solver first. On failure, for a goal of the form `f n = rhs`, it examines the successor equations of unary Nat functions and follows direct calls on the predecessor. It searches at most four reachable functions and keeps those that can reach the target function again. For a component with at least two functions, it proposes a conjunction obtained by replacing `f` with each companion while keeping the same right-hand side. The original target stays first in the conjunction. After Nat induction and simplification, Lean projects the original statement out of the checked proof. Failed strengthening is rolled back.

The planned comparison includes three matching-specification problems across two- and three-function cycles. Two negative controls use different companion specifications, with disagreement in the base case and in the successor case, respectively. A plain recursive theorem checks the existing proof path. A one-way dependency checks that graph reachability alone does not cause a function to be included in the joint motive. Run three repetitions with the frozen control, the candidate, default Aesop, and default Grind. Tactic measurements charge for the control attempt and any failed strengthening.

Across 84 invocations, the joint extension proved 4/7 cases and the frozen wrapper-and-split control proved 1/7. Default Aesop and Grind proved 0/7 on these authored cases. Outcomes, proof sizes, and reported counters agreed across repetitions. The gains were exactly the three shared-specification cycles. The ordinary recursion case stayed on the original proof path. The one-way dependency did not produce a bundle because its callee could not return to the root in the call graph.

| Case | Proposed members | Outcome of joint fallback | Median raw heartbeats, control / extension |
| --- | ---: | --- | ---: |
| Counting pair | 2 | Proved | 60,342 / 131,943 |
| Doubling triple | 3 | Proved | 101,729 / 241,775 |
| Zero-valued pair | 2 | Proved | 55,915 / 112,110 |
| Different base offsets | 2 | Rejected | 88,810 / 119,779 |
| Companion differs in successor case | 2 | Rejected | 56,064 / 149,370 |
| One-way dependency | — | No bundle | 81,313 / 83,139 |

Independent Lean proofs confirmed that all seven original statements hold. They also confirmed that the copied companion equation in the offset case fails at zero and the copied equation in the other mismatch fails at one. The separate certificate checker accepted a proof from the three-function fallback with only the recursive definitions available in its project imports. The package build and regressions passed. The suite uses public synthetic development cases. The upstream waterfall toolchain file lists Lean 4.33.1 and this project uses 4.36.0, so the comparison used the pinned local baselines. [Waterfall toolchain](https://raw.githubusercontent.com/samth/waterfall/main/lean-toolchain) · [Benchmark protocol](../benchmarks/README.md#phase-4-joint-induction)

**Next experiment.** Infer a separate right-hand side for each companion from its base and successor equations. Start with a small offset template for Nat-valued functions, reject candidates contradicted by base equations before induction, and compare against the shared-right-hand-side solver on fresh heterogeneous cycles. Retain the equal-specification cases as a cost regression check and measure both success and work spent on false candidates.

### Follow-up · Inferring offsets for companion specifications

The shared-specification fallback fails when cooperating functions use different offsets. The new candidate computes the target's proposed value at zero and compares it with its zero equation. It rejects a numeric disagreement before attempting the joint induction. For each companion it reads the zero equation and infers the constant difference. A positive difference adds a constant to the right-hand side. A negative difference adds the constant to the companion's left-hand side, which avoids truncation of natural subtraction. The same call-graph and component bound apply. The successor equations enter the induction check, and a matching base alone does not certify the proposed offset.

The fresh diagnostic suite has positive and negative offsets, a mixed three-function cycle, a case with equal bases and different growth, and an intentionally false target with an inconsistent base. Compare shared specifications with their original cleanup, shared specifications with an added Omega cleanup, and inferred offsets with the same Omega cleanup. The shared-plus-Omega control isolates the contribution of the conjecture from that of arithmetic proof search. Rerun the earlier seven-case suite for a cost and coverage check. These are public development experiments.

For an exact natural-number offset, numeric base values uniquely determine the difference. The inference therefore proposes one bundle rather than enumerating constant offsets. When a base expression cannot be evaluated by Lean's numeric evaluator, the offset path ends. This is a scope restriction and can leave true goals open, especially where a local hypothesis constrains the induction variable. Successful paths still go through checked induction and projection. Independent Lean proofs confirmed the four true statements in the fresh suite and refuted the inconsistent-base assertion at zero. The build, regressions, and a separate certificate replay passed.

**Results.** Three repetitions across both suites and three methods produced 108 invocations. Solve statuses, proof sizes, joint counters, and offset counters agreed across repetitions. On the fresh suite, inferred offsets proved three of the four true goals. Both shared-specification methods proved zero, including the control with the same Omega cleanup. The base filter rejected the false assertion before a bundle attempt, using a median of 149,786 raw heartbeats versus 185,147 for shared specifications with Omega. The different-growth case reached induction and remained open. It illustrates the insufficiency of matching numeric bases.

On the older suite, the offset tactic solved 5/7 versus 4/7 for both shared variants. The gain was the former base-offset mismatch. Relative to shared specifications with Omega, offset inference added 474 to 546 median raw heartbeats on the three previously solved matching-specification cycles. It left the ordinary recursion and one-way dependency paths unchanged. The mixed-offset triple required 789,670 median raw heartbeats, including the original failed tactic and its subsequent joint proof.

**Next experiment.** Add a bounded affine template that allows a different slope as well as a different constant for each companion. Use the zero and first successor equations to propose coefficients, then check the general successor equations before spending the full induction budget. Compare against fixed offsets and shared specifications with the same arithmetic backend on fresh different-growth cycles, including cases that fit the first two values but diverge later. [Reproduction commands](../benchmarks/README.md#joint-induction-with-companion-offsets)

### Follow-up · Affine companion specifications

The new variant fits `slope * n + base` independently for each unary Nat companion. It obtains exact numeric values from the Lean evaluator at zero and one, accepts nonnegative slopes, and keeps the original target equation as the first conjunct. The screened variant checks the fit at two. Both variants check the target at their sample inputs and send surviving conjectures to the same simplification and Omega backend as the offset control. They check the general successor goal before the base goal. Passing samples alone earns no proof credit.

The fresh suite tests different slopes in a pair, distinct slopes in a triple, and a faster-growing target than its companion. Its controls include companions that first deviate from their affine samples at two and at three, and a false original target. Compare fixed offsets, two-sample affine fitting, and screened affine fitting on this suite. Rerun the earlier joint and offset suites with fixed offsets and screened fitting. The predicted result is increased proof coverage on genuinely affine cycles and an early-rejection benefit only where the sampled values expose a mismatch.

On the fresh suite, both affine variants proved three of the five true targets. Fixed offsets proved zero. The two remaining true targets have a companion with a finite deviation from the fitted line. Independent Lean proofs checked all five true targets and verified that the companions first disagree with the line at the intended inputs. The deliberately false target was refuted at one. Those reference proofs were kept out of the benchmark imports.

| Case | Two samples | Three samples | Median raw heartbeats, two / three |
| --- | --- | --- | ---: |
| Constant and growing pair | Proved | Proved | 451,187 / 453,794 |
| Three slopes | Proved | Proved | 865,541 / 869,919 |
| Target grows faster | Proved | Proved | 812,387 / 815,158 |
| Companion diverges at two | Rejected in induction | Rejected by sample | 139,717 / 67,006 |
| Companion diverges at three | Rejected in induction | Rejected in induction | 139,660 / 142,962 |
| False target | Rejected by sample | Rejected by sample | 93,540 / 96,314 |

The extra sample cut allocation work by about 52% on the early-divergence control. It added work on each successful case without changing its proof size. This ablation isolates the third sample. Comparisons with fixed offsets also include a different conjecture shape and successor-first branch order.

Across 126 invocations in the three suites, proof outcomes, proof sizes, and decision counters agreed across repetitions. Screened affine fitting preserved every previously solved case and raised the joint suite from 5/7 to 6/7 and the offset suite from 3/5 to 4/5. Both gains were earlier different-growth cases. On the already solvable equal-slope doubling triple, however, the new representation increased median raw heartbeats from 242,460 to 428,546 and proof nodes from 6,219 to 6,811. On some older offset cases affine forms reduced proof cost, so the cheaper representation depends on the goal.

The build and regressions passed. A separate checker accepted a fresh three-function certificate. The observations are limited to the public synthetic suites. [Reproduction commands](../benchmarks/README.md#affine-companion-specifications)

**Next experiment.** Test a representation-selection ablation. After sampling, preserve the target's expression and use relative offsets for companions whose slopes match it. Use standalone affine forms for companions whose slopes differ. Compare the resulting mixed bundle with both existing variants on fresh and regression cases. In particular, check whether it retains the different-growth gains while recovering the cheaper proof on the doubling triple. Keep the finite-deviation cases as rejection controls.

### Follow-up · Choosing representations within a joint motive

The next ablation keeps the sampled affine coefficients and successor-first arithmetic cleanup fixed. A new variant parses the target's right-hand side for a narrow Nat affine syntax of numerals, the induction variable, successor, addition, and multiplication by a constant. When a companion has that slope, it uses a relative offset and preserves the original expression. It uses a standalone affine form for other companions. If the parser declines the target, all companions keep standalone forms. The guard avoids substituting a target that happens to agree with a line on the first three inputs.

The planned comparison uses fixed offsets, standalone affine forms, and mixed representations on four fresh cases. They include a triple that needs both representations, two equal-slope offset pairs written differently, and a non-affine target whose initial samples look linear. Rerun the older joint and affine suites with standalone and mixed forms to test coverage, allocation cost, and the doubling triple. The two compared affine modes use the same sampling and branch order. The baseline Nat/List induction source remains fixed.

The initial wrapper-based non-affine case stayed open under both affine methods even though independent Lean proofs established its target. An inline companion case was added before the final comparison to separate the guard from the wrapper's simplification requirements. With the conditional inline, both affine methods proved the original target. Mixed selection used zero relative companions. Independent proofs confirmed that the two expressions agree on the sampled inputs but disagree at three, so unconditional relative reuse would have proposed a false companion statement.

The final comparison comprised 123 invocations across the new five-case suite and the previous joint and affine suites. Proof outcomes, proof sizes, and decision counters agreed across repetitions. Standalone and mixed forms both solved 4/5 on the new suite, 6/7 on the joint suite, and 3/6 on the affine suite, with identical solved sets. Fixed offsets solved 2/5 on the new suite. Independent reference proofs established all five new targets outside the benchmark imports.

| Case | Relative companions | Median raw heartbeats, standalone / mixed | Proof nodes, standalone / mixed |
| --- | ---: | ---: | ---: |
| Earlier equal-base doubling triple | 2 | 428,547 / 251,617 | 6,811 / 6,219 |
| Fresh mixed-slope triple | 1 | 806,353 / 882,342 | 12,635 / 14,329 |
| Fresh equal-slope, nonzero offset | 1 | 785,604 / 881,024 | 10,523 / 19,621 |
| Fresh multiplicative syntax, nonzero offset | 1 | 368,650 / 522,430 | 6,647 / 6,711 |

Preserving syntax reduced work by about 41% on the doubling triple. Equal slope alone was insufficient to predict that benefit. Each fresh case that selected a nonzero relative offset used more allocation work than the standalone form. The observations establish a representation tradeoff on these authored examples. The build and regressions passed, and a separate checker accepted a fresh certificate using both representations. [Reproduction commands](../benchmarks/README.md#selecting-a-representation-per-companion)

**Next experiment.** Isolate exact reuse at offset zero. Preserve the target expression only when the companion matches both its slope and base, use a standalone affine form for nonzero offsets, and compare the rule against both existing variants on fresh cycles selected before measuring outcomes. Test zero-offset and nonzero-offset examples separately to see whether this keeps the doubling-triple savings without paying the nonzero-offset cost.

### Follow-up · Exact reuse at offset zero

The next ablation reuses a syntactically recognized affine target expression only when the companion's inferred slope and base both match. Companions with nonzero offsets use their standalone affine forms. The three compared policies share the sampler, final arithmetic cleanup, and successor-first branch order. The Nat/List induction engine remains fixed.

The fresh suite was specified before solver runs. It has a same-base triple with a noncanonical target expression, a four-function cycle containing an exact match, an offset, and a different slope, a nonzero-offset pair, a same-base pair with different growth, and a canonical same-base pair. Compare exact reuse with standalone and mixed representations on these cases. Rerun the previous joint and representation suites to check the earlier doubling triple and nonzero-offset regressions. The hypothesis is that exact reuse preserves gains due to identical syntax while avoiding work introduced by shifting that syntax.

Independent Lean reference proofs established all five fresh statements outside the benchmark imports. Each solver proved all five. The four-function cycle exercised the intended branch distinction. Mixed selection reused two expressions, including the shifted companion. Exact selection reused only the exact companion and built standalone forms for the shifted and different-slope companions.

| Fresh case | Median raw heartbeats, standalone / mixed / exact | Proof nodes, standalone / mixed / exact |
| --- | ---: | ---: |
| Same-base triple | 881,512 / 635,251 / 635,251 | 14,781 / 23,097 / 23,097 |
| Four-function cycle | 971,637 / 978,778 / 873,871 | 19,373 / 23,107 / 21,305 |
| Nonzero-offset pair | 540,495 / 438,249 / 540,861 | 6,613 / 10,057 / 6,613 |
| Same base, different slope | 467,167 / 467,244 / 467,244 | 5,331 / 5,331 / 5,331 |
| Canonical same-base pair | 201,968 / 201,912 / 201,912 | 3,111 / 3,111 / 3,111 |

The zero-offset rule reduced allocation work by 28% on the fresh same-base triple and by 10% on the four-function case against standalone forms. The proofs grew in both cases by the unshared expression-size metric. The fresh shifted pair had the opposite search tradeoff. The nonzero relative representation used about 19% fewer heartbeats than exact reuse, with a larger proof. This is a counterexample to using the offset alone as a reliable proxy for search cost.

Across 123 invocations, all variants had identical solved sets. The earlier joint suite remained at 6/7 for all three. On its doubling triple, exact reuse kept the mixed variant's 41% allocation-work reduction versus standalone construction, from 428,565 to 251,633 median raw heartbeats, and reduced unshared proof size from 6,811 to 6,219 nodes. The prior five-case representation suite still scored 4/5 for every variant in a single smoke run. Repeated outcomes, proof sizes, and decision counters were stable in the fresh and joint suites. The build and regressions passed. A separate checker accepted an exact-reuse proof of a temporary four-function goal. [Reproduction commands](../benchmarks/README.md#exact-reuse-at-offset-zero)

**Next experiment.** Test a bounded successor simplification probe as a representation selector. Where standalone and reuse forms actually differ, simplify the successor obligations of each under the same small budget and rank the remaining arithmetic subgoals by count and expression size. Resume the chosen proof state. Compare the total work with the static policies on fresh cases and charge for the discarded probe. Include cases where the static policies disagree on the cheapest proof and report proof size alongside search work.

### Follow-up · Bounded successor probes for representation selection

The adaptive tactic samples each function once and constructs the same three bundles as the static policies. It deduplicates structurally identical bundles and skips probing when only one remains. For each distinct bundle it initializes induction and simplifies the successor goal with a local cap of 150,000 raw heartbeats and the enclosing command's remaining budget. The score is lexicographic in unsolved-goal count and unshared target-expression nodes. Ties keep the first candidate in exact, standalone, relative order. The tactic resumes the winning saved state for arithmetic cleanup and the base goal. If every probe fails to complete, it tries the exact representation normally. It attempts only one proof after selecting a completed probe.

The fresh suite was specified before solver runs. It includes an equal-specification pair, a signed-offset triple, a four-function cycle with distinct bundles from all three policies, an identity case with identical bundles, and a companion that deviates after the sampled inputs. Compare all four methods on the fresh suite and the prior exact-reuse suite, with three repetitions. All work from discarded probes counts toward the measured tactic work. The hypothesis is that bounded residual scoring can recover enough of the cheaper cases to justify its overhead, while the identical-bundle case should bypass the probes.

The first instrumentation run exposed a candidate-construction error. The adaptive standalone candidate received the recognized target syntax, making it identical to exact reuse on cases intended to distinguish them. That run was discarded. The corrected comparison passes no recognized target shape to the standalone generator and leaves the fixtures, cap, and scoring rule fixed.

Independent Lean proofs established all five fresh statements outside the benchmark imports, including the true target whose companion deviates at four. Each method solved four cases and left the late-deviation case open. On the three fresh cases with distinct bundles, no probe completed within the cap and the tactic fell back to exact reuse. On the two one-bundle cases, it skipped probing.

| Fresh case | Distinct / completed probes | Median raw heartbeats, exact / probe |
| --- | ---: | ---: |
| Equal-specification pair | 2 / 0 | 577,737 / 876,545 |
| Signed-offset triple | 2 / 0 | 702,261 / 1,000,075 |
| Four-function cycle | 3 / 0 | 1,162,433 / 1,610,061 |
| Identical bundles | 1 / 0 | 138,808 / 139,155 |
| Late companion deviation | 1 / 0 | 143,417 / 143,804 |

A small regression tested completed probes and preservation of a sibling goal. A separate Lean checker accepted a temporary proof that completed both candidates and resumed the selected state. Those checks establish that state resumption works. The benchmark comparison measures the cost of the prefix.

Across 120 corrected invocations, all four methods solved 4/5 fresh cases and 5/5 regression cases, with stable outcomes, proof sizes, and decision counters. No probe completed under the cap on any of the six benchmark cases with distinct bundles. Relative to direct exact reuse, probing and fallback added roughly 298,000 to 449,000 median raw heartbeats on those cases. The four one-bundle cases bypassed probing. Build, induction, Horn, and certificate regressions passed. The tested budget and prefix give a negative cost result. Ranking quality on the larger cases remains unmeasured because there were no completed probes to rank. [Reproduction commands](../benchmarks/README.md#bounded-successor-probes)

**Next experiment.** Replace full successor simplification with a cheap static estimate after one symbolic expansion of the recursive equations. Count remaining function calls and arithmetic expression size without building a speculative proof state. Compare its choices and total charged work with exact reuse and the cheapest measured static policy per case. The latter gives a reference for the potential gain from switching representations. Use new cases with differing cheapest representations and keep the existing one-bundle cases as overhead controls.

### Follow-up · Scoring a single symbolic successor expansion

The selector constructs the existing exact, standalone, and relative bundles, deduplicates them, and retrieves one general successor equation per function. It expands each conjecture at the successor once and substitutes the bundle's companion values on direct predecessor calls. For a shifted left-hand side such as `g n + k = rhs`, the estimated value is `rhs - k`. The score counts remaining calls to the mutually recursive component and then expression nodes, ignoring the instance arguments of common arithmetic notation. It discards structurally identical sides. Exact, standalone, and relative order breaks score ties. This pass creates no speculative proof goals. The selected bundle still goes through the usual Lean proof. A missing equation or unsupported form falls back to exact reuse if none can be scored.

The fresh cases were specified before running the selector. They cover an equal-base pair with a noncanonical expression, a four-function cycle with multiple usable representations, both signs of offset, and a one-bundle control. Compare symbolic selection with the three static policies on this suite and the earlier exact-reuse suite, three repetitions each. Use the cheapest measured static choice per case as a descriptive reference for how much a selector might save with perfect choices. All selector and subsequent proof work counts in its cost.

The first instrumentation run caught an encoding mismatch for negative relative offsets. The scorer recognized a direct Nat addition, while the actual bundle constructor uses an overloaded addition node. The corrected scorer recognizes the constructor's exact expression shape. Keep the score order and fixtures fixed for the corrected comparison.

All four policies solved all ten cases across 120 invocations. Outcomes, proof sizes, and selection counters agreed across repetitions. The selector scored every distinct bundle on cases with multiple choices and bypassed scoring on the one-bundle controls. Independent Lean reference proofs established the five fresh statements outside the benchmark imports. The build and three selector regressions passed, and a separate checker accepted a proof of the fresh four-function target produced by the selector.

| Case | Selected bundle | Exact reuse | Cheapest static policy | Symbolic selector |
| --- | --- | ---: | ---: | ---: |
| Fresh equal quadruple slope | Standalone | 765,631 | 765,631 | 984,798 |
| Fresh four-function ring | Standalone | 1,036,312 | 1,036,312 | 1,113,130 |
| Fresh positive offset | Exact reuse | 543,950 | 435,015 | 545,858 |
| Fresh negative offset | Exact reuse | 796,026 | 795,654 | 797,694 |
| Fresh identical bundles | Exact reuse | 138,761 | 138,637 | 139,135 |
| Earlier same-base triple | Standalone | 635,452 | 635,452 | 884,131 |
| Earlier four representations | Standalone | 873,947 | 873,947 | 975,072 |
| Earlier shifted pair | Exact reuse | 540,936 | 438,449 | 542,790 |
| Earlier same base, different slope | Exact reuse | 467,319 | 467,242 | 467,737 |
| Earlier canonical pair | Exact reuse | 202,112 | 202,112 | 202,515 |

The table reports median raw tactic heartbeats for each case. Their sum increased by 652,414 (10.9%) over exact reuse, with an increase on every case. Comparing the selector to the static policy whose bundle it chose, the difference was 374 to 3,358 raw heartbeats per case, totaling 17,336. Most of the added allocation work came from the choice of representation. Standalone selection did reduce unshared proof size on all four cases where it was chosen. For example, the equal-slope pair dropped from 24,509 to 15,663 proof nodes while taking about 29% more work. The two cases with appreciable savings available from a relative offset both kept exact reuse. Choosing the cheapest static policy in hindsight would save 3.5% over exact reuse on these public synthetic cases. The comparison uses allocation counts because timing could be affected by concurrent diagnostic runs. [Reproduction commands](../benchmarks/README.md#single-expansion-symbolic-selection)

**Next experiment.** Keep exact reuse as the control and test a proof-producing affine normalization pass for successor equalities before Omega. Hold the companion bundles and branch order fixed, and send unsupported obligations to the existing cleanup. Include fresh cases with signed offsets and Nat subtraction that requires a side condition. Compare proof coverage, allocation work, and proof size to see whether reducing the cost of arithmetic discharge offers a larger gain than selecting among the measured bundles.

### Follow-up · Reflective affine normalization of successor equalities

The comparison keeps the exact-reuse bundle, branch order, and simplification fixed. It adds one pass after successor simplification and keeps Omega for residual goals. The public development fixtures were specified before running either method. They cover mixed multiplication syntax, a three-function cycle with positive and negative offsets, subtraction of a variable expression, subtraction whose operands cross as the predecessor grows, a false target that survives the three numeric samples, and a non-joint bypass control. Repeat both policies three times on the fresh suite and the two earlier selection suites. The hypothesis is that normalization closes straight-line successor equalities more cheaply, including subtractions whose nontruncation can be certified by comparing coefficients.

The normalizer reflects each arithmetic expression as a small syntax tree. It computes a slope and constant term from the leaves upward. Addition combines pairs componentwise, and multiplication scales a pair if the other operand has slope zero. Subtraction takes a componentwise difference when both coefficients dominate their counterparts. The soundness proof adds the subtrahend's pair back to the difference, then invokes Nat cancellation. The emitted proof applies the soundness theorem to both sides with a shared affine form. Lean checks the coefficient computations by reduction. The pass handles a residual conjunction as one goal, so a single unsupported conjunct sends the original conjunction to Omega. This is a restricted normalization experiment within the existing induction strategy. Related arithmetic automation includes Lean's reflected ring normalization and its Omega decision procedure. [Lean arithmetic normalization paper](https://drops.dagstuhl.de/storage/00lipics/lipics-vol382-itp2026/html/LIPIcs.ITP.2026.35/LIPIcs.ITP.2026.35.html) · [Lean Omega implementation](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Elab/Tactic/Omega.lean)

Both policies proved all 15 true targets across 96 invocations and left the delayed false target open. Independent Lean reference proofs established the five fresh true targets and refuted the false one at input three. The benchmark imports contain only the function definitions. A separate trust-level-zero checker accepted a generated certificate for a guarded-subtraction case. It imported the normalizer's proof theorem and the fixture, with no joint search tactic import. Outcomes, decisions, and proof sizes were stable across repetitions. The largest within-group spread was ten raw tactic heartbeats.

| Fresh case | Successor discharge | Median raw heartbeats, exact / normalize | Proof nodes, exact / normalize |
| --- | --- | ---: | ---: |
| Mixed multiplication syntax | Reflection | 1,089,159 / 1,020,511 | 10,243 / 9,753 |
| Signed-offset triple | Reflection | 746,878 / 625,971 | 12,841 / 12,081 |
| Variable subtraction | Reflection | 537,652 / 448,972 | 6,349 / 5,897 |
| Crossing subtraction | Omega fallback | 748,219 / 749,148 | 6,445 / 6,445 |
| Delayed false target | Joint attempt failed | 252,196 / 252,531 | — |
| Ordinary recursion | Joint path bypassed | 48,725 / 48,725 | 527 / 527 |

Reflection closed the successor goal on nine cases. Each used 6.3–17.8% fewer raw tactic heartbeats and produced a smaller proof. The crossing-subtraction fallback added 929 raw heartbeats. On the other five true cases, simplification already closed the successor or the ordinary induction path finished first. The sum of per-case median tactic heartbeats on true goals dropped from 9,172,611 to 8,379,121 (8.7%). The corresponding sum of tactic times fell by 6.9%. Whole-process time was mixed across the three suites, and median peak RSS differed by less than 4 MiB on every case. Coverage and savings are established on these synthetic development suites. [Reproduction commands](../benchmarks/README.md#reflective-affine-normalization-before-omega)

**Next experiment.** Keep reflective normalization as the arithmetic control and test a narrower successor simplifier driven by the component's equation lemmas and the induction hypotheses. Rewrite successor calls once, then substitute predecessor values using the existing companion equalities before invoking reflection. Preserve the current simplifier and Omega as a fallback. Measure work spent in rewriting and arithmetic separately, and include fresh wrapper and crossing-subtraction cases to exercise fallback.

### Follow-up · Targeted successor rewriting

Compare normalizing after ordinary simplification with first trying a target-only traversal. Fix the exact-reuse conjecture, branch order, base cleanup, and reflective normalizer. The fast path uses the unique general successor equation of each component function and the conjuncts of the actual induction hypothesis. If the rewritten target remains open after reflection, restart that branch on the original simplification, reflection, and Omega path. Measure the new rewrite, its discharge, and any fallback separately, charging all work done before rollback. Both policies start with the same ordinary induction attempt.

The fresh development cases were specified before solver runs. They exercise a successor equation whose entire body is a predecessor call, a guarded subtraction in a four-function ring, a wrapper with a global simp lemma, a subtraction that crosses its truncation boundary, and an ordinary recursion bypass. Rerun the earlier normalization, exact-reuse, and symbolic-choice suites with three repetitions per policy to measure coverage and costs. The hypothesis is that limiting rewriting to the successor target cuts allocation work and proof size on affine cycles, with overhead when broader simplification is necessary.

The traversal uses Lean's congruence machinery with fixed rewrite tables. A pre-order method matches the exact call on the successor and supplies its equation proof. The traversal then descends into that body, and a post-order method substitutes exact predecessor applications using projections of the joint hypothesis. The post-order rule can also replace the entire successor body when it is a predecessor application. The tactic declines equations with further component calls on other arguments. It bounds the speculative pass and restores the original proof state before fallback. The broad control uses the same pre-existing `simp_all` and arithmetic, with phase allocation counters added to both policies.

Both policies proved the 20 true case entries and left the deliberately false target open across 126 invocations. Proof sizes, route decisions, and outcomes agreed across repetitions, with up to five raw heartbeats of within-group variation. Independent Lean proofs established the five new fixture statements. The direct-alias entry duplicates the older symbolic suite's positive-offset pair up to names. It serves as a repeat of the direct predecessor substitution check. Counting the pair once changes the aggregate work reduction from 46.2% to 45.9%.

| New fixture entry | Route | Median rewrite heartbeats, control / targeted | Median total tactic heartbeats, control / targeted | Proof nodes, control / targeted |
| --- | --- | ---: | ---: | ---: |
| Direct predecessor alias | Narrow | 265,622 / 4,567 | 491,328 / 230,927 | 6,075 / 3,845 |
| Guarded four-function ring | Narrow | 689,103 / 8,147 | 1,021,970 / 358,552 | 27,043 / 15,079 |
| Wrapped predecessor | Fallback | 305,076 / 309,013 | 596,406 / 600,606 | 15,985 / 15,985 |
| Crossing subtraction | Fallback | 414,402 / 419,683 | 885,142 / 890,637 | 12,793 / 12,793 |
| Ordinary recursion | Bypass | — | 87,588 / 87,588 | 1,551 / 1,551 |

The fallback rewrite column sums the two measured rewrite phases. The narrow pass closed 15 entries and reduced their summed median total tactic work by 58.4%. Across those 15 entries, rewrite work fell from 5,541,430 to 83,302 raw heartbeats, while discharge work rose from 303,552 to 454,864. The narrow traversal left some equalities to reflection that full simplification would already close. Proofs shrank on 14 of the 15 entries. The identical-bundle identity case grew from 1,303 to 1,411 nodes. All three successful fallback proofs kept the control's proof size, at a total cost of 4,200 to 5,495 additional raw heartbeats each. Ordinary recursion bypassed the joint path in both policies.

On the true entries overall, summed median raw tactic heartbeats fell from 11,463,701 to 6,166,958, and summed proof nodes fell by 36.2%. Summed median tactic time fell by 25.8%, and summed median process time fell by 2.4%. This comparison is limited to public synthetic Nat recursion. The build and five regressions passed. A separate checker accepted a guarded four-function proof using the narrow path. The checker loaded the function definitions and the reflection theorem. [Reproduction commands](../benchmarks/README.md#targeted-successor-rewriting)

**Next experiment.** Measure the ordinary induction attempt, joint motive construction, and base case separately. Together with other tactic overhead, they account for about 86% of the work in cases where the narrow successor pass succeeds. Compare the current schedule with a deterministic policy that tries joint induction first when the call graph proves the goal belongs to a supported recursive cycle. Keep ordinary induction as the fallback and include fresh acyclic and wrapped recursion controls.

### Follow-up · Scheduling joint induction before ordinary induction

Compare the existing ordinary-first schedule with a schedule that checks joint eligibility first. Both use the same proof attempts, conjecture, successor tactics, base cleanup, and enclosing budget. The eligibility gate requires a direct unary Nat equality and a supported multi-function strongly connected component in the predecessor call graph. A failed joint attempt restores the original state before ordinary induction. Measure allocation work in ordinary induction, graph eligibility, conjecture inference, recursor setup, successor proof, and base proof for both schedules.

The fresh development cases were specified before solver runs. One affine cycle needs joint induction. Two cycles have recursive calls that ordinary simplification can cancel. One of these has a companion that diverges from its fitted affine form after the samples, so it should exercise joint-to-ordinary fallback. An acyclic edge and a simple forwarding definition test the eligibility gate. Repeat both schedules three times on these cases and the earlier successor, normalization, and mixed-domain induction transfer suites. The hypothesis is reduced work on goals requiring a joint motive, with an overhead on some cycles that ordinary induction can solve.

The smoke runs exposed a missing discriminator in the cancellation and one-way controls. The ordinary tactic's rule selector looks for direct self-calls in equation bodies. Both cancellation roots and the one-way caller now include a self-call that cancels by subtraction, so the ordinary tactic can select their unfolding rules. The theorem statements and the companion's late deviation stay fixed. The smoke runs also exposed two telemetry errors, a malformed delimiter and a route variable that kept its initial value inside the finalizer. The final comparison uses the corrected fixtures and logging.

Both schedules solved the same 22 of 24 entries across 144 invocations. The deliberately false Nat target and the Tree transfer goal remained open. Outcomes, route choices, and proof sizes within each policy were stable across repetitions. The largest within-group spread was four raw heartbeats. Independent Lean proofs established all five new targets, and a numeric check confirmed that the late-deviation companion passes the three samples and disagrees with its fitted line at four.

| Fresh case | Ordinary-first route | Joint-first route | Median total raw heartbeats, ordinary-first / joint-first | Proof nodes, ordinary-first / joint-first |
| --- | --- | --- | ---: | ---: |
| Affine cycle | Joint | Joint | 440,343 / 110,979 | 11,021 / 11,021 |
| Ordinary-solvable cycle | Ordinary | Joint | 168,888 / 85,531 | 4,789 / 7,755 |
| Late companion deviation | Ordinary | Joint attempt, then ordinary | 88,013 / 324,641 | 2,037 / 2,037 |
| Acyclic edge | Ordinary | Ordinary | 70,010 / 71,990 | 907 / 907 |
| Forwarding wrapper | Ordinary | Ordinary | 178,561 / 178,829 | 4,089 / 4,089 |

On the ten entries solved jointly by both schedules, ordinary-first spent 1,814,044 raw heartbeats on the initial ordinary attempts. Joint-first avoided those attempts and reduced summed median tactic work by 43.2% with identical proof sizes. For those joint-first runs, the summed median stage costs were 24,193 for eligibility, 93,780 for conjecture inference, 30,761 for recursor setup, 1,899,467 for the successor, and 309,331 for the base. The successor cost includes the broad fallback on the wrapped and crossing-subtraction cases.

The ten entries routed directly to ordinary induction by the new gate took 0.5% more allocation work in aggregate. Their proofs had the same sizes. The late-deviation control recovered the original proof after rollback, but spent 222,851 raw heartbeats on the unsuccessful successor before ordinary induction. By contrast, the other cancellation control finished quickly through narrow rewriting and reflection. A syntactic cycle is enough to propose a joint schedule, and the success of the narrow pass distinguishes these two cases.

Across all solved entries, the sum of median tactic heartbeats decreased from 5,837,993 to 4,191,305 (28.2%). The sum of median tactic times decreased by 5.6%, and the sum of median whole-process times decreased by 0.35%. Total unshared proof nodes increased by 2.6%, entirely from switching the ordinary-solvable cancellation control to a joint proof. These are public development results under a shared budget. The Lean build and six regressions passed, and a separate checker accepted a three-function proof produced by joint-first scheduling. [Reproduction commands](../benchmarks/README.md#joint-first-induction-scheduling)

**Next experiment.** Keep the fast joint pass first on supported cycles. If it stalls, test a cheap scan for companion calls that all disappear under direct cancellation in the root equation. For that pattern, try ordinary induction before the broad joint successor fallback, with the broad attempt still available if ordinary induction fails. Compare against both current schedules on fresh cases where companion calls vanish, where some survive, and where broad joint cleanup is essential.

### Follow-up · Cancellation-guided induction scheduling

Keep the proof attempts and shared budget fixed. After a narrow joint successor attempt stalls, scan the root's unique general successor equation. Skip subtrees of the form `x - x` for standard natural-number subtraction, using exact expression identity for the operands. Interleave ordinary induction only when the scan removes every reference to a companion in the component. If ordinary induction fails, resume the existing joint attempt at its broad successor fallback. This scan selects an order. The existing tactics must still prove the entire theorem.

The new public fixtures were specified before running the comparison. They cover cancellation of a compound term containing the only companion calls, a mixture of canceled and surviving calls, a case intended to resume broad joint induction after ordinary induction fails, and a crossing-subtraction obligation requiring broad arithmetic. Compare ordinary-first, joint-first, and the cancellation-guided variant with three repetitions on the new suite and the prior schedule, successor, and normalization suites. Measure the predictor's cost, ordinary and joint phase costs, proof size, and coverage. The main hypothesis is a lower cost on cancellation cycles whose companion specifications fail, with a possible additional ordinary-attempt cost when broad joint cleanup is essential.

The scan checks references in the original body and in the body with exact self-subtractions erased. It requires a companion reference in the original body. The scheduler only uses the scan after a narrow miss. For a positive decision, the checked proof that ultimately closes the original goal can come from either ordinary induction or the suspended joint proof. The raw phase counters exclude the intervening ordinary work and scan from successor work, and the enclosing tactic total charges every attempt and the two state switches.

| Case | Cancellation decision | Median raw heartbeats, ordinary-first / joint-first / cancellation-guided | Cancellation-guided proof route |
| --- | --- | ---: | --- |
| Fresh erased compound term | Cancelled | 166,483 / 551,717 / 190,899 | Ordinary induction after the narrow miss |
| Fresh surviving companion | Survives | 736,340 / 507,893 / 508,443 | Broad joint cleanup |
| Fresh resumption control | Cancelled | 474,253 / 327,708 / 473,342 | Broad joint cleanup after ordinary induction failed |
| Fresh crossing subtraction | Survives | 1,204,840 / 976,218 / 976,563 | Broad joint cleanup |
| Earlier late companion deviation | Cancelled | 88,029 / 324,792 / 125,194 | Ordinary induction after the narrow miss |

The fresh erased-companion case saved about 65% versus joint-first, and the earlier late-deviation case saved about 61%. The ordinary-first control remained cheapest on both. On the resumption control, trying ordinary induction added 145,634 raw heartbeats versus joint-first. It cost nearly the same as running ordinary induction before any joint work. For the fresh surviving-call and crossing-subtraction controls, the scan retained the broad joint route and added 550 and 345 raw heartbeats, respectively.

All three schedules proved the same 19 of 20 entries across 180 invocations. The intentionally false target remained open. The scan ran on nine entries and classified three as cancelled. Ordinary induction closed two of those, and the saved joint proof closed the third after ordinary failed. Proof sizes and routes were stable across repetitions, and the largest within-group spread was four raw tactic heartbeats. Independent Lean proofs established the four new targets. A direct numeric check confirmed that the fresh erased-companion case's companion agrees with its fit on the three samples and deviates at six.

Across the solved entries, the sum of median raw tactic heartbeats was 7,303,686 with ordinary-first, 5,496,753 with joint-first, and 5,085,613 with cancellation-guided scheduling. The last figure is 30.4% lower than ordinary-first and 7.5% lower than joint-first. Against joint-first, the sum of median tactic times fell by 2.1% and process times fell by 0.3%. Each individual proof had the same unshared size as under joint-first. Scan costs ranged from 225 to 625 raw heartbeats, and unscanned solved entries added at most 91 raw heartbeats. The comparison measures these public synthetic development cases. The build and seven regressions passed. A separate checker accepted proofs from both state transitions, ordinary induction after cancellation and joint induction resumed after the ordinary attempt failed. [Reproduction commands](../benchmarks/README.md#cancellation-guided-induction-scheduling)

**Next experiment.** Replace the full ordinary detour after a positive cancellation decision with a bounded proof attempt using the root's equations, direct cancellation, and affine reflection. Resume broad joint cleanup on a miss, with full ordinary induction still available after joint failure. Test whether this retains the two savings while lowering the cost of the resumption control, and add fresh cases where self-recursive calls survive the companion cancellation.

### Follow-up · Bounded proof of the root after cancellation

Keep the same joint conjecture, narrow successor pass, cancellation scan, and shared budget. After a positive scan, try unary Nat induction on the original root goal. Expand only the root successor equation and replace direct predecessor calls using the root induction hypothesis. Prove each exact self-subtraction with `Nat.sub_self`, discharge the successor with affine reflection, and use the root's zero equation for the base. Set a local cap of 30,000 raw heartbeats, one fifth of the existing narrow successor cap. On a miss, restore the suspended joint proof and try broad joint cleanup. Full ordinary induction remains available after a failed joint proof.

The fresh development cases were specified before solver runs. All three retain a self-recursive call after companion cancellation. The first leaves a straight-line affine successor. The second leaves a conditional that broad simplification can eliminate. The third leaves a wrapper outside the local rewrite rules and a companion that deviates after the samples, so it should exercise ordinary induction after both earlier attempts fail. Compare joint-first, cancellation-guided ordinary induction, and the bounded root variant with three repetitions on the new suite and the earlier cancellation, scheduling, and normalization suites. The prediction is a cheaper miss on the earlier resumption control and a proof that actually uses its own induction hypothesis on the fresh affine case.

In the first smoke run, the bounded attempt proved the affine self-call target, while both controls left it open. The other two fresh cases stayed open under all policies. Inspection found a surviving conditional in the broad successor proof and an undistributed multiplication in ordinary induction. The corrected diagnostic fixture gives the conditional an independent simplification lemma through an arithmetic wrapper and adds the specialized `7 * (n + 1) = 7 * n + 7` rewrite for the ordinary fallback. The theorem statements, arithmetic meanings of the definitions, and tested solver algorithms are fixed across the correction.

| Case | Root attempt | Median raw tactic heartbeats, joint-first / cancellation / bounded root | Bounded root schedule route |
| --- | --- | ---: | --- |
| Fresh affine self-call | Closed | 1,468,599 / 1,467,633 / 72,334 | Root induction |
| Fresh conditional self-call | Miss | 327,471 / 504,491 / 331,249 | Resumed joint proof |
| Fresh ordinary fallback after joint failure | Miss | 691,654 / 165,166 / 695,369 | Ordinary induction |
| Earlier erased compound term | Closed | 551,703 / 190,887 / 45,057 | Root induction |
| Earlier resumption control | Miss | 327,709 / 473,328 / 331,394 | Resumed joint proof |
| Earlier late companion deviation | Closed | 324,778 / 125,182 / 52,149 | Root induction |

The bounded variant proved the affine self-call with a 2,771-node proof that substitutes the root's induction hypothesis. Both controls exhausted their attempts on this true goal. Its companion fits the sampled inputs and diverges later, and ordinary simplification leaves arithmetic in the target's mixed additive and multiplicative syntax. The bounded variant handled both because cancellation removes the companion and reflection proves the remaining affine identity. Independent Lean proofs established all three new targets and verified the late divergences of the affine and wrapper cases' companions.

Across 162 invocations, bounded root proved 17 of 18 entries and both controls proved 16. The deliberate false target remained open under every policy. The bounded attempt ran on six entries and closed three. Its successful runs used 12,868 to 22,593 raw heartbeats. Its misses used 2,800 to 2,901. Two misses resumed and completed joint induction. The other recovered through ordinary induction after the joint attempt failed. The wrapper case spent 534,451 raw heartbeats in successor work under the bounded schedule. This delayed ordinary induction by about 530,000 total raw heartbeats versus the cancellation control, which could use its known arithmetic simp lemmas immediately.

On the 16 common solved entries, summed median tactic heartbeats were 5,134,726 for joint-first, 4,372,758 for cancellation-guided ordinary induction, and 4,369,726 for bounded root. The bounded result is 14.9% below joint-first and 0.07% below cancellation-guided ordinary induction. Against the cancellation control, summed median tactic time fell by 4.0%, summed median process time changed by about 0.01%, and summed unshared proof nodes fell by 2.8%. Per-policy decisions, solve statuses, and proof sizes were stable across repetitions, with up to two raw heartbeats of within-group variation. The build and eight regressions passed. An independent checker accepted a proof from each of the three routes. The comparison is on public development cases designed to exercise these routes. [Reproduction commands](../benchmarks/README.md#bounded-root-proof-after-cancellation)

**Next experiment.** Within the same root budget, allow one checked unfolding of a transparent, nonrecursive Nat helper with an affine arithmetic body. Compare the current and extended bounded tactics on the earlier resumption and ordinary-fallback wrapper cases, fresh affine wrappers, and conditional controls. Measure whether this recovers the expensive wrapper case while keeping failed attempts cheap.

### Follow-up · One affine helper unfolding within the root proof

Compare the existing bounded root proof with one that can inline a single application of a transparent, nonrecursive `Nat → Nat` definition while reifying its successor equality. Require the helper body to normalize as affine in its own argument with helper unfolding disabled. Check the instantiated result through definitional equality when constructing the reflected proof. Keep the same 30,000-raw-heartbeat budget and both existing fallbacks. Count one application across the whole successor goal, including both sides of an equality.

The fresh development fixtures were specified before solver runs. They cover a scaling helper and guarded subtraction around a surviving self-call, a chain of two helper definitions, two separate applications of one helper, and a unary conditional with an independent simp lemma. Rerun the earlier root, cancellation, scheduling, and normalization suites with three repetitions of each variant. The prediction is a proof of the expensive ordinary-fallback case inside the root budget, with small overhead on the depth, count, and conditional controls.

The earlier ordinary-fallback and resumption wrapper cases both finished through the extended root tactic. Their root attempts consumed 20,441 and 17,175 raw heartbeats with one admitted helper each. The scaling fixture's syntax also admitted one helper. Its root proof hit the local cap, and both complete schedules left the true target open. The fixture and cap were kept as specified after the smoke run.

| Case | Helpers unfolded | Extended root result | Median total raw heartbeats, bounded root / with unfolding | Proof nodes, bounded root / with unfolding |
| --- | ---: | --- | ---: | ---: |
| Earlier ordinary fallback | 1 | Closed | 695,368 / 44,637 | 4,059 / 1,703 |
| Earlier joint resumption | 1 | Closed | 331,392 / 40,317 | 7,427 / 1,311 |
| Fresh affine stride | 1 | Budget exhausted | 4,878,931 / 4,904,373 | — |
| Fresh nested definitions | 0 | Joint fallback | 368,700 / 368,807 | 7,161 / 7,161 |
| Fresh two applications | 1 | Joint fallback | 526,866 / 527,165 | 11,629 / 11,629 |
| Fresh unary conditional | 0 | Joint fallback | 351,168 / 351,222 | 8,571 / 8,571 |

The nested body itself needs another unfolding. In the two-application case the budget is consumed on the first application, and the second declines. The conditional helper's raw body is outside the syntax accepted by the reflector. The broad fallback proved all three boundary controls, and independent Lean proofs established all four fresh targets.

Both variants proved the same 20 of 22 cases across 132 invocations. The affine stride and deliberately false targets remained open. On the 20 common solved cases, summed median tactic heartbeats fell from 5,688,809 to 4,748,368 (16.5%). Tactic time fell by 6.8%, and end-to-end process time fell by 0.5%. Total unshared proof nodes fell by 6.2%, entirely from the two wrapper cases that switched to root induction. Outcomes, routes, helper counts, and proof sizes were stable across repetitions, with up to two raw heartbeats of within-group variation. The Lean build and nine regressions passed. A separate checker accepted both wrapper proofs. This comparison uses public development cases. [Reproduction commands](../benchmarks/README.md#one-affine-helper-unfolding-in-the-root-proof)

An isolated proof of the stride successor arithmetic used 26,158 raw heartbeats, including one helper unfolding. A temporary instrumented copy of the reflector attributed 840 raw heartbeats to reification, 720 to normalization and proof construction, and 24,459 to the final definitional equality check. This diagnostic starts with the arithmetic equality and excludes the root attempt's induction setup, congruence traversal, and base proof.

**Next experiment.** Move the single helper expansion into the checked successor rewrite traversal. Construct a local equality for the helper application and carry it through congruence before reflecting the expanded goal. Keep the 30,000-heartbeat root cap, then compare the final conversion cost and check whether the affine stride proof fits while the two successful wrapper routes stay fast.

### Follow-up · Checked helper expansion before reflection

Compare reflection-time expansion with a rewrite of one helper application after rewriting its arguments. Both variants use the same test for a transparent nonrecursive unary Nat helper with an affine body. The successor traversal will carry the local equality through congruence, and reflection will see the expanded arithmetic. The root cap stays at 30,000 raw heartbeats. Keep the five public suites and theorem statements from the last comparison, with three repetitions per policy. The stride case tests whether moving conversion to the helper application saves enough work for the entire proof. The two solved wrappers test whether the extra rewrite preserves the existing gains.

The shared helper check reifies the definition in its own parameter with expansion disabled. The traversal uses reflexivity at the expanded expression with an explicit equality type from the original application to the expansion. Lean checks that equality, and the resulting proof transports the expanded successor goal. Traversal memoization is disabled for this policy so reuse of an identical subexpression cannot spend a single unfolding twice. The comparison therefore includes that traversal overhead.

Both policies proved the same 20 of 22 public development entries across 132 invocations. The true affine stride and deliberately false targets stayed open. Routes, helper counts, and proof sizes were stable within each policy, with up to four raw heartbeats of within-group variation. The Lean build and all ten regressions passed. The new regression checks that repeated identical applications respect the one-unfolding limit. A separate checker accepted both checked-rewrite wrapper proofs.

| Case | Median raw heartbeats in root attempt, reflection / rewrite | Proof nodes, reflection / rewrite |
| --- | ---: | ---: |
| Affine stride, local cap reached | 30,115 / 30,119 | — |
| Earlier ordinary fallback | 20,434 / 20,505 | 1,703 / 2,203 |
| Earlier joint resumption | 17,169 / 17,365 | 1,311 / 1,577 |
| Nested helper definitions | 3,072 / 3,102 | 7,161 / 7,161 |
| Two helper applications | 3,840 / 4,215 | 11,629 / 11,629 |
| Unary conditional | 3,085 / 3,115 | 8,571 / 8,571 |

On the 20 solved cases, summed median tactic work was 4,750,093 raw heartbeats with reflection-time expansion and 4,751,824 with checked rewriting, a 0.04% increase. Summed tactic time fell by 0.2% and process time rose by 0.7%. Checked rewriting preserved the earlier wrapper gains against bounded root induction and enlarged the two wrapper proofs relative to reflection-time expansion. The coverage and allocation results favor reflection-time expansion as the control for further work. [Reproduction commands](../benchmarks/README.md#checked-helper-expansion-before-reflection)

A separate diagnostic used temporary instrumented copies of the normalizer and tactic with a 60,000-heartbeat root cap so both stride attempts could finish. Reflection-time expansion completed the root attempt in 30,788 raw heartbeats and checked rewriting in 30,211. The final definitional equality check used 23,224 and 23,003 raw heartbeats, respectively. The conversion cost therefore remained about three quarters of the full root attempt after the helper was expanded. The wider-cap diagnostic is outside the 132-run comparison.

**Next experiment.** Test proof-producing reification for Nat literals, successor, addition, multiplication, and subtraction. Build a checked equality to the reflected expression one constructor at a time, then transport the arithmetic proof along those equalities. Compare against reflection-time helper expansion under the same 30,000-heartbeat cap, and measure whether local conversion reduces the cost on the stride case and on fresh arithmetic expressions.

### Follow-up · Constructor-wise proofs for affine reification

Keep the same affine parser, normalization rules, helper allowance, and joint fallback schedule. The candidate uses the accepted syntax tree and source expression to build a proof of their equality at each constructor. It combines the two equality proofs with the existing normalization theorem. The control checks one definitional equality between the full reflected proposition and the target. Both root attempts keep the 30,000-heartbeat cap.

Declare three fresh development cases before running the solvers. They exercise mixed direct and overloaded arithmetic constructors, a successor inside an affine helper with guarded subtraction, and a true equality involving subtraction whose truncation depends on the predecessor. Repeat both solvers three times on the fresh cases and the five suites used in the previous experiment. The stride case tests the budget hypothesis. Measure proof size and process time alongside tactic heartbeats, since constructing a proof by congruence can move work into kernel checking.

The new path follows the accepted parse and quotes it bottom-up. Reusable Lean theorems join the child equalities for successor, addition, multiplication, and subtraction. An admitted helper supplies an extra local reflexivity proof from the original application to the expanded expression. The final theorem combines those conversions with the unchanged affine soundness theorem. Lean checks the resulting term.

| Case | Root attempt heartbeats, whole expression / constructor-wise | Checked proof nodes, whole expression / constructor-wise |
| --- | ---: | ---: |
| Earlier affine stride | 30,115, cap reached / 8,407 | — / 5,103 |
| Fresh mixed constructors | 24,504 / 7,064 | 3,030 / 4,418 |
| Fresh successor inside a helper | 29,755 / 8,404 | 3,403 / 4,917 |
| Fresh predecessor-dependent truncation | 4,673 / 4,675 | 17,297 / 17,297 |

The stride case closed through root induction on all three constructor-wise runs, using 34,833 median total tactic heartbeats. The control left it open after trying the joint and ordinary fallbacks. Both solvers sent the fresh truncation control through joint fallback. Independent Lean proofs established all three new targets.

Across 150 invocations, the constructor-wise variant proved 24 of 25 entries and the control proved 23. The deliberate false target stayed open under both. On the 23 common successes, summed median root-attempt work fell from 163,424 to 65,033 raw heartbeats (60.2%). Total tactic work fell from 6,135,813 to 6,037,424 (1.6%), tactic time fell by 4.8%, and process time fell by 2.7%. Unshared proof nodes increased from 151,788 to 158,354 (4.3%). The benchmark outcomes and route choices were stable within each policy, and the largest within-group raw heartbeat spread was two. These figures describe the public development fixtures. [Reproduction commands](../benchmarks/README.md#constructor-wise-proofs-for-affine-reification)

The Lean build and all eleven regressions passed. The separate checker accepted the stride certificate and both versions of the mixed-constructor, successor-helper, and earlier ordinary-fallback wrapper certificates. Three fresh verifier processes per certificate gave median synchronous kernel declaration times of 6.27 / 5.84 ms for mixed constructors, 6.26 / 6.16 ms for the successor helper, and 4.42 / 4.17 ms for the earlier wrapper, in control / constructor-wise order. The stride certificate took 5.95 ms. In this diagnostic subset the larger proof terms had no observed increase in median declaration time.

**Next experiment.** Freeze the constructor-wise solver and compare it with the existing induction solver and a fixed Lean functional-induction baseline on a held-out set of independently selected recursive families. Measure coverage, tactic work, and verification time together. The current public suites were designed to exercise this proof path, so this transfer comparison addresses how often the gain occurs outside the development fixtures.

### Follow-up · External induction transfer on miniCodeProps

The candidate and existing Lean induction sources were frozen before selecting the external cases. Their SHA-256 digests are `cb82b048a78cf3adccfb54f89dd95ae89f2ebc33987fe5d618b8fc24498ca43b` for joint induction, `60eda911d6ef3b3b12ffbc5ab9960fd37eb99ab824701f15b52bd4846b28f77e` for affine normalization, and `fc797a30e37ba7e93c8eb0ecfb0a17b114f2cce3188ff19f47df2b8abad70ade` for ordinary induction.

Select 13 published Medley properties with custom recursive List definitions, covering seven groups of functions. Exclude library-only targets and the tree-mirror property, whose family already appears in development. Choose the IDs and function annotations before solver runs. Import only the selected upstream definitions under a fresh namespace, with neither Mathlib nor the original target-proof modules loaded. Preserve each proposition and make its theorem binders explicit. Compare `induct_auto_root_composed` with `induct_auto_split`, `induct_auto_root_unfold` as a control for constructor-wise reification, and Lean's `fun_induction` on the annotated recursive function followed by the listed definition rewrites, fixed arithmetic and List rewrites, and Omega. The functional baseline receives those explicit annotations. Run three repetitions under the same tactic budget and replay successful certificates in fresh Lean processes. [Pinned miniCodeProps statements](https://huggingface.co/datasets/elohn/miniCodeProps/blob/aa60fe5540716fb7f63a625599020b594dd8b9b4/codeprops_bench_ps.jsonl) · [Pinned source definitions](https://github.com/evanlohn/MiniCodePropsLeanSrc/blob/2ddd14beed4220727ba1c0c61709aa35e1f1cf13/LeanSrc/Definitions.lean)

The pinned source SHA-256 digests are `90665f9d3bfe3416f49f532c2963ac84b8748e4958ea789b733c6aaafbfd5385` for the published statement data and `5a03879e69c3db19511b88a50742805773b405917bea54b32f46a38868f004bb` for the upstream definitions file.

Preflight checked all statement types with automatic implicit variables disabled. The functional baseline runs the same cleanup on the original goal when functional induction cannot find a suitable call. Two style linters for tactic sequencing are disabled locally because the generated cleanup handles different numbers of goals. Successful preflight proofs failed certificate replay when Lean generated private match splitters and a sparse case eliminator in the candidate process. The exporter now inlines safe candidate-local definitions along with local theorems and uses the checked kernel environment to find declarations realized inside tactic branches. The checker, solver sources, and target statements stayed fixed. The scored comparison restarted after preflight. The certificate regressions cover a safe local proof definition, the sparse case eliminator, and an unauthorized local axiom referenced through a definition.

| Method | Cases proved | Raw tactic heartbeats on proved cases | Kernel declaration time on proved cases |
| --- | ---: | ---: | ---: |
| Lean functional induction with annotations | 8/13 | 22,559–241,519 | 0.61–29.67 ms |
| Ordinary automatic induction with secondary splitting | 1/13 | 48,627 | 1.02 ms |
| Affine root with whole-expression conversion | 1/13 | 49,729 | 1.05 ms |
| Affine root with constructor-wise conversion | 1/13 | 49,729 | 1.03 ms |

The table uses the range of per-case medians over three repetitions. All 33 successful invocations passed replay, and solve outcomes and proof sizes were stable across the 156 runs. Whole-process replay took 1.23–1.32 seconds across the per-case medians. The three project tactics proved only `mcp-35`, the identity for `dropWhile` with a constant false predicate, and exported the same proof size of 451 nodes. Functional induction proved eight different cases with the supplied annotations. The disjoint solved sets prevent a paired timing comparison against the functional baseline. The four cases left open across all methods were insertion-sort length and counts and the two zip properties.

The joint-induction eligibility check found zero component members on every List goal. Both affine variants always skipped the root proof, so the comparison measures their fallback behavior on these families. Relative to ordinary induction, the added scheduling work ranged from 1,102 to 1,147 raw heartbeats per case. The public List slice provides no observation of the constructor-wise conversion on an eligible held-out theorem. The Lean build and all twelve regression tests passed. Raw results are in `results/phase4-external-induction.jsonl`. [Reproduction commands](../benchmarks/README.md#external-induction-validation-on-minicodeprops)

**Next experiment.** Select an independently authored, proof-free holdout that includes mutually recursive unary Nat families passing the frozen eligibility check. Include cases with and without cancellation and retain the List slice as a fallback control. Fix the family selection before solver runs, then compare the same four methods on coverage, root-attempt work, and certificate replay. This tests whether the gains on eligible development fixtures carry over to new families.

### Follow-up · Unary Nat transfer and cancellation controls

Keep the three project solver source digests from the List comparison and use the same annotated functional-induction baseline. Screen for a target of the form `f n = rhs`, with a two- to four-member cycle of direct predecessor calls between unary `Nat → Nat` definitions. The frozen gate also requires the right side to be independent of the component. The 560 SMT-LIB files in the pinned TIP repository have no mutual declaration with two unary natural-number functions, so they supply no direct match. Lean's v4.36.0 elaboration tests supply a structural pair that swaps states and returns zero. Use its original transition clauses and derive the two zero-invariant goals. Encode the Isabelle Functions tutorial's parity pair and its two modulo-2 goals numerically to meet the result type. The parity translation uses 0 and 1 for the Boolean values. [Pinned TIP corpus](https://github.com/tip-org/benchmarks/tree/bace5b2f0e45d526ec82ce5de6b25fe024984161/benchmarks) · [Lean realization test](https://github.com/leanprover/lean4/blob/v4.36.0/tests/elab/realizations_enabled_before.lean) · [Isabelle Functions tutorial, §5](https://isabelle.in.tum.de/dist/Isabelle2025-2/doc/functions.pdf#page=7)

Use the published TIP doubling theorem with its original recursion as a nonmutual control. Retain its mathematical target in three constructed implementations. In the first, two equivalent states alternate and leave the companion call live. In the other two, a companion records the previous result modulo three and its contribution to the root is subtracted from itself. One cancellation case keeps the original successor computation. The other inserts and removes an equal Nat amount, using `2 * n` and `n + n` in different positions. The last two cases are controlled tests of the affine root proof on a published mathematical target. Their recurrences were constructed to exercise cancellation. [TIP prod/prop_01.smt2](https://github.com/tip-org/benchmarks/blob/bace5b2f0e45d526ec82ce5de6b25fe024984161/benchmarks/prod/prop_01.smt2)

Freeze the eight statements, imported definitions, and function and rewrite annotations before solver runs. Expect both scheduled variants to find two component members on seven cases and to attempt the root proof on the two cancellation cases after the joint attempt stalls. Compare root-attempt and total work on common successes and record the route, coverage, and separate kernel replay for every repetition. Reuse the prior List data as out-of-scope controls. The comparison is public and contains three mathematical families. The four doubling implementations share one theorem and are treated as correlated.

All statements elaborated with automatic implicit variables disabled. The frozen manifest SHA-256 is `0e6e333c80cd3ace3ca209cbc1e7a3d8d4593c3b594f62575de355c61c357644` and the definitions digest is `fe9cf4380bf403779edac8fb6707c900c86e9ed044711e56e03873f5503cb979`.

The first repetition showed the original residue companion produces 0, 0, and 2 at the three sampled inputs. The scheduler requires an affine companion fit before preparing the joint proof and tests cancellation only after the joint successor proof stalls. This defeats the predicted route on both original cancellation cases. Keep the initial eight-case comparison intact. In a separate diagnosis, use the same two root updates and a companion defined by `(root n + 2) % 5` at successor inputs. With doubling, this gives 0, 2, and 4 at the sampled inputs and 1 at input 3, where the affine prediction is 6. The prediction for this deliberately constructed pair is that the fit succeeds, the joint step stalls, and the root attempt runs. Keep the same four methods, budgets, repetition count, and verifier. The diagnostic cases share the original TIP theorem.

The frozen diagnostic manifest digest is `948f89ffe471184bde2e67f73843546cb844269bc81737be7ae0f410e496da49` and its definitions digest is `afb2bb72da3ec84f490dad04491c90cf6f92ad4a9cb2a9b51bf294c267fed378`.

The original eight cases gave coverage of 1/8 for functional induction, 2/8 for ordinary automatic induction, and 5/8 for each scheduled variant. The gate admitted seven cases as predicted. Both scheduled variants closed the two zero invariants and alternating doubling by joint induction. Ordinary fallback closed the simple residue case. Both parity targets and the reassociated residue target remained open. All methods proved the original TIP theorem. The root attempt was unreached throughout this comparison, including on both residue cases, where the initial companion fit rejected the samples. A separate tactic check confirmed that the single-function `fun_induction` invocation has no applicable rule on the zero and parity mutual definitions. The functional baseline therefore falls back to simplification and Omega on those goals. Its coverage is specific to that baseline invocation.

Both delayed-companion targets reached and closed the root attempt in every run of each affine variant. Ordinary induction closed the simpler target and functional induction left both open.

| Delayed-companion case | Raw root heartbeats, whole expression / constructor-wise | Total raw tactic heartbeats | Replayed proof nodes | Kernel declaration time |
| --- | ---: | ---: | ---: | ---: |
| Original successor expression | 11,582 / 4,716 | 44,073 / 37,207 | 1,095 / 1,359 | 3.32 / 2.79 ms |
| Reassociated affine expression | 16,692 / 5,830 | 57,020 / 46,158 | 2,343 / 3,131 | 4.79 / 4.23 ms |

The two cases are different implementations of the same published doubling target. Summed median root work fell by 62.7%, and total tactic work fell by 17.5%. Exported proof sizes grew by 30.6% in total. Median kernel declaration times remained below five milliseconds for both variants, and candidate wall time was about 1.3 seconds per run. All 54 successful invocations across the 120 new runs passed separate certificate replay. Outcomes, proof sizes, and schedule choices were stable within each method. Separate Lean proofs established the zero invariants, parity targets, and equivalence of each doubling implementation to the source recurrence. A ground Lean check confirmed the delayed residue sample values. These proofs were outside the benchmark imports. The Lean build and all 12 regression tests passed. The previous List data still provide a control for a workload in which the gate never admits a goal. [Reproduction commands](../benchmarks/README.md#unary-nat-transfer-and-cancellation-controls)

**Next experiment.** Run the bounded root attempt before affine companion fitting when the existing scan detects syntactic cancellation of every companion occurrence. Preserve the current joint and ordinary fallbacks. Compare the reordered schedule with the frozen one on the early and delayed residue cases, zero and alternating controls, and a fresh cancellation family whose companion fails the sample fit. Include an explicit mutual-induction baseline that uses a simultaneous induction rule and state how it obtains the companion propositions.

### Follow-up · Check cancellation before companion fitting

Compare `induct_auto_root_early` with `induct_auto_root_composed` on the eight frozen Nat targets, the two delayed-companion diagnostics, and a fresh three-member cycle. The new schedule runs the existing syntactic cancellation scan after the joint eligibility check. If every companion cancels, it tries the same constructor-wise root proof with the same 30,000-raw-heartbeat cap. On a miss it restores the original goal state before entering the joint and ordinary fallbacks. It makes one root attempt per goal. The earlier schedule still waits for a stalled joint successor proof. Both policies run from the same build and share the scan implementation.

The fresh target is the affine invariant `advance n = 5 + 3 * n`. Two distinct residue states form a cycle with the root and both cancel in its successor update. Their first three predicted sample values are 1, 1, 2 and 0, 1, 0, respectively. Freeze this definition and target before running solvers. Predict that early cancellation recovers the previously open reassociated doubling case and the fresh three-state case, and avoids companion conjecture and successor work on all successful root proofs. On zero, parity, and alternating cases the scan should find live calls and leave subsequent proof stages intact.

The new baseline applies Lean's generated `.mutual_induct` theorem, then uses the same fixed simplification and Omega cleanup as the functional baseline. A separate annotation file supplies the propositions for both parity and zero states and the common doubling invariant for the alternating states. For the cancellation cases it gives the root target as its motive and `True` for each discarded companion. These are explicit human-supplied hints. The nonmutual original doubling case keeps the previous functional baseline. Each comparison uses three repetitions and separate certificate replay. Keep the prior Nat definitions and statements unchanged. [Lean's functional induction implementation](https://lean-lang.org/doc/api/Lean/Meta/Tactic/FunInd.html)

The fresh fixture SHA-256 is `e35daeb9c80f32005f456a9f8c3ebdc54b7fe52dc0a1fdf947523898ff35ec4e` and its manifest SHA-256 is `66e7913eea77de5bec52009f1664e3130f59a9bc040bb096a4125b32ea3e1650`. The separate motive annotations digest is `a0e041673f115f4bfe95d16e180389c8cc37c21287e48a72861f6edaff600521`.

Early cancellation proved 9 of 11 cases, the late schedule proved 7, and the simultaneous-induction baseline with supplied motives proved all 11. The two new automatic successes were the reassociated doubling goal and the separately constructed three-state invariant. A separate Lean check established the fresh invariant and both triples of sample values. Both automatic schedules left the two periodic parity targets open.

| Cancellation target | Late schedule | Early schedule | Annotated simultaneous induction |
| --- | ---: | ---: | ---: |
| Original residue | 150,291 | 11,530 | 191,457 |
| Reassociated residue | Open | 13,496 | 655,142 |
| Delayed residue | 37,221 | 11,585 | 191,507 |
| Delayed reassociated residue | 46,172 | 13,554 | 655,188 |
| Fresh three-state invariant | Open | 16,147 | 617,968 |

The table reports median total tactic work in raw heartbeats. All five early successes bypassed companion fitting and joint branch work. On the two delayed targets, early root attempts themselves grew from 4,716 to 7,232 and from 5,830 to 8,933 raw heartbeats. Total tactic work on those targets still fell by 68.9% and 70.6% because earlier joint stages were skipped. The replayed proof sizes matched for both delayed targets. On the seven common automatic successes, summed median tactic work fell from 475,900 to 279,727 raw heartbeats (41.2%). The scan added 268–289 raw heartbeats on the three goals still solved by joint induction. The original nonmutual doubling control had the same median work under both schedules. Comparing the late policy with the archived run gave identical solve routes and proof sizes. Its median work differed by 14 raw heartbeats on each delayed case after sharing the scan implementation.

All 81 successful invocations across the 99 runs passed separate Lean replay. The solved sets, routes, and exported proof sizes were stable across repetitions. The annotated baseline's two parity certificates each had 1,164,455 replayed nodes. Synchronous kernel declaration checks took median times of 1.67 and 1.73 seconds. The odd parity certificate occupied 35.9 MB in an unscored preflight. Public replay exercises the checker directly and permits that size. The separate protected-submission reader caps certificates at 8 MiB. The cases are public and several cancellation cases are correlated encodings of the same doubling theorem. [Reproduction commands](../benchmarks/README.md#check-cancellation-before-companion-fitting)

The Lean build and all 13 regression tests passed. The new regression checks that an early success leaves sibling goals intact, that misses restore the goal before joint or ordinary fallback, and that a live companion skips the root attempt.

**Next experiment.** Infer periodic companion motives for live recursion when the target contains a small literal modulus. Fit a value for each residue class, then ask Lean to prove the joint invariant for all inputs. Compare with both current schedules and the annotated baseline on the parity pair and fresh period-three and period-four controls. Measure whether the new search can recover parity automatically and whether explicit residue cases reduce the exported proof and replay cost.

### Follow-up · Periodic companion invariants

The periodic schedule keeps the early cancellation attempt. On a live recursive component it looks for a direct occurrence of the induction variable modulo a literal from 2 through 8 in the target's right side. It proposes that modulus as the period, samples two cycles of the root and each companion, and checks the root samples against the target. It builds a table of one Nat value per residue for each companion, then proves the target and the table equations together by Nat induction. The successor proof rewrites the recursive calls using the equation lemmas and the induction hypothesis. For each possible predecessor residue it rewrites the old and new remainders and checks the resulting equalities by definitional equality. The split uses `Nat.mod_lt` to cover every input. Numeric samples guide conjecture selection. The induction proof validates the conjecture beyond the observed inputs. Limit the new attempt to 200,000 raw heartbeats and restore the original goal before the existing joint and ordinary fallbacks when it fails.

Freeze the eight existing public Nat targets and five new cases before the comparison. The fresh period-three clock rotates three states. The period-four dial and its complement use truncated subtraction and modulo in their transitions. The deliberate false control follows a periodic pattern throughout the samples and diverges later. Expect the periodic tactic to recover the two parity goals and prove the four fresh true goals without supplied motives. Expect the false control to pass sampling and fail proof construction. Compare early and late cancellation, the periodic schedule, and the annotated Lean simultaneous-induction baseline at three repetitions each. Record whole tactic work, the periodic stage, certificate nodes and bytes, and separate Lean replay. The fresh definitions and manifest digests are `313d51a145d9dcfc37689c62e9c035c60a0907ca525fd64d8cc57894787a8da7` and `1d1d68a30f04e2c05b0b319a428f87a84027717a378f9f630daf9ce7e68e95f5`.

The periodic schedule proved 12 of 13 statements, early cancellation proved 6, late cancellation proved 5, and annotated simultaneous induction proved 10. The added route closed both parity cases and all four fresh true goals. The six common successes with early cancellation kept their routes and certificates, with 73–264 additional raw heartbeats per case. The fixed annotated baseline left both period-four goals open. An unscored check added explicit introduction of the branch hypotheses and obtained the same two residual modulo and subtraction equations. This identifies a gap in the baseline's arithmetic cleanup.

| Goal | Raw tactic heartbeats, annotated / periodic | Certificate bytes, annotated / periodic | Kernel declaration time, annotated / periodic |
| --- | ---: | ---: | ---: |
| Even indicator | 1,182,202 / 40,599 | 35,860,728 / 250,973 | 1,473.58 / 6.57 ms |
| Odd indicator | 1,183,343 / 37,934 | 35,860,729 / 189,214 | 1,527.00 / 5.69 ms |
| Clock | 350,492 / 79,458 | 364,212 / 617,413 | 10.12 / 16.86 ms |
| Next phase | 349,602 / 86,156 | 369,441 / 853,402 | 9.88 / 21.49 ms |
| Dial | Open / 80,841 | — / 748,728 | — / 19.01 ms |
| Mirror dial | Open / 84,640 | — / 919,968 | — / 25.15 ms |

Values are per-case medians over three repetitions. On parity, the periodic solver used about 3% of the annotated baseline's tactic work and under 1% of its certificate bytes. Whole-process replay fell from about 5.6 seconds to 1.25 seconds. On the two clock goals the new route used about one quarter as much tactic work and produced certificates 1.7 and 2.3 times the annotated baseline sizes. The per-residue proof can increase certificate size even when it simplifies proof search.

The negative control passed the two-cycle sample fit at modulus three and the induction attempt failed in 50,173 raw heartbeats. Separate ground Lean checks confirmed all sample values and established the mismatch at input 9. An unscored syntax test left the equivalent target with `(n + 1) % 3` open and closed it after a checked rewrite to `(n % 3 + 1) % 3`. The gate currently needs a direct remainder of the induction variable. All 99 successful invocations across 156 runs passed independent Lean replay. Coverage, routes, and serialized certificate sizes were stable across repetitions. The new clock and dial families are constructed public tests. [Reproduction commands](../benchmarks/README.md#periodic-companion-invariants)

The Lean build and all 14 regression tests passed. The added test exercises both remainder syntaxes, verifies that the periodic tactic leaves sibling goals intact, and checks fallback and rejection of the false target.

**Next experiment.** Reify a successor update as a function of the current residue and the companion values. Check the finite transition table with a reusable Lean theorem and apply the shared successor rewrite once. Compare this proof construction with the current per-residue version on parity, clock, dial, and late divergence, with a fresh larger cycle to test scaling. Measure whether it keeps the coverage and shrinks the clock certificates.

### Follow-up · A shared proof for residue transitions

Keep the periodic modulus search, sampling, joint invariant, base proof, and 200,000-raw-heartbeat attempt budget. Use the existing rewrite by the successor equations and induction hypothesis. Abstract the current and successor remainders from the remaining conjunction of Nat equalities. The resulting expression is a function of the two residues. Its Boolean checker evaluates each row at `r` and `(r + 1) % m` and checks all equalities by computation. A reusable Lean theorem converts a successful check to the original successor proposition using `Nat.mod_lt` and `Nat.mod_add_mod`. The tactic checks that the theorem's conclusion matches the goal. Goals whose abstracted equations still contain local dependencies use the per-residue proof within the same attempt budget. This follows the standard proof-by-reflection pattern of computing a Boolean and applying its soundness theorem. [Gonthier and Mahboubi, An introduction to small scale reflection in Coq](https://jfr.unibo.it/article/view/1979)

Compare `induct_auto_periodic_table` and `induct_auto_periodic` on the 13 frozen cases from the preceding experiment and two fresh targets from a three-member period-eight cycle. The new functions track residues shifted by 0, 2, and 5. Their successor equations rotate through the other states and use explicit modular arithmetic. Hold the fixtures fixed through three repetitions per method. Predict that the shared proof preserves the six previous periodic successes, reduces the clock certificates, and leaves the late-divergence target open. The larger cycle tests the current upper period bound under the same budget. Record how often the shared proof is used, tactic work, serialized certificate size, and separate Lean replay. The new definitions and manifest SHA-256 digests are `adae0422322f3b8deb03f6d53843380cbe57f2471d6f5a95bf3b5c0ba74b7ebf` and `becfc0229759c33b85abd03c420a5f3e5f8b1af7c2b729f6d99d9f822b64b20f`.

The shared proof schedule proved 14 of 15 statements. The per-residue schedule proved 12. Both new period-eight targets passed sampling under both policies. The per-residue proof hit its local cap. The shared proof completed the full periodic attempts in 189,839 and 195,233 raw heartbeats. A separate Lean induction proof established all three period-eight invariants outside the benchmark imports.

| Goal | Serialized bytes, per-residue / shared | Raw tactic heartbeats, per-residue / shared | Kernel declaration time, per-residue / shared |
| --- | ---: | ---: | ---: |
| Even indicator | 250,973 / 79,437 | 40,614 / 40,327 | 6.82 / 3.54 ms |
| Odd indicator | 189,214 / 62,922 | 37,949 / 38,868 | 5.10 / 3.40 ms |
| Clock | 617,413 / 151,173 | 79,473 / 70,629 | 17.55 / 7.35 ms |
| Next phase | 853,402 / 187,386 | 86,171 / 72,568 | 21.93 / 7.40 ms |
| Dial | 748,728 / 117,130 | 80,856 / 71,042 | 17.94 / 5.92 ms |
| Mirror dial | 919,968 / 145,380 | 84,655 / 70,987 | 24.51 / 6.59 ms |
| Turn, period eight | — / 366,740 | Open / 195,430 | — / 18.45 ms |
| Far phase, period eight | — / 408,762 | Open / 200,932 | — / 19.09 ms |

The table uses per-case medians across three repetitions. The six matched periodic proofs used 67–84% fewer bytes and took 11.1% fewer raw tactic heartbeats in total. The odd indicator cost 2.4% more tactic work. It still checked faster and produced a smaller certificate. Both shared clock certificates were also smaller than the recorded annotated Lean certificates of 364,212 and 369,441 bytes. The six nonperiodic controls returned the same certificates and cost 63 additional raw heartbeats each.

The late-divergence control again passed sampling. Its successor expression depends on the absolute predecessor, so it used the per-residue fallback and remained open. Every one of the 78 successful invocations across 90 runs passed independent Lean replay. Outcomes, proof routes, and serialized sizes were stable in all three repetitions. The larger period-eight tests are two targets from the same constructed family. [Reproduction commands](../benchmarks/README.md#shared-residue-transition-proof)

The Lean build and all 15 regression tests passed. The new test checks the shared proof on periods three and four, preserves a sibling goal, checks the Boolean result for a table with a wrong final row, and leaves the late-divergence target open.

An unscored timing probe instrumented temporary tactic copies. The period-eight attempts spent 60,982 and 61,327 raw heartbeats sampling. The Boolean checks took 101,691 and 106,241, about 55% of the total periodic work. Converting the shared theorem's conclusion to the original goal took about 5,000 each. On the period-three clock, the Boolean check used 26,913 of 64,907 raw heartbeats.

**Next experiment.** Factor the Boolean checker so it computes each residue's vector of companion values once and reuses those values in the current and next states. Keep the kernel-checked correspondence with the original equalities. Compare the factored checker with the current one under the same budgets, especially on the period-eight cycle, and measure Boolean-check work, certificate size, and replay time.

### Follow-up · Reuse companion values across transitions

Compare `induct_auto_periodic_packed` and `induct_auto_periodic_table` on the same 15 public cases at three repetitions each. Both methods use the same target, sampling, companion equations, successor rewrite, and 200,000-raw-heartbeat attempt budget. The packed proof transposes the companion tables into literal state vectors. It replaces the original table lookups in the successor row function with projections from the current and next vectors. The Boolean checker walks adjacent vectors and closes the cycle from the last vector to the first. Lean separately checks that the literal vectors equal the transpose of the original tables, and that the checked transition theorem concludes the original successor goal.

Predict smaller Boolean-check work, particularly at period eight. The alignment computation and additional certificate data could offset that benefit. Measure both checks separately, along with total tactic work, coverage, certificate bytes, and replay time. A row that still depends on the absolute predecessor uses the existing per-residue fallback. The late-divergence statement should remain open.

In preflight, the separate alignment checks cost 22,488 raw heartbeats on next phase and 82,622 on the far period-eight phase. Both attempts reached the cap even though the Boolean checks fell from 27,858 to 11,454 and from 106,249 to 32,580, respectively. The scored candidate uses the packed vectors directly in its conjectured companion equations. It checks the vector count against the modulus and checks the base and successor equalities for those equations. This removes the transposition proof and changes the auxiliary representation. The root theorem statement and sampling procedure stay fixed.

Both solvers proved the same 14 of 15 cases. The eight periodic successes used the new packed proof on every repetition. The six nonperiodic controls kept their proof routes, certificate sizes, and median tactic work. Both versions tried the per-residue fallback on the late-divergence control and left it open. All 84 successful invocations across 90 runs passed independent Lean replay. Coverage, routes, and proof sizes were stable across repetitions.

| Work or size | Shared table | Packed values | Change |
| --- | ---: | ---: | ---: |
| Boolean check, raw heartbeats | 334,987 | 127,071 | −62.1% |
| Vector-count check, raw heartbeats | — | 29,506 | — |
| Total tactic work, raw heartbeats | 761,997 | 593,067 | −22.2% |
| Serialized certificates, bytes | 1,518,930 | 2,712,588 | +78.6% |
| Kernel declaration checks | 70.57 ms | 79.02 ms | +12.0% |
| Whole-process replay | 10.22 s | 10.17 s | −0.4% |

The table sums per-case medians on the eight periodic successes. The two period-eight cases went from 195,582 and 201,084 raw tactic heartbeats to 132,029 and 137,509. Their certificates grew from 366,740 and 408,762 bytes to 732,207 and 774,229 bytes. All eight packed periodic certificates passed the axiom audit with only `propext`. Timing differences in whole-process replay were small relative to Lean startup. [Reproduction commands](../benchmarks/README.md#reuse-companion-values-across-transitions)

An unscored export of the far period-eight proof contained 64 exact copies of its 9,046-byte serialized state list, accounting for about 75% of the certificate. The CLI exposes the packed method as an explicit solver choice. Its default still uses the shared-table method.

The Lean build and all 17 regression tests passed. The expanded transition regression exercises the packed checker on correct and incorrect wraparound edges, tests both solvers on the false control, and verifies a packed period-eight proof. An end-to-end CLI run with the packed solver also saved a verified period-eight certificate.

**Next experiment.** Bind the packed state list once with a Lean `let` in the generated proof and retain the binder through export. Compare this with the current packed encoding on the full suite. Check that it preserves the Boolean-check savings, reduces serialized copies, and keeps kernel replay within the same bounds.

### Follow-up · A single binding for the packed state list

Compare `induct_auto_periodic_packed_let` with `induct_auto_periodic_packed` on the same 15 public cases at three repetitions each. Both build the same invariant and run the same size and transition checks. The new variant instantiates the finished proof's metavariables, substitutes one local variable for occurrences of the literal state list, and binds it to that list with a Lean `let`. The transformation runs inside the same 200,000-raw-heartbeat periodic budget. The existing JSON serializer retains the binder, and the independent checker verifies the resulting proof against the original theorem. Predict smaller certificates with little extra tactic work. This experiment changes the proof representation after transition checking. [Reproduction commands](../benchmarks/README.md#share-the-packed-state-list-in-the-proof)

Both variants proved the same 14 of 15 targets. All 84 successes across 90 runs passed independent replay. Both variants exhausted their tactics on the deliberately false late-divergence target, and the six nonperiodic successes kept their proof routes, certificate sizes, and median tactic work. Outcomes, routes, and certificate sizes were stable across repetitions.

| Work or size | Original packed proof | Let-bound packed proof | Change |
| --- | ---: | ---: | ---: |
| Boolean check, raw heartbeats | 127,071 | 127,071 | 0% |
| Vector-count check, raw heartbeats | 29,506 | 29,506 | 0% |
| Total tactic work, raw heartbeats | 593,067 | 596,910 | +0.65% |
| Serialized certificates, bytes | 2,712,588 | 884,308 | −67.4% |
| Kernel declaration checks | 79.77 ms | 42.58 ms | −46.6% |
| Whole-process replay | 10.15 s | 10.01 s | −1.4% |

The table sums per-case medians on the eight periodic successes. The binder added 364–638 median raw heartbeats on each. The period-eight turn certificate shrank from 732,207 to 163,204 bytes, and the far-phase certificate shrank from 774,229 to 205,226 bytes. All eight retained the same axiom audit results. The whole-process replay difference was small compared with Lean startup time. Coverage and performance here describe the same constructed public suites used in the preceding comparison.

A separate `atp.py` run on the far-phase target confirmed exactly one serialized copy of the state list, down from 64. The let-bound method is available through `--solver induct-auto-periodic-packed-let`. The CLI default remains the shared-table solver. The Lean build and all 19 tests passed, including the regression for exporting the binder, preserving a sibling goal, and leaving the false target open.

**Next experiment.** Reuse the preceding state vector when sampling mutually recursive functions. Evaluate each successor equation against the already sampled values, with direct reduction as a fallback for unsupported equations. Compare sampling work and total tactic work against the let-bound packed solver on the same suites and fresh recursive controls. Keep independent Lean replay and check that the late-divergence case still fails proof construction after passing sampling.

### Follow-up · Forward sampling of mutual recursion

Compare `induct_auto_periodic_packed_forward` with `induct_auto_periodic_packed_let` on the previous 15 public targets and two fresh controls, at three repetitions each. Prepare one successor expression per member by abstracting direct predecessor calls. Evaluate the zero row by direct reduction. For each later row, instantiate the prepared expressions with the predecessor index and the complete previous vector, then evaluate the instantiated bodies. A missing equation, a remaining reference to a member, or an expression that fails to reduce sends that cell to the existing direct evaluator. Compare the same two cycles of values with the conjectured period and the root target. Sampling can guide the conjecture. Base and successor proofs validate it for every input within the same 200,000-raw-heartbeat attempt budget.

The new tests are a period-five rotor whose update combines three live companions and a period-three function whose companion has a syntactically unsupported recursive call in an unreachable branch. Freeze the two fixtures before the solver comparison. Separate Lean induction proofs establish both targets outside the benchmark imports. Predict lower sampling work for the rotor and larger cycles, measurable per-cell fallback for the guarded call, and continued failure to prove the false late-divergence target. The fixture and manifest SHA-256 digests are `140f8293a96ba65cfb9768980f47ac684e49aefdd445ef57cad9a0154fec930c` and `2974ae024b502a2e205dbda5d6c5a52d10f4835efb6c82da68194b30c08f7a40`. [Reproduction commands](../benchmarks/README.md#sample-mutual-recursion-in-one-forward-pass)

Both solvers proved the same 15 of 17 targets, and all 90 successful runs passed independent replay. Both open targets passed sampling and failed during the proof attempt. The false late-divergence case reached the per-residue fallback. The guarded period-three case used five forward cells and five per-cell reductions after initialization. An isolated check reproduced the latter attempt's initial obstacle. Reflexivity could not close `fallbackRoot 0 = 0`, although the registered zero equation proves it directly. The successor equation also contains a syntactically non-predecessor call in the branch guarded by `n < n`.

| Measure | Direct sampling | Forward sampling | Change |
| --- | ---: | ---: | ---: |
| Sampling, raw heartbeats | 265,890 | 42,172 | −84.1% |
| Total tactic work, raw heartbeats | 725,907 | 501,351 | −30.9% |
| Serialized certificates, bytes | 1,152,006 | 1,152,006 | 0% |
| Search process wall time | 11.97 s | 12.10 s | +1.1% |
| Independent replay wall time | 11.02 s | 11.05 s | +0.2% |

Values are sums of per-case medians over the nine periodic successes across the 102-run comparison. The rotor's sampling fell from 54,184 to 6,627 raw heartbeats, with 36 successor cells and no per-cell fallback. The two period-eight goals together fell from 122,264 to 12,620 sampling heartbeats. Each individual successful certificate kept its size. The measured wall times include Lean process startup and show no corresponding speedup on these short public cases. The Lean build and all 19 tests passed. An end-to-end CLI run with `--solver induct-auto-periodic-packed-forward` saved a verified rotor proof. The solver remains opt-in.

**Next experiment.** Try the registered zero equations when a periodic base case fails by reflexivity. Then test whether checked simplification of successor guards can remove unreachable recursive calls before the predecessor check. Measure each change separately on the guarded period-three case and fresh controls with both dead and live non-predecessor calls.

### Follow-up · Zero equations and checked successor guards

Compare the forward sampler's existing proof, the same proof with registered zero equations as a base-case fallback, and the zero-equation variant with checked guard simplification. The second and third variants first try the existing reflexivity proof. On a miss they simplify using only the mutual component's registered equations at zero. The third variant simplifies a successor equation's right-hand side only when the existing predecessor check finds an unsupported recursive argument. The simplification uses a fixed set of reflexivity and irreflexivity lemmas for Nat order and the corresponding conditional reductions. Compose the simplifier's equality with the registered equation, then repeat the predecessor check. The sampling, packed proof, and periodic attempt budget stay fixed.

Target the two prior sampling cases and three frozen period-four fixtures. One fresh target needs only zero equations. The next adds an unreachable recursive call guarded by `Nat.succ n ≤ n`. The last has a live call on `n - 2` at predecessor 12 and diverges after the sample window. Predict that the zero-equation fallback proves the first fresh target, checked guard simplification recovers the second and the prior period-three target, and the live guard continues to block proof construction. Separate Lean proofs establish both new true targets and the counterexample `liveRoot 14 = 1` where the proposed remainder is 2. The fixture and manifest SHA-256 digests are `3356a5e7a544b7096e1517d903eb592f3b8f95f124be50bef9f5b6120eae47c3` and `14202c8deef266bdd2467a6dd45dd5fba6daf4fcab5cc8b43ab3900f8beff763`.

| Target | Forward baseline | Zero equations | Zero equations and guards |
| --- | --- | --- | --- |
| Four-state rotor | Proved (73,706) | Proved (73,751) | Proved (73,751) |
| Well-founded base | Base miss (12,544) | Proved (51,145) | Proved (51,145) |
| Earlier dead guard, period three | Base miss (30,201) | Successor miss (41,249) | Proved (73,959) |
| Fresh dead guard, period four | Base miss (42,790) | Successor miss (54,204) | Proved (91,588) |
| Live guard, period four | Base miss (42,973) | Successor miss (54,401) | Successor miss (61,848) |

Parenthesized values are median raw heartbeats in the periodic attempt. The focused comparison used three repetitions per method, and each method reached the same stage on every repetition. The zero-only variant isolated the need for guard simplification on both dead-guard cases. All three variants fit the samples for the live guard. The combined variant proved its base with the zero equations, then declined the remaining non-predecessor call. Its guard attempt added 7,447 raw heartbeats to the periodic miss compared with zero equations alone.

In one repetition per method on the 15 earlier regression cases, the baseline and combined variants proved the same 14 statements with the same proof routes and certificate sizes. The deliberately false late-divergence target remained open. Summed tactic work on the 14 successes was 693,900 raw heartbeats for the baseline and 694,215 with both changes, an increase of 0.045%. Across both comparisons the baseline proved 15 of 20 distinct statements, and the combined method proved 18. All 49 successful invocations across 75 runs passed independent Lean replay.

The Lean build and all 20 regression tests passed. An end-to-end run with `atp.py --solver induct-auto-periodic-guards` saved a verified proof of the earlier guarded period-three theorem. The new methods are opt-in. [Reproduction commands](../benchmarks/README.md#prove-base-cases-with-zero-equations-and-simplify-successor-guards)

**Next experiment.** Extend the induction invariant with a short history of companion values so it can justify live recursive calls on fixed earlier arguments. Start with one extra predecessor and an explicit proof of the initial rows. Compare coverage on fresh true lagged recurrences while retaining both false controls.

### Follow-up · Two-row induction for live lagged calls

Keep the packed companion equations and finite-period conjecture. For a component with a live call on the predecessor's predecessor, prove the whole bundle at 0 and 1 using the registered equations. In the step use the bundles at `n` and `n + 1` to prove the bundle at `n + 2`. Rewrite both rows with their induction hypotheses, then check one goal per residue of `n`, carrying the remainder equations through both successors. A Lean theorem derives this induction principle from `Nat.rec`. Calls with larger lags or with arguments outside the two rows still fail the predecessor check. The ordinary guarded periodic route handles the cases where no one-row lag survives guard simplification.

Freeze three fixtures before testing. The first true target's companion reads an older root value, and the second true target reads an older value of itself. The negative target uses a lagged call and follows the two sample cycles, then disagrees at input 10. Separate Lean proofs established the two positive bundle invariants and `lateRoot 10 = 0`, where the proposed remainder is 1. The fixture and manifest digests are `3bdba2413bb2f8643c3dcf99ed4e799f3ce2c79dc0e549fd6460a25ed3d897ba` and `60f7deab53122f2375b25cee533e5c627eb03596215d0612b4110aa9da785383`.

In preflight, independent replay rejected the new proof when the two-row induction theorem lived in the solver module, which the benchmark checker does not import. Moving the lemma to the existing residue proof-support module resolved replay without altering the checker. With the original sampler, the period-three companion case replayed successfully. The period-four self-lag case spent the entire periodic budget in direct evaluation. The scored variant extends forward sampling to reuse the same two rows, with the base row used twice when computing input one to match truncated Nat subtraction. It retains direct reduction for unsupported equations and the same 200,000-raw-heartbeat budget.

| Fresh target | One-row guarded solver | Two-row solver | Two-row periodic work | Two-row certificate bytes |
| --- | --- | --- | ---: | ---: |
| Period-three companion lag | Successor miss | Proved | 113,456 | 1,020,790 |
| Period-four self lag | Sampling budget exhausted | Proved | 133,421 | 1,481,444 |
| Period-three late divergence | Successor miss | Residue proof miss | 108,642 | — |

The focused comparison used three repetitions per method. Work values are median raw heartbeats in the periodic attempt. The sampler evaluated all 10, 14, and 10 successor cells from the previous two rows on the three respective targets. On the self-lag case, sampling fell from about 200,000 raw heartbeats at the one-row cap to 22,012. The negative target passed the sample fit and successor rewriting, then left an open residue obligation. The current proof duplicates successor arithmetic across the residue cases, yielding roughly 1–1.5 MB certificates for the new successes. [Reproduction commands](../benchmarks/README.md#two-row-induction-for-live-lagged-calls)

One run per method on each of the 20 earlier cases preserved all 18 successes, with the same routes and certificate sizes. The two earlier false controls stayed open. Summed tactic work on the retained proofs increased from 1,007,410 to 1,028,494 raw heartbeats (2.1%). The largest increases occurred on the earlier dead-guard cases, where testing whether a lag survives simplification adds work before the guarded solver uses the one-row proof. Counting distinct targets across both comparisons, the two-row solver proved 20 of 23 and the guarded baseline proved 18. All 42 successful invocations across 58 runs passed independent replay. The Lean build and 21 tests passed, and the opt-in solver exported and replayed the period-four proof via `atp.py`.

**Next experiment.** Check successive triples of residues in one reflected transition proof. Compare its certificate size and tactic work with the per-residue two-row proof, and test a fresh period-eight lagged recurrence under the same budget.

### Follow-up · A shared proof for lagged residue transitions

Compare the two-row solver with a variant that abstracts its rewritten induction step over three residues and their packed companion values. The Boolean checker scans the list of packed states with a three-element window and appends the first two states to include the wraparound cases. A Lean theorem connects each checked row to the original proposition using the successor-remainder equality and the wrapped state lookups. The tactic checks that its conclusion matches the rewritten goal. If the abstracted row still depends on the absolute predecessor, use the existing per-residue proof. Both policies use the same samples, initial rows, invariant, and 200,000-raw-heartbeat attempt budget.

Use three repetitions on the three previous lagged cases and two targets from a fresh period-eight family. Its three functions track shifts 0, 2, and 5. The third function uses both the current and older value of the first function. Keep the two fresh propositions fixed and verify all three invariants in a separate Lean file. The negative lagged case should continue to fit the samples and fail during proof construction. Predict smaller certificates on the prior successes, and test whether the two new targets fit the same work budget. Run one repetition on each of the 20 earlier public cases to check coverage and the one-row route. The fresh fixture and manifest SHA-256 digests are `42e3f9af325d0154fa2bbc52d80df8f09262b63b8385f17af23b0e7f89e8fd45` and `25bcd13ca8f1027f1de1743a2c6aac3c86605b9f2402231b5513010a473a1c12`.

The first implementation reused the existing adjacent-state traversal, with a separate indexed lookup for each third state. It reduced the earlier proof sizes but exhausted the budget on both period-eight targets. In preflight, switching to the three-element traversal lowered the period-eight Boolean checks from 80,640 and 77,322 raw heartbeats to 49,750 and 54,000. Both targets then finished within the cap. Target statements, sample counts, and budgets stayed fixed during this change. [Reproduction commands](../benchmarks/README.md#share-the-two-row-proof-across-residue-triples)

| Lagged target | Periodic work, per-residue / shared | Certificate bytes, per-residue / shared |
| --- | ---: | ---: |
| Period-three companion | 113,468 / 110,982 | 1,020,790 / 468,808 |
| Period-four self lag | 133,433 / 123,956 | 1,481,444 / 561,396 |
| Period-eight turn | Budget exhausted / 177,561 | — / 657,918 |
| Period-eight far phase | Budget exhausted / 187,986 | — / 737,342 |

Values are per-case medians across three repetitions, with periodic work measured in raw heartbeats. On the two common lagged successes, summed certificate bytes fell 58.8%, total tactic work fell 4.6%, and kernel declaration time fell from 74.90 to 33.53 ms. The lagged late-divergence case retained an absolute-predecessor dependency, took the per-residue fallback, and stayed open. Both period-eight targets came from the same constructed family.

On the 20 earlier regression cases, both methods proved the same 18 statements with the same routes and certificate sizes. Their summed tactic work differed by two raw heartbeats. The two earlier false controls stayed open. Overall, the shared solver proved 22 of 25 distinct public targets and the per-residue solver proved 20. All 54 successful runs across 70 invocations passed independent replay. The Lean build and 21 tests passed, including a check that changes the first wrapped third state and confirms rejection. An end-to-end `atp.py` run with the opt-in `--solver induct-auto-periodic-history-table` saved and replayed the far-phase proof.

**Next experiment.** Freeze the periodic solvers and assemble an independently authored unary Nat holdout with families selected before solver runs. Include eligible modular and lagged recurrences where available, plus controls outside the supported syntax. Compare verified coverage, tactic work, and certificate size against Lean functional or simultaneous induction with explicit annotations. This measures whether the gains seen on the constructed public suites transfer to independently authored definitions.

### Follow-up · External Nat recurrence transfer

Freeze the solvers before choosing the suite. The SHA-256 digests are `2cecc13a524db628e630eceafec8cab7707b182d3c2850e2f019c54749c71f16` for joint induction, `a55812a147379d91f1ac76b662a822e0f6655241a480a8eadbbde38b4bd0fa01` for ordinary induction, `1b5ec07603a9d0c7ba5879de75714414c4e6978d3893869045b347877318fbfa` for residue splitting, `82af422c18fab349b1c4a5d0af4f689e666165a1576ca2af247b8b931ceb597e` for transition reflection, and `60eda911d6ef3b3b12ffbc5ab9960fd37eb99ab824701f15b52bd4846b28f77e` for affine normalization.

Select ten statements from four published families. For the MIT and Wehar unary automata, give each state a Nat function that accepts a word of length `n` from that state. Use the published accepting states as the zero values and follow the published transition at each successor. Test the MIT three-state cycle at its start and at one companion, the published construction instantiated at five states, and the Wehar automaton at the cycle entry and full start state. Record that the five-state case exceeds the solver's width limit and the full Wehar start includes a transient prefix. [MIT recitation 1, exercise 3](https://math.mit.edu/~sipser/18404/rec01-Leo.pdf#page=4) · [Wehar, unary DFA example](https://www.michaelwehar.com/documents/mcafl2019.pdf#page=14)

Port the mutual Fibonacci equations of Deshpande and Edwards, retaining both seeds from Figure 2. Test the published recurrence's parity, a mod-two recurrence with the same two base patterns, and guarded successor encodings over the residues modulo two and three. The residue-valued versions reduce after each addition, preserving the bounded residue sequences. The guarded versions split off input one inside the successor equation. These are three adaptations of one source family. Keep both presentations of mod two to measure sensitivity to the equation syntax. The expected periods are three and eight, using the Fibonacci residue cycles shifted one place to match the figure's seeds. The fourth family is the Boolean `even_S` theorem from Software Foundations, a single-function recursion control. [Deshpande and Edwards, Figure 2](https://www1.cs.columbia.edu/~sedwards/papers/deshpande2012statically.pdf#page=3) · [Fibonacci mod two](https://oeis.org/A011655) · [Fibonacci mod three](https://oeis.org/A082115) · [Software Foundations, Induction](https://softwarefoundations.cis.upenn.edu/lf-current/Induction.html)

Run three repetitions of the per-residue two-row solver, the shared transition solver, and the existing annotated Lean induction baseline. For mutual definitions the baseline receives explicit companion propositions and the generated `.mutual_induct` rule. The full Wehar start and Boolean control use the baseline's single-function path. All methods use the existing budget and independent replay. The definitions module imports no target proofs. All statements and generated simultaneous induction rules were checked before solver runs. The definitions, manifest, and annotation file digests are `7e632f34be76c4da78236540c716feed0117e16ec3a805083399f14e1ae000c0`, `8fdd52c331e968a29cc814e812d5ee2ca5ef1d5c6e1edc80de1648bacc9018f0`, and `97ea6cd1278c7239746f91ce020f2f61fd907d462d2578de45c61f0c0033684f`, respectively. Expect the three-state and four-state cycles to reach periodic checking and the guarded Fibonacci residue recurrences to reach the two-row path. Treat results as a small public transfer comparison, grouped by the four source families.

The initial annotated baseline proved only the Boolean control. Its standard cleanup left modular implications open on several cases and reached recursion depth while simplifying the two-base Fibonacci equations. Retain that comparison and add a separate diagnostic baseline after observing those failures. The diagnostic introduces the induction hypotheses explicitly, rewrites the active successor equation once, splits the absolute predecessor's residue, and closes the resulting closed arithmetic. For the guarded recurrence it also separates zero before the step and for the original unbounded Fibonacci port it rewrites modular addition. The same fixed statements, annotations, solver sources, limits, and replay policy apply. A separate Lean file with direct induction established all ten propositions, including the full Wehar start case, outside the benchmark imports. [Reproduction commands](../benchmarks/README.md#external-nat-recurrence-transfer)

The automatic solvers proved the same four targets. The two MIT three-state goals and the Wehar cycle used the one-row packed proof. Guarded Fibonacci parity used the two-row path. Its certificate fell from 1,328,223 to 531,013 bytes with the shared proof, and median total tactic work fell from 152,075 to 136,784 raw heartbeats. Both automatic variants exhausted the periodic budget on guarded Fibonacci modulo three. The original Fibonacci parity goal places a remainder around the recursive call, and the residue-valued two-base version has registered equations for `n + 2`. Both fell outside the current entry checks. The guarded mod-two version proves the same residue sequence and isolates the latter syntax difference.

| Method | Verified targets |
| --- | ---: |
| Automatic per-residue two-row induction | 4/10 |
| Automatic shared transition proof | 4/10 |
| Annotated Lean induction with the original cleanup | 1/10 |
| Annotated Lean induction with explicit residue cases | 9/10 |

On the four common successes, the shared solver used 317,427 raw tactic heartbeats and 1,116,410 certificate bytes in total. The diagnostic used 5,999,896 raw heartbeats and 100,820,215 bytes. Summed median kernel declaration times were 39.08 ms and 4.19 s, respectively. These totals sum the per-case medians across three repetitions. The larger diagnostic certificates passed the public replay path. They would exceed the protected submission reader's 8 MiB limit. The only goal open under every method was the full Wehar start state with its transient prefix.

All 54 successful invocations across 120 runs passed independent Lean replay. Coverage, routes, and certificate sizes were stable across repetitions. The fixture and solver digests match the frozen values. The Lean build and all 21 regression tests passed. The external comparator receives human-provided motives and case instructions, and the automatic solvers consume only the definitions and target. The curated families and multiple encodings within them limit what the coverage fraction estimates.

**Next experiment.** Recognize registered `f (n + 2)` equations directly in component detection, sampling, and the two-row proof. Use the original equation and both base rows, then compare the two-base mod-two Fibonacci port against its guarded equivalent. Keep the unbounded Fibonacci goal with a remainder around the call as a separate control for the target-shape check.

### Follow-up · Use registered two-base equations directly

Compare the shared periodic solver with an opt-in variant that accepts a registered double-successor equation. Component detection recognizes calls at both preceding indices in those equations. The sampler evaluates input one directly for a member with a double-successor equation, then uses the previous two rows. In the proof, prefer a general one-step equation when present. Otherwise apply the registered double-successor equation to the older index. Nat addition by one and `Nat.succ` are definitionally equal, so the same predecessor hypotheses rewrite either spelling. The base proof may use registered equations at zero and one. Both methods retain the same packed representation, reflected checker, and budget.

Keep all ten external Nat targets, including the exact two-base and guarded residue versions of Fibonacci parity. The raw Fibonacci expression with a remainder around the call stays in the suite. Freeze a fresh mixed component whose root has one initial equation and whose peer has two, and a two-base negative control that diverges after the two sampled cycles. Lean independently established the mixed component invariant and the mismatch at input 11. Expected outcomes are new proofs for the two-base Fibonacci and mixed targets, with the negative control fitting samples but failing the proof. Run three repetitions on these suites and one on the earlier lagged and guard suites. The fresh fixture and manifest digests are `3132c6af75050c33d17864e42e2b680fe2268a9c97cfcb1ee1059dc5b4dd68b9` and `28cf3c1914e702c5c58ef21743072ea131a7cc753e22d7141548e478a7814a40`.

| Target | Shared baseline | Two-base solver | Two-base solver tactic work | Certificate bytes |
| --- | --- | --- | ---: | ---: |
| Two-base Fibonacci parity | Skipped component | Proved | 81,603 | 209,075 |
| Guarded Fibonacci parity | Proved | Proved | 136,842 | 531,013 |
| Mixed one-step and two-step component | Skipped component | Proved | 66,761 | 139,122 |

Tactic work is the median raw heartbeat count across three repetitions. The direct two-base Fibonacci proof took 40.4% less tactic work and 60.6% fewer certificate bytes than the guarded proof in the new solver. Both encodings compute the same residue sequence. The new solver reused eight sampled successor cells and evaluated two directly for the initial row in the double-successor encoding. The mixed component used nine forward cells and one direct cell. The unbounded Fibonacci target with a remainder around the function call still fails target recognition, and both methods hit the periodic cap on guarded Fibonacci modulo three. [Reproduction commands](../benchmarks/README.md#use-registered-two-base-equations-directly)

External coverage increased from four to five of ten. Across the full comparison, the new solver proved 12 of 20 distinct targets and the shared baseline proved 10. The ten common successes kept their proof routes and certificate sizes. Their summed tactic work increased by 500 raw heartbeats, about 0.045%. All three false controls stayed open. The new two-base negative control passed sampling and left an open goal in the per-residue proof. All 42 successful invocations across 88 runs passed independent Lean replay. The Lean build and all 22 tests passed, including a two-base well-founded version that uses the registered initial equations. The opt-in CLI solver saved and replayed the two-base Fibonacci proof.

**Next experiment.** Accept a target of the form `f n % m = rhs` by building the companion invariant over remainders. Start with additive recurrences. Use Lean's modular addition theorem to push the remainder through each successor equation before applying the predecessor hypotheses. Keep the original unbounded Fibonacci definitions and test their parity target alongside the residue-valued version.

### Follow-up · Periodic proofs of remainders of recursive functions

Compare the two-base solver with an opt-in variant that accepts `f n % m = rhs` for a positive literal output modulus `m`. The input period is still inferred from the right side and can differ from `m`. Sample the remainder of each member, and conjecture the companion equations in terms of those remainders. The forward sampler propagates residue values through additive expressions. It uses direct evaluation for initial rows and for equations that cannot use this substitution.

Apply congruence to the registered recurrence equation, then project addition with `Nat.add_mod` and the predecessor equalities. A subexpression without component calls can retain its exact remainder. A component call under an unsupported operator blocks the projection. Use the same one-row or two-row induction and finite transition checks on the resulting equations. The sampler's output is checked by these proofs before any claim is accepted.

Keep all ten external Nat targets fixed, including the unbounded Fibonacci parity statement and the two residue-valued encodings of its modulo-two recurrence. Add a growing additive pair whose remainders cycle modulo five, a late-divergence variant that agrees throughout sampling, and a true control that uses truncated subtraction. Independent Lean proofs establish both true controls and the late mismatch at input 13. Freeze the fresh fixtures with digests `9630fd71008a6e7c3e1e33bb19646414a1987896b4108dce94f064655bc4f6c0` and `57802bc285bdfcfb08d27e3de93afa76df83501b556891f8ec033729861aebc3`. Run three repetitions on the external and fresh suites and one on each earlier lagged and two-base case. Predict new proofs on the unbounded Fibonacci and additive-growth targets, with the false control passing sampling and the subtraction control declining the projection.

| New proof | Input period | Output modulus | Median tactic work | Certificate bytes |
| --- | ---: | ---: | ---: | ---: |
| Original unbounded Fibonacci parity | 3 | 2 | 79,404 | 195,771 |
| Additive growth modulo five | 5 | 5 | 54,721 | 166,933 |

Tactic work is in raw heartbeats. The original Fibonacci proof used the two-row reflected transition and reused eight sample cells after directly evaluating the two initial-row cells at input one. It used slightly less tactic work and fewer certificate bytes than the equivalent two-base residue-valued encoding in the same run. The additive-growth proof used the one-row packed checker. The new late-divergence control passed the sample fit and remained open during the per-residue step. The true subtraction control passed sampling with direct evaluation for the unsupported cells, and the proof declined projection at the step. [Reproduction commands](../benchmarks/README.md#prove-remainders-of-additive-recursive-functions)

External coverage increased from five to six of ten. Across all suites the new solver proved 10 of 18 distinct targets and the baseline proved eight. The eight common successes had the same proof routes and certificate sizes, with a two-heartbeat difference in summed tactic work. All 42 successful runs across 88 invocations passed independent Lean replay. The Lean build and 23 tests passed. The opt-in `atp.py --solver induct-auto-periodic-remainder` run saved and replayed the unbounded Fibonacci proof.

**Next experiment.** Use `Nat.mul_mod` to project products of recursive values as well as sums. Test a fresh nonlinear recurrence whose residue transition genuinely depends on a product, and retain the additive, late-divergence, and truncated-subtraction controls.

### Follow-up · Project products of recursive values

Compare the additive solver with an opt-in variant that uses `Nat.mul_mod` at each product node and applies the checked remainder equalities for its operands. The sampler and proof builder use the same operation recognizer. Both policies keep the same sample window, component bound, induction templates, transition checkers, and budgets. Recursive arguments of unsupported operations still block projection.

Freeze a one-step component that multiplies its current and previous values before adding one. Its output remainders cycle with input period five modulo seven. Freeze a two-base mutual component whose step multiplies the other member's two preceding values. Its output repeats with input period four modulo three. Both factors vary in these cycles. Add a negative version of the first component that agrees throughout sampling and diverges at input 13. Establish both true invariants independently in Lean and check the negative mismatch at 13, where the target expects 2 and the actual remainder is 3. The fixture and manifest digests are `11f6a4192b33b700206aeb3c464c6147d71db29ff8040a68e9743736155657da` and `e9ab0c755a2277b367145cf1cac9aecd7ef04e40d2c68c24e33a054d48ef5c8c`.

Run three repetitions on the product and previous remainder suites. Run one on each external Nat and two-base target. Predict that multiplication closes the two new true goals, that the negative case still fits the samples and stays open, and that truncated subtraction remains outside the projection.

| Nonlinear target | Sampling work, additive / product solver | Product solver tactic work | Certificate bytes |
| --- | ---: | ---: | ---: |
| One-step product modulo seven | 36,865 / 24,496 | 91,087 | 190,569 |
| Two-base product modulo three | 51,584 / 22,278 | 115,204 | 235,015 |

Work is the median raw heartbeat count across three repetitions. The additive solver fitted the samples for both targets, then declined projection at the product. The product solver reused all 18 successor cells on the one-step target and 12 of 14 on the two-base target. The remaining two cells come from the initial row at input one. The new false target fitted the samples, retained its absolute-index guard, and stayed open during the per-residue proof. The earlier true subtraction case still declined projection. [Reproduction commands](../benchmarks/README.md#project-products-of-recursive-values)

The product solver proved 10 of 18 distinct targets, up from eight. Both additions were on the constructed nonlinear fixtures. External coverage stayed at six of ten. All eight common proofs retained their routes and certificate sizes. Summed tactic work on those proofs changed from 600,522 to 600,572 raw heartbeats. All three false controls stayed open. All 26 successful invocations across 60 runs passed independent Lean replay, and all 24 tests passed. The opt-in CLI solver also exported a verified `Proof.lean` for the modulo-seven target.

**Next experiment.** Project both branches of a conditional when its guard depends only on the input residue. Check that the reflected step handles a fresh recurrence where both branches are reachable, and retain the absolute-index late-divergence control.

### Follow-up · Project branches of residue-guarded recurrences

Compare the polynomial solver with an opt-in solver that projects a Nat remainder through a conditional. The sampler and proof builder admit a guard when replacing the available row indices modulo the inferred input period leaves a closed proposition with no component calls. Lean's `iteRemainders` lemma proves the projected step by cases on the same guard. The reflected transition then checks the recurrence at every possible residue. Both solvers use the same sample window, induction templates, transition checkers, and budgets.

Freeze a period-three nonlinear component modulo six whose guard selects a product or a sum. An independent Lean induction establishes the root and companion residue cycles. At inputs 1 and 3, evaluating the other branch gives a different remainder. The new false variant agrees through sampling but at input 13 returns remainder 4 where the target expects 1. The fixture and manifest digests are `cf19fc7e2fb01aa20ae6027d519bb873fc39ae08008b68ee721753c4de94d7ad` and `aee35ca08d024d468d8b344c3a752f048a00a8ca8b26f8523f06b787e5e47505`.

Run three repetitions on the fresh suite and one on the previous product, remainder, and external Nat suites. Predict that the conditional solver proves the new true target and avoids direct evaluation of its guarded successor cells. All three late-divergence controls should stay open. [Reproduction commands](../benchmarks/README.md#project-branches-of-residue-guarded-recurrences)

| New true target | Polynomial solver | Conditional solver |
| --- | ---: | ---: |
| Reused successor cells | 5 of 10 | 10 of 10 |
| Median sampling heartbeats | 23,431 | 18,449 |
| Proof route | Open after sampling | Packed transition |
| Median tactic heartbeats for the proof | — | 70,188 |
| Certificate bytes | — | 219,957 |

The conditional solver proved 10 of 18 distinct targets, up from nine, with the gain on the constructed guarded recurrence. External coverage stayed at six of ten. The nine common successes kept their routes and certificate sizes. Summed tactic work on them went from 740,591 to 740,617 raw heartbeats. All three late-divergence controls stayed open. The new false conditional fit the samples and failed at projection. The two earlier false controls passed projection and left open per-residue goals. All 21 successful invocations across 44 runs passed independent Lean replay. A regression test also exercises a two-base recurrence with a guard that uses the residues of both preceding indices and closes by the reflected two-row route.

The Lean build and all 25 regression tests passed. The opt-in CLI solver saved the guarded nonlinear proof as a verified certificate and a checked `Proof.lean`.

**Next experiment.** Project a guard that tests a preceding recursive value modulo a divisor of the tracked output modulus. Use the induction hypothesis and divisibility to justify the substitution in the guard. Add one recurrence whose branch genuinely depends on a recursive residue, and a control whose guard compares a full recursive value and can change even when its tracked residue stays fixed.

### Follow-up · Project guards on recursive remainders

Compare the input-residue conditional solver with an opt-in variant that also accepts `f k % d` in guards. The syntax check requires an available recursive call at an induction row and a positive literal `d` dividing the tracked modulus `m`. The sampler substitutes the stored remainder for the call. In the proof, Lean checks `d ∣ m` and uses `Nat.mod_mod_of_dvd` with the induction hypothesis `f k % m = v` to establish `f k % d = v % d`. The simplifier rewrites the guard proposition with these equalities. Conditional congruence carries the guard equality to the projected branches, and the existing reflected checker verifies every transition. Both solvers use the same sample window, induction templates, checkers, and budgets.

Freeze a period-five nonlinear component modulo nine whose guard tests the root value modulo three. Independent Lean induction establishes the root and companion invariants. Taking the other branch at inputs 2 and 5 would change the resulting remainder. The first false control adds a threshold on the full recursive value. The second adds a test modulo ten, which does not divide nine. For each control, the inputs to its decision at indices 1 and 11 have equal tracked residues and different truth values for the added test. Lean checks agreement for the first twelve outputs and a counterexample at input 12, where both false variants return remainder 2 and the target expects 5. The frozen fixture and manifest digests are `ec3d20a51620badd70f38ab2269e76b890ffdcc3ace1aa92d1f0783d4533e6dc` and `e36d5897722433d67658fb74b1ada2807c4734a7e4c348ded2e9ccbf66a762ab`.

Run three repetitions on the fresh suite and one on the earlier conditional, product, remainder, and external Nat suites. Predict that projection proves the divisor-guarded recurrence with full successor-cell reuse and declines both false controls after sampling. [Reproduction commands](../benchmarks/README.md#project-guards-on-recursive-remainders)

| New true target | Input-residue solver | Recursive-guard solver |
| --- | ---: | ---: |
| Reused successor cells | 9 of 18 | 18 of 18 |
| Median sampling heartbeats | 40,330 | 28,716 |
| Proof route | Open after sampling | Packed transition |
| Median tactic heartbeats for the proof | — | 103,772 |
| Certificate bytes | — | 372,139 |

The new solver proved 11 of 21 distinct targets, up from 10. External coverage stayed at six of ten, and the gain came from the constructed modulo-nine target. The ten common proofs retained their routes and certificate sizes. Summed tactic work on those proofs changed from 811,515 to 811,629 raw heartbeats. All five late-divergence controls stayed open. Both new false controls fit the samples and failed at projection. All 23 successful invocations across 54 runs passed independent Lean replay. The regression suite also exercises a two-base recurrence whose guard uses two different predecessor rows in the same conjunction. That proof uses the reflected two-row checker.

The Lean build and all 26 regression tests passed. The opt-in CLI solver saved the modulo-nine proof as a verified certificate and a checked `Proof.lean`.

**Next experiment.** When a guard modulus does not divide the target modulus, try tracking their least common multiple and project back to the requested remainder at the end. Start with one true recurrence whose modulo-three target requires a parity guard, and keep the full-value and modulo-ten false controls. Measure how the larger modulus affects sample fit and proof cost under the same search budget.

### Follow-up · Track the least common multiple of guard moduli

Compare the recursive-guard solver with an opt-in variant that starts with the requested modulus and folds in every positive literal modulus tested by a Nat-valued conditional on an available predecessor call. Compute their least common multiple inside the existing periodic attempt budget. If it grows, sample every member at the larger modulus and fit a table for the root as well as its companions. Use the original input period, and compare the projected root samples with the original right-hand side. Prove the stronger invariant by the existing one-row or two-row induction. Apply Lean's modular divisibility theorem to recover the requested remainder, then check equality with the original right-hand side for every input residue. A regression checks that an absolute-index change on the right-hand side can still block the proof after the lifted invariant has closed.

Freeze two true modulo-three targets with parity guards. The first has period three at the larger modulus, and taking the wrong branch at inputs 1 and 2 changes the output modulo three. The second has period three after projection and period six for the tracked state, so it tests the fixed input-period assumption. Independent Lean inductions prove both targets and their larger-modulus invariants. Keep the previous full-value and modulo-ten false controls. In the modulo-ten control, tracking modulo 90 exposes a sample mismatch at input 5, before the requested modulo-nine sequence diverges. The fixture and manifest digests are `cb4fbaa38ae99bddb026a37ad3e9a04c3a0ac25a9021cb9e2755f28626a08ebb` and `380783016754fe8fa749f994ff51336bbeeb34a08528b610174342cf116d6c79`.

Run three repetitions on the new and recursive-guard suites and one on the earlier conditional, product, remainder, and external Nat suites. Predict that the larger modulus closes the period-three parity target, rejects the longer-period state and modulo-ten control during sampling, and leaves the full-value control open. Both solvers use the same input-period heuristic, sample window, and heartbeat cap. [Reproduction commands](../benchmarks/README.md#track-the-least-common-multiple-of-guard-moduli)

| Period-three parity target | Recursive-guard solver | Lifted-modulus solver |
| --- | ---: | ---: |
| Tracked modulus | 3 | 6 |
| Reused successor cells | 5 of 10 | 10 of 10 |
| Median sampling heartbeats | 23,878 | 18,458 |
| Proof route | Open after sampling | Packed transition |
| Median tactic heartbeats for the proof | — | 84,247 |
| Certificate bytes | — | 198,798 |

The longer-period true target was rejected while sampling modulo six at input 3, where the root remainder is 2 and the first row contains 5. A separate diagnostic used `([2, 1, 1, 2, 1, 1] : List Nat).getD (n % 6) 0` on the right-hand side. The solver proved that formulation in 135,542 periodic-attempt heartbeats, within the 200,000-heartbeat cap. Lean checked the equivalence to the original three-row target separately. The validation manifest kept the original statement throughout.

The lifted solver proved 12 of 23 distinct targets, up from 11. Both proved six of ten external targets. All five late-divergence controls stayed open. The modulo-ten control was rejected during sampling at modulus 90, and the full-value control fit the samples and failed at guard projection. The 11 common proofs retained their routes and certificate sizes. Summed median tactic work on those proofs rose from 915,417 to 919,719 raw heartbeats, an increase of 0.47%. All 29 successful invocations across 66 runs passed independent Lean replay.

The first proof term passed certificate replay but did not elaborate as source because the projection used a local table binding in its finite equality checks. Keep the table binding inside the induction proof and use the reflected checker on the concrete table for the final projection. The CLI regression rechecks the resulting Lean source with the certificate hidden. Separate Lean regressions exercise the two-row path and a four-member component that stores its fourth column in a regular lookup table.

The Lean build and all 28 regression tests passed. The CLI saved both the verified certificate and a checked `Proof.lean` for the new parity target.

**Next experiment.** Try bounded multiples of the target input period when the lifted state fails to repeat. Use Lean's modular divisibility theorem to express the original input remainder in terms of the longer one. Run the six-row control with its original three-row target, and measure how much of the original heartbeat budget the retries use.

## Phase 5 · Theoretical analysis

This first pass studies the lifted periodic induction solver and demand-driven Horn search. The Lean results formalize properties of their recurrence and clause models. The analysis connects those models to the tactic code by tracing its control flow. Periodic search chooses its period by expression traversal. Horn search orders producers by local declaration order and uses FIFO queues for demands and ready rules. Hash tables provide lookup without deciding the processing order. [Periodic theory](../Helianthus/Theory/Periodic.lean) · [Horn theory](../Helianthus/Theory/Horn.lean)

### Periodic induction on mutual Nat recurrences

**Soundness.** Sampling proposes a table. Lean proves the initial equations and each symbolically rewritten successor obligation, including the transition that wraps to the beginning of the table. The reflected checkers turn finite Boolean results into universally quantified successor proofs. The two-row recursor uses both initial cases and both predecessor hypotheses. For remainder goals, the successor proof uses modular addition, multiplication, conditional congruence, and divisibility. When the tracked modulus is larger, a separate finite comparison relates the proved table to the original target. The late-divergence controls illustrate why the symbolic obligations matter even when every sampled value fits. [Transition soundness theorems](../Helianthus/Search/ResidueTransition.lean) · [Induction and finite case proofs](../Helianthus/Search/ResidueCases.lean)

**Exactly what the lifted modulus preserves.** For tracked modulus `M` and observed divisor `d`, the identity `(a % M) % d = a % d` holds for every Nat `a` exactly when `d ∣ M`. The forward implication follows by taking `a = M`. Lean also proves that every modulus preserving the requested remainder and every guard remainder is a multiple of their least common multiple. For positive divisors this makes the least common multiple the smallest positive modulus that preserves all these observations on arbitrary inputs. A single guard can require less information when its truth value is constant on the reachable portion of the state space. Absolute comparisons can require more information. For example, `a ≥ M` distinguishes `0` from `M` for positive `M`, even though their residues modulo `M` agree. [Modulus factorization and minimality](../Helianthus/Theory/Periodic.lean)

**When a periodic certificate exists.** Suppose the tracked state `x` has a total deterministic update `x (n + 1) = step (n % p) (x n)`. For a positive proposed shift `q` divisible by the phase period `p`, the tracked state has period `q` from zero exactly when `x q = x 0`. At every subsequent step the two inputs have the same phase and equal predecessor state. Lean proves the two-row version by applying the same argument to pairs of adjacent states. Its test is equality of the first two rows with the two rows at the shift. Once the recurrence has been proved to factor through this state, a return suffices to infer the period. A finite prefix of raw evaluations alone gives no such guarantee.

For a target expressed only through `n % p`, Lean's `projectTable` theorem proves that a table of period `q` can still discharge the original target when `p ∣ q`. Check each of the `q` rows against the target evaluated at its smaller residue. This accounts for the second lifted-modulus fixture, whose modulo-six state needs six rows while the requested result repeats every three. The current tactic takes one period from the target syntax and requires all retained columns to repeat at that period. The formal result is a completeness criterion for a fixed state abstraction and candidate shift. The tactic can also exhaust its budget or miss a true statement because the equation recognizer, projection rules, or proof construction cannot express its transition. [Return and projection theorems](../Helianthus/Theory/Periodic.lean) · [Longer-period control](#follow-up--track-the-least-common-multiple-of-guard-moduli)

**Termination, time, and memory.** The tactic selects one literal period between 2 and 8 and applies a 200,000-heartbeat cap to the periodic attempt. For a chosen period `q` and `k` members, it samples at most `2qk` cells and stores `qk` table entries, plus the current history. A successful packed check visits `q` transition rows. Its cost is the sum of their evaluation costs, including any lookup or arithmetic left inside the row. With constant-cost machine operations and a combined step of size `S` evaluated in linear time, the sample and transition work is `O(q(S + k))`. For positive tracked modulus `M`, the stored table values occupy `O(qk log(M + 1))` numeric bits, apart from object and proof storage. Direct evaluation can still expand large unbounded Nat values. Parsing, definitional equality, standalone list lookups, arithmetic bit complexity, and proof replay add costs outside the unit-cost model. [Sampling and attempt implementation](../Helianthus/Search/JointInduction.lean) · [Packed transition traversal](../Helianthus/Search/ResidueTransition.lean)

With `h` retained rows and phase period `p`, an exact finite abstraction has at most `p M^(kh)` phase-tagged states. Among one more than that many visits, some state repeats. A deterministic update then repeats the suffix from that state. The first repeated state can occur after a transient, so a solver that seeks periodicity from the initial row can still fail. A search that stores every distinct state to find an arbitrary cycle can use space proportional to the size of this finite state space, which can grow exponentially in the number of retained values or in the bit width of the modulus. The current tactic bounds this cost by testing a single small period. Its useful cases have a small, stable state from the initial rows and exact checked rewrites through the recurrence. The latest comparison added one constructed proof and both methods proved six of ten external Nat targets. Those results characterize the tested domain rather than the frequency of useful periods across mathematical libraries. [Lifted-modulus results](#follow-up--track-the-least-common-multiple-of-guard-moduli)

### Demand-driven Horn proof search

**Soundness and completeness.** The tactic builds a witness from a local fact or by applying a local implication to previously published witnesses. Lean checks the resulting term. The formal clause model proves that finite forward derivability is equivalent to entailment when the extracted atoms have independent interpretations. For `horn_demand`, two conditions hold at ordinary exhaustion. Each premise of a demanded head's producer was either requested or already witnessed, and each such producer with all premises witnessed has a witnessed head. In the implementation, expanding a demand activates every indexed producer of that head. Each missing premise occurrence is registered once, receives a notification when its witness is first published, and accounts for one decrement. Counters therefore reach zero exactly when the registered requirements are satisfied. The Lean completeness lemma uses these two exhaustion conditions to show by induction on a finite derivation that every demanded derivable atom was published. This formalizes the consequence of the invariants. The argument that the concrete queue code maintains them is the code analysis above. [Horn clause semantics and exhaustion theorem](../Helianthus/Theory/Horn.lean) · [Queue implementation](../Helianthus/Search/Horn.lean)

Completeness applies to an extracted finite program of syntactically matching local propositions, subject to the execution budget. Dependent premises, instantiation of quantified lemmas, equality transport, simplification, and case splitting are outside this solver's inference system. For example, Lean proves `P b` from `a = b` and `P a` by transport. The Horn parser treats the equality as its own atom, so the demand for `P b` exhausts in this case. The implementation is related to classical linear-time processing of Horn clauses and to prior demand-driven evaluation of logic programs. [Dowling and Gallier](https://core.ac.uk/download/pdf/82477946.pdf) · [Tekle, Hristova, and Liu](https://www3.cs.stonybrook.edu/~liu/papers/RulePE-AMAST08.pdf)

**Termination, time, and memory.** Each distinct atom is requested at most once, each rule enters the ready queue at most once, and each registered premise occurrence receives at most one notification. With `R` rules, `P` premise occurrences, and `A` distinct atoms including the goal, this bounds the worst case by `O(R + P + A)` abstract agenda operations after extraction. More precisely, building the full head index and pending-count array costs `O(R)` abstract operations. Activation and propagation then use `O(R_a + P_a + A_d)` operations for activated rules, their premise occurrences, and distinct demanded atoms. These are expected time bounds with amortized array updates and constant expected cost for hash-table operations on already extracted expressions. If a lookup or expression comparison costs up to `H`, charge that cost to each indexed operation. In particular, linear collision searches can give a quadratic upper bound in the clause size for this part. Parsing and kernel checking have separate costs. Space includes `O(R + P)` stored rule and premise references and `O(R + P_a + A_d)` additional index, subscription, queue, and witness entries in the demand run. Shared proof applications add at most a linear number of links in fired proof-producing rules and their premises. Duplicating a shared proof for every use when printing can make the expanded proof tree exponential, for example along a chain of rules with two occurrences of the previous atom at each step.

Demand expansion helps when the relevant proof uses a small part of the indexed context. Full saturation can be cheaper on dense reachable programs because it has no demand index or demand queue. The synthetic branching case activated 4 rules with lazy demand and 69 with full saturation. Both the cost model and the fixed-point oracle concern the finite clause fragment. The experiments supply no distribution of general-purpose theorem-proving inputs for an average-case performance estimate. [Horn development comparisons](#interleaving-goal-expansion-and-horn-propagation)

### Verification

`lake build` checks both theory modules. An audit at trust level zero found no axiom dependencies in the new Horn theorems. The periodic theorems use `propext`, with `Quot.sound` also used in the common-modulus theorem. The equality-transport example was checked against the current Horn tactic. All 28 regression tests passed with the theory modules included in the build.

### Recommended research sequence

Return to **Phase 3 next** with one distinct candidate for constructor equations over lists and trees. Test goal-directed equational reasoning after a fixed constructor induction. Start with proof-producing equality propagation and select rewrites from the subterms in the goal and induction hypotheses. Hold constructor induction and available lemmas fixed across methods so that any gain can be attributed to the search. Compare with Lean simplification and Grind on independently authored families, with a split by family. The previous automatic List comparison solved one of 13 goals, which makes this a concrete coverage gap. Retain the candidate if it adds coverage or reduces proof work on independent families while preserving replay. [External List comparison](#follow-up--external-induction-transfer-on-minicodeprops)

Keep the bounded-period retry as the next **Phase 4** comparison on periodic induction. Try phase multiples within the existing shared budget, start with the true three-row target whose tracked state needs six rows, and measure whether the improvement transfers beyond that control. Reuse the sampled prefix and screen each shift for a return to the initial row or row pair before constructing its proof. The return and projection theorems justify this direction. The source of the previous coverage gain and the external comparison favor giving a separate domain the next discovery session.

## Phase 3 return · Equational search after constructor induction

**Hypothesis.** Expanding bounded rewrite paths from both sides of an equality can connect terms that an oriented simplifier leaves apart. A separate one-sided variant isolates the effect of the second frontier. This is an exploratory search policy for constructor goals. Rippling provides prior work on choosing inductive rewrites, and equality saturation provides prior work on retaining multiple equivalent terms. The present experiment uses explicit expression states and typed application contexts. [Johansson, Dixon, and Bundy](https://www.cse.chalmers.se/~jomoa/papers/CaseAnalysis_ITP_2010.pdf) · [Willsey et al.](https://arxiv.org/abs/2004.03082)

**Candidate.** Index local equalities, instantiated induction hypotheses, and supplied equation lemmas by the head and arity of each usable orientation. Traverse application subterms of each queued expression and try only the matching buckets. An edge requires a fully instantiated equality, so an inverse rule cannot invent an unknown argument or discharge an unresolved premise. Rebuild the surrounding application with checked congruence. Store the cumulative equality proof with each visited expression. `equations_meet` seeds one FIFO from the two endpoints and composes the two proofs when their paths meet. A match may also use reducible definitional equality with the opposite endpoint. `equations_forward` seeds only the left endpoint. Both policies can apply reverse rules. Limits per induction branch are 128 queued states, six steps per path, and 768 attempted matches. The size bound for generated terms is the greater of 256 nodes and twice the larger initial term. [Implementation](../Helianthus/Search/Equations.lean)

The graph can remain directed when an inverse orientation has a variable head or can match while leaving an argument unknown. The search is bounded and uses exact expression keys for already visited terms. It checks application contexts and can omit a dependent context when congruence is unavailable. The resulting proof is an ordinary Lean term made of the supplied equalities, congruence, symmetry, and transitivity.

**Controlled setup.** The benchmark fixes binder names, induction variables, generalizations, case splits, and the explicit equations given to every method. Compare with `simp only` using the equations and local hypotheses, and `grind only` using the same equations with left-side triggers and its built-in reasoning. Verification imports the problem definitions in a separate Lean process. The development split includes a fork of quantified equality rules, a false equality, the known mirror-measure family, and two reverse-accumulator goals from a family already present in development. The external split uses four published TIP statements about append, reverse length, map/drop, and tree flattening. A fifth target explicitly strengthens the tree statement and shares its validation family. Standard Lean List operations implement the corresponding TIP operations. The tree and reverse-accumulator ports supply definitions and their equations. [TIP corpus at the pinned revision](https://github.com/tip-org/benchmarks/tree/bace5b2f0e45d526ec82ce5de6b25fe024984161/benchmarks) · [Reproduction commands](../benchmarks/README.md#phase-3-return--equational-search-after-constructor-induction)

Before scoring, preflight corrected introduction names in the shared induction script and exposed induction hypotheses whose types still had a motive application at the head. The rule reader now recognizes their equality after weak-head reduction. The observed targets stayed fixed. The scored development and external manifests have digests `53549fc7c2c5f8179cf2b1a4542050f3fb18eb7ef8e1aa6e6167398913c7166c` and `3fb54bfbd115bcfa3178dc78b8546e28ecc893fb60f75e58455503e9c70ac68a`. The equation solver and port module digests are `2ba3714a74c7f3250a52e8810376a0e943c3067b71670df37bdcd42ce57cdd42` and `33ab9afe47c1932f1d6a58ef1914d0faed803ab0c51d6485bef1d463cb692d3a`.

| Method | Development targets | Validation targets | Published TIP targets within validation |
| --- | ---: | ---: | ---: |
| Two-sided search | 3/5 | 3/5 | 2/4 |
| One-sided search | 2/5 | 0/5 | 0/4 |
| Lean simplifier | 2/5 | 4/5 | 3/4 |
| Lean Grind | 3/5 | 4/5 | 3/4 |

The two-sided solver closed append associativity, map/drop, and the strengthened tree-flattening target. On the map/drop target it used 99,875 median raw tactic heartbeats, compared with 67,054 for simplification and 350,919 for Grind. Its 58,979-byte certificate was smaller than the simplifier's 90,417-byte certificate and Grind's 150,133-byte certificate. On the development join, both rewrite searches and Grind proved the equality. Simplification left the two endpoints open. The two-sided proof used the reversed form of a different premise on each frontier to reach the common term.

The published tree target stayed open for all methods with its fixed induction. The strengthened target allows the induction hypothesis to be instantiated at a new accumulator. Lean separately proved the original tree target and the empty-accumulator reversal control using these generalized facts. The false list equality stayed open for every method. All 43 successful invocations across 80 runs passed independent Lean replay. Coverage and certificate sizes were stable across the three external repetitions.

The Lean build and all 29 regression tests passed. The new Lean regression checks a join through reversed equalities, use of a constructor induction hypothesis, and a false equality.

**Next experiment.** Improve how the two frontiers recognize equal terms. In a diagnostic outside the scored runs, ordinary definitional equality against the opposite endpoint closed the reverse-length goal with the same rules and induction. The frozen solver's reducible check left it open. Test a bounded, cached join check that can reduce arithmetic and constructor terms while retaining the original expressions for rule matching. Measure effects on coverage, proof work, and certificate size on a fresh family split, with another independent tree family to extend the current validation.

## Phase 4 follow-up · Bounded definitional equality for rewrite meetings

**Hypothesis.** Some rewrite paths have already reached terms that Lean can convert to a common expression. Recognizing those pairs can close a goal earlier and can recover proofs when the remaining gap uses definitional computation. Test this independently of new rewrite rules or induction hypotheses.

**Method.** Add `equations_meet_defeq` alongside the original two-sided search. After a syntactic meeting and the existing reducible check against the opposite endpoint both fail, try ordinary Lean definitional equality against that endpoint. Then consider up to two queued terms on the opposite side with matching outer heads and arities, in FIFO insertion order. Keep the original expressions for rule matching. Cache attempted pairs in left/right order, including capped comparisons. Each induction branch can attempt at most 64 distinct pairs, and each comparison has a cap of 4,000 raw heartbeats within the enclosing tactic budget. A comparison uses a temporary metavariable context. The kernel checks the conversion when the tactic composes the two accumulated equality proofs. The rewrite state, depth, term-size, and matching bounds are the same for both solvers. [Implementation](../Helianthus/Search/Equations.lean)

**Comparison.** Repeat the previous external cases with the same setups and lemmas. Add a separate validation suite with the Isabelle2023 tree-map family. Its three statements concern preorder, postorder, and node count. Add one published TIP take/drop decomposition theorem. The tree port preserves the source's right-associated append and counts internal nodes. Search and replay load the Lean definitions and their constructor equations, with target proofs kept outside these imports. Compare `simp only`, `grind only`, and the two rewrite searches in both validation suites over three repetitions. Compare the two rewrite searches once on the earlier development controls. Freeze the new manifest at `268f6c3a1c58cc5683902106dec32aa3a19583bf688db3f1c3d285528c73dc5e` and the port at `b91755112730f171c843a27f55bfc5915548124dedb76da3e904787c020a0979`. The previous development and external manifest digests match the earlier experiment. [Isabelle2023 HOL-Library.Tree](https://isabelle.in.tum.de/website-Isabelle2023/dist/library/HOL/HOL-Library/Tree.html) · [TIP take/drop theorem](https://github.com/tip-org/benchmarks/blob/bace5b2f0e45d526ec82ce5de6b25fe024984161/benchmarks/isaplanner/prop_01.smt2) · [Reproduction commands](../benchmarks/README.md#bounded-definitional-equality-at-a-meeting)

An endpoint-only diagnostic used the same tactic with the interior shortlist disabled. At trust level zero it closed reverse length, map/drop, and strengthened tree flattening. The strengthened tree proof took 548,585 raw tactic heartbeats and reached its meeting by eight rewrites in the step case. This diagnostic isolates the interior checks from the added endpoint conversion.

| Method | Earlier validation | Fresh validation | Combined |
| --- | ---: | ---: | ---: |
| Two-sided search | 3/5 | 4/4 | 7/9 |
| Two-sided search with bounded conversion | 4/5 | 4/4 | 8/9 |
| Lean simplifier | 4/5 | 4/4 | 8/9 |
| Lean Grind | 4/5 | 4/4 | 8/9 |

The added proof was the original reverse-length theorem. It used 67,335 median raw tactic heartbeats and a 15,576-byte certificate. The simplifier used 30,762 heartbeats and 27,691 bytes. The original tree-flattening goal stayed open. Its strengthened variant closed with 172,257 heartbeats and 36,481 bytes, down from 446,353 heartbeats and 72,374 bytes. The step joined at an interior term. The endpoint-only diagnostic cost more on this goal than either scored rewrite variant.

On all four fresh goals the bounded solver produced smaller certificates than the other three methods. Across those goals its certificates totaled 201,635 bytes, down from 259,962 for the original two-sided search and 301,147 for simplification. The simplifier used less tactic work on each of the four. Relative to the original search, the bounded solver spent less work on postorder and take/drop, and more on preorder and node count. The development mirror proof cost 121,716 heartbeats, up from 46,767, with the same certificate size. The false-list control and the empty-accumulator reversal control stayed open.

Across the scored invocations, the added check tried 552 distinct pairs within their respective branches. The cap stopped 270 of those checks. It recorded 38 endpoint meetings and 10 interior meetings, with zero repeated pairs reaching the cache. All 99 successful invocations across 118 runs passed separate Lean replay. Coverage and certificate sizes were stable across repetitions.

The Lean build and all 29 regression tests passed. The Lean regression covers endpoint and interior conversion, reverse length under constructor induction, and rejection of two same-head terms with unequal arguments.

**Next experiment.** Cache a bounded weak-head form once per raw search term and use the reduced shape to prioritize conversion candidates. Keep the raw terms for rewriting and retain the full Lean check for any proposed meeting. Compare with the current shortlist under the same total budget. Check whether the new ordering reduces capped checks and the cost of the mirror proof while retaining the reverse-length recovery and the short tree certificates.

## Phase 4 follow-up · Rank conversion checks by cached weak-head forms

**Hypothesis.** The earlier FIFO shortlist spent almost half of its conversion attempts on comparisons that reached their cap. A reduced form of each term could be cheaper to reuse than repeated conversion of pairs. Prioritizing likely meetings could also give ordinary rewriting time to close branches with exact matches.

**Method.** Compare `equations_meet_ranked` with `equations_meet_defeq`. Both try syntactic meetings and reducible endpoint equality first. Both use the opposite endpoint and the first two already queued peers with the same raw outer head and arity. For the ranked variant, weak-head reduce a raw expression once, including caching capped reductions. Process exact agreement of the reduced forms immediately. Put other pairs in one of two deferred FIFO queues, with matching reduced heads and arities preferred. At each new rewrite depth, try up to two deferred pairs. When rewriting stops, spend the remaining allowance on pending comparisons. The kernel still checks conversion of the original terms in every accepted meeting.

The ranked solver shares the original bounds for rewrite search and distinct full comparisons. Each full comparison has the original 4,000 raw-heartbeat cap. It charges reduction and conversion work against a shared allowance of 256,000 raw heartbeats per branch, the nominal product of the original comparison count and cap. Reductions have a 2,000-heartbeat cap each and at most 64,000 raw heartbeats of the shared allowance. The original policy retains its comparison-only budget. The counters distinguish reductions, reuse of cached forms, capped reductions, deferred pairs, and charged probe work. [Implementation](../Helianthus/Search/Equations.lean)

**Comparison.** Use the unchanged development, earlier validation, and fresh validation manifests from the preceding experiment. Run the development controls once and both validation suites three times. Record coverage, proof size, and tactic work. Check separately whether reverse length stays proved and whether ordering pays for itself on the mirror and tree-map cases. [Reproduction commands](../benchmarks/README.md#rank-conversion-checks-by-cached-weak-head-forms)

| Measurement | FIFO conversion | Cached and ranked conversion |
| --- | ---: | ---: |
| Distinct development targets proved | 3/5 | 3/5 |
| Distinct validation targets proved | 8/9 | 8/9 |
| Full comparison attempts across runs | 552 | 350 |
| Capped full comparisons across runs | 270 | 74 |
| Summed median tactic heartbeats for the eight validation proofs | 1,220,358 | 1,624,339 |
| Total certificate bytes for the eight validation proofs | 332,389 | 351,667 |

Ranking recovered the same reverse-length proof and reduced full comparison attempts by 37%. It reused reduced forms 932 times after 604 reduction attempts, of which 83 reached their cap. Fewer full comparisons translated to 36% less tactic work on the mirror control, from 121,885 to 77,727 raw heartbeats, with the same certificate. Preorder and node count also used less work. Waiting for conversion increased rewrite work elsewhere. Reverse length went from 32 to 69 rewrite attempts and its median tactic work rose from 67,484 to 111,356. Strengthened tree flattening went from 68 to 223 rewrite attempts and from 172,421 to 367,054 heartbeats. Certificate sizes grew on strengthened tree flattening and postorder and stayed the same on the other six validation proofs. The original tree target, the empty-accumulator reversal, and the false list control stayed open.

Two diagnostics separated the effects of reduction and delay. The first used the same deferred schedule with no reduced forms and put all pairs in one FIFO. The second ranked the same shortlist by reduced forms and tried it immediately. All diagnostic proofs checked at trust level zero. The table reports raw tactic heartbeats from one diagnostic run for each of those two variants alongside the scored values.

| Target | FIFO conversion | Cached and ranked conversion | Deferral only | Immediate ranking |
| --- | ---: | ---: | ---: | ---: |
| Mirror measure | 121,885 | 77,727 | 65,271 | 135,421 |
| Reverse length | 67,484 | 111,356 | 164,170 | 71,500 |
| Strengthened tree flattening | 172,421 | 367,054 | 483,352 | 189,005 |
| Postorder map | 429,524 | 595,575 | 563,058 | 463,694 |

The mirror proof benefited from deferring conversion while the exact rewrite path ran. The normalized ranking helped recover some of the work lost to deferral on reverse length and strengthened flattening. Immediate ranking spent more than FIFO on all four diagnostic goals. Keep FIFO as the reference solver for the next comparison and the ranked tactic as a reproducible experiment. All 54 successful runs across 64 invocations passed independent Lean replay. Coverage and certificate sizes were stable across repetitions. The Lean build and all 29 regression tests passed.

**Next experiment.** Try automatic accumulator generalization before constructor induction. On the original tree-flattening and empty-accumulator reversal targets, identify the accumulator from the recursive equations, replace the initial empty list with a universally quantified tail, and synthesize the corresponding append on the other side. Prove the original statement by instantiating the strengthened theorem. Compare the search with the fixed-induction baseline and run it on a fresh accumulator family to measure transfer.

## Phase 4 follow-up · Infer an append invariant before induction

**Hypothesis.** Some accumulator theorems need an induction hypothesis that can be instantiated after the accumulator changes. Constructor equations can identify the parameter and suggest a stronger statement. Ireland and Bundy describe the empty-accumulator reversal example and a generalization critic for similar proofs. This experiment restricts its guesses to two append invariants and tests them with Lean's kernel and the existing rewrite search. [Ireland and Bundy, *Automatic verification of functions with accumulating parameters*](https://doi.org/10.1017/S0956796899003408)

**Method.** Look on both sides of the equality for a direct call `f … x … []`, with `x` the selected induction variable. Use the registered equations to require a constructor case that returns that accumulator parameter and a self-call on a constructor field that changes the parameter using its old value. For the first matching call and position, quantify a fresh accumulator `a` and propose `f … x … a = output ++ a` or `f … x … a = a ++ output`. Try the prefix first when a recursive update directly appends to the old value. Try the suffix first otherwise. Run constructor induction and the same FIFO conversion search to prove each branch. Instantiate the proved invariant at `[]` and compose it with the list append identity. Use symmetry if the original accumulator call was on the right. On exhaustion the benchmark runs the original fixed-induction script. [Implementation](../Helianthus/Search/Equations.lean)

The detector assumes a direct call, a literal empty list, and the designated induction variable as a direct argument. Its equation checks prioritize conjectures. Soundness comes from proving the quantified equality and from the append identity used to project it. The bounded rewrite search and the two conjecture shapes limit coverage.

**Comparison.** Reuse the three earlier equational suites and their fixed induction variables and rules. Add a validation family comparing left-fold concatenation with ordinary list flattening and a false goal with the same accumulator call. The port implements the left fold directly over finite lists. The equivalence is reconstructed from Hudak's two concatenation definitions. It tests an accumulator that appends each chunk on the right, so the invariant places the accumulator on the left of the result. The true statement and false control were fixed before preflight. The scored manifest digest is `f6b4fd843fba0e2f16375926ef8ac9d53a5507333c8854bda58de5a4b4f2bf8d` and the fixture digest is `3c9d79798af181aa3abb3f8435bd9b08928ebc24bcccd8f26d99b1d21fe0fb41`. Preflight corrected indentation in the generated fallback script. The theorem statements, rules, and induction variables stayed the same. [Paul Hudak, *The Haskell School of Music*, §3.4.2](https://www.cs.yale.edu/homes/hudak-paul/CS431F08/HaskoreSoeV-0.2.pdf#page=48) · [Reproduction commands](../benchmarks/README.md#infer-an-append-invariant-for-an-empty-list-accumulator)

| Method | Development | Earlier TIP validation | Tree-map and take/drop controls | Fresh concatenation family |
| --- | ---: | ---: | ---: | ---: |
| Fixed induction with FIFO conversion | 3/5 | 4/5 | 4/4 | 0/2 |
| Inferred accumulator invariant with FIFO fallback | 4/5 | 5/5 | 4/4 | 1/2 |
| Fixed induction with Lean simplification | — | 4/5 | — | 0/2 |
| Fixed induction with Lean Grind | — | 4/5 | — | 0/2 |

The new proofs used these invariants and median measured costs. The reversal control ran once. The other two targets ran three times each.

| Original goal | Inferred equality for arbitrary `a` | Raw tactic heartbeats | Tactic ms | Certificate bytes |
| --- | --- | ---: | ---: | ---: |
| TIP tree flattening | `flattenAcc t a = flatten t ++ a` | 173,942 | 97.6 | 38,240 |
| TIP reversal | `reverseAcc xs a = xs.reverse ++ a` | 68,947 | 41.2 | 22,897 |
| Left-fold concatenation | `concatAcc xss a = a ++ xss.flatten` | 109,455 | 50.5 | 34,153 |

All 69 successful invocations across 102 scored runs passed independent replay. Coverage, selected invariants, and certificate sizes were stable across repetitions. On the 11 proofs shared with the fixed rewrite solver, certificates had the same sizes and screening added between 629 and 2,425 raw heartbeats. The false concatenation target stayed open, with the two failed invariant trials increasing work from 937,381 to 1,968,070 raw heartbeats. The single transfer theorem tests a new update direction within lists. Wider transfer remains open.

**Branch solver diagnostic.** For each of the three new proofs, supply the inferred invariant as a local `have h : ∀ a : List A, …`. Prove it with the same constructor induction, `all_goals intro a`, and `all_goals simp only [rules, *]`. Apply `h []` with the same append identity and symmetry when needed. All nine diagnostic proofs replayed independently. Simplification used 68,923 median raw heartbeats for flattening, 59,247 for reversal, and 54,577 for concatenation. These figures include elaborating the supplied invariant. The certificates were larger at 63,124, 37,205, and 40,001 bytes respectively. The stronger induction hypothesis enabled all three proofs with either branch solver. The tradeoff on these goals was lower tactic work with simplification and smaller certificates with the rewrite search.

The Lean build and all 30 regression tests passed. The new regression covers both append orientations, retry after a failed first orientation, preservation of other goals, and an eligible false equality with a checked counterexample.

**Next experiment.** Generalize the detector and projection to Nat fold accumulators with a recognized identity, starting with addition and multiplication on fresh families. Compare simplification and FIFO on the same inferred motives. Include a case where the update fits the detector and the proposed invariant fails, then measure the cost of retrying. This tests transfer beyond lists while checking whether cheaper branch closure is worth its effect on certificate size.

## Proof export readability

The compact Lean rendering of Grind's proof of `∀ n : Nat, (n + 1)^2 = n^2 + 2 * n + 1` failed to re-elaborate with an application type mismatch. The CLI retried with `pp.all` and rechecked the resulting source. The independent certificate also verified. The saved proof spells out implicit arguments, typeclass instances, and the arithmetic certificate. If similar reports recur, measure how often the explicit fallback is needed across solvers and theorem families before changing the renderer. Use successful rechecks and source size to evaluate any readability improvement. [Source export](../atp.py)

## Phase 4 follow-up · Infer invariants for Nat accumulators

**Hypothesis.** An explicit identity in the original call and a matching binary update in a recursive equation identify useful arithmetic induction invariants. The same inference can support both a cheap simplifier and a search that retains several rewrite paths.

**Method.** Recognize `0` for addition and `1` for multiplication. Require a constructor equation that projects the accumulator and a self-call on a constructor field that updates it by the matching operation. One operand must be the old accumulator and the other must be independent of it syntactically. Try a quantified equality placing the accumulator on the side indicated by the update, then try the other orientation. Instantiate a proved equality at the starting numeral and apply the corresponding identity theorem. Both branch solvers use the same conjecture generator, recursor, rewrite lemmas, and local induction hypotheses. The benchmark falls back to fixed induction with the corresponding branch solver. [Implementation](../Helianthus/Search/Equations.lean)

The conjecture detector assumes direct calls and constructor equations. It supplies guesses whose induction and projection proofs Lean checks independently. Preflight found that inspecting raw constructor heads missed the factorial base case. The detector now weak-head reduces the structural argument and recognizes the constructor form of Nat literals.

**Comparison.** Compare direct left folds with Lean's right-fold list sum and product, and compare direct and accumulating factorial over Nat. The false control equates left-fold sum with list length and has the counterexample `[2]`. These are public fixtures. The tactic receives the same induction variable and named lemmas as each fixed-induction baseline. The manifest and definitions were fixed before preflight, with digests `315151aae67669f230c213e8e45f5656033a975a4f65bb182805321b452d876a` and `9f38e8236bbda3bbd846d38416e915bc787a32de88fd3da9a3a46446d74acfb5`. [Lean's list folds](https://lean-lang.org/doc/api/Init/Data/List/Basic.html#List.sum) · [Reproduction commands](../benchmarks/README.md#infer-invariants-for-nat-accumulators)

Both inference variants proved all three true targets on every repeat, using the same first orientation for each. Both fixed-induction baselines left all three open. The false control stayed open in all four methods. Median raw tactic heartbeats and certificate sizes across three repetitions follow.

| Target | Inferred equality for arbitrary `a` | FIFO heartbeats | Simplification heartbeats | FIFO bytes | Simplification bytes |
| --- | --- | ---: | ---: | ---: | ---: |
| List sum | `sumAcc xs a = a + xs.sum` | 64,041 | 34,501 | 27,491 | 32,985 |
| List product | `productAcc xs a = xs.prod * a` | 150,430 | 59,455 | 42,402 | 51,838 |
| Factorial | `factorialAcc n a = a * factorial n` | 61,687 | 32,004 | 35,114 | 43,792 |

Simplification used 54% fewer total median tactic heartbeats and produced 22% more certificate bytes over the three proofs. The false goal cost 330,296 heartbeats with inference and FIFO, versus 49,127 with fixed induction and FIFO. With simplification the same comparison was 88,184 versus 26,827. The added work includes the two attempted orientations and restoring the goal before fixed induction. The false case shows the cost of proposing an invariant from a valid update pattern when the target equality fails.

Both variants also inferred the original list invariants for TIP tree flattening, TIP reversal, and left-fold concatenation. On the existing development join, where the tactic uses fixed induction, FIFO proved the equality and simplification left it open. All 44 successful invocations across 84 scored runs passed independent Lean replay. Coverage, orientation, and certificate size were stable across the three Nat repetitions.

The Lean build and all 31 regression tests passed. The Nat regression exercises both operations, both orientations, constructor induction over Nat, and a false equality with a Lean-checked counterexample.

**Next experiment.** Try bounded simplification first within each inferred induction branch, then let FIFO handle branches that remain open. Use fresh tree folds with Nat results to test transfer to recursive updates involving sibling subtrees. Compare coverage, cost on failed conjectures, and certificate size against the two standalone branch solvers.

## Phase 4 follow-up · Try simplification before FIFO on accumulator branches

**Hypothesis.** Simplification can discharge easy cases of an inferred induction invariant, leaving branches that need alternatives in the rewrite graph to FIFO. Choose the solver independently for each branch so one difficult case does not force the same search on the rest.

**Method.** Try the previous `simp only` cleanup with a cap of 32,000 raw heartbeats per branch, within the enclosing budget. This gives a branch roughly the tactic work of the cheapest complete inferred Nat proof in the previous comparison. Keep a closed simplifier proof. On an open or capped attempt, restore the branch, including goals and metavariable assignments, then run the existing FIFO search with the original expressions and equality rules. The conjecture generator, orientation order, and induction recursor are shared with the standalone variants. Failure to prove either invariant uses fixed induction with FIFO, as in the standalone FIFO method. [Implementation](../Helianthus/Search/Equations.lean)

**Comparison.** Test two fresh public families with Nat-valued sums and products on weighted binary trees. The accumulator passes through the left subtree before entering the right subtree. Include a false equation that substitutes node count for total weight and a diagnostic variant whose empty-tree result connects to zero through two equations with a shared left side. The diagnostic deliberately puts a join in the base branch. Reuse the Nat fold, original TIP validation, and equational development controls. The new manifest and fixture were fixed before preflight, with digests `cd322c5ff1885c749ac91c99d16d20b9ee47ae7e04d45c537d47deb865bafe61` and `4c02d46a7095eb6eaeeb0f574641983220cd868be638c64d771facaf551c0841`. [Reproduction commands](../benchmarks/README.md#try-simplification-before-fifo-on-accumulator-branches)

Fixed induction with FIFO left every fresh goal open. Standalone FIFO and the hybrid each proved three of four. Standalone simplification proved the two direct tree folds and left the diagnostic open. All four methods left the false goal open. The table shows median raw tactic heartbeats on the new suite, with certificate bytes for each hybrid and FIFO proof.

| Target | FIFO heartbeats | Simplification heartbeats | Hybrid heartbeats | FIFO bytes | Hybrid bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| Tree weight | 144,186 | 36,996 | 37,261 | 44,941 | 62,346 |
| Tree product | 150,920 | 36,918 | 37,183 | 50,584 | 64,166 |
| Tree weight with base-case join | 163,282 | 64,154 (open) | 63,435 | 55,225 | 65,907 |
| False tree weight | 1,580,640 | 101,662 | 1,625,227 | — | — |

The hybrid retained both simplifier branches on the direct folds. In the diagnostic, FIFO proved the base by using a reversed rule, and simplification closed the recursive branch with both induction hypotheses. Across the three proofs the hybrid used 70% fewer raw tactic heartbeats and produced 28% more certificate bytes than FIFO. On the false goal the hybrid tried simplification and FIFO and used about 3% more tactic work than FIFO alone.

The hybrid retained FIFO coverage on the earlier controls. On Nat list product, the cap stopped simplification in the recursive branch and FIFO closed it. That proof cost 160,672 raw heartbeats, compared with 150,430 for standalone FIFO and 59,469 for uncapped simplification in the same run. The cap therefore saved exposure to long simplifier runs at the cost of missing some successful simplifications. All 59 successful invocations across 90 scored runs passed independent Lean replay. Coverage, selected orientations, branch outcomes, and certificate sizes were stable over the three tree repetitions.

The Lean build and all 32 regression tests passed. The new regression checks restoration after partial simplification, the mixed branch proof, preservation of a sibling goal, and the concrete counterexample for the false tree equation.

**Next experiment.** Before investing in induction, evaluate inferred invariants on a small deterministic set of constructor inputs and accumulator values. Reject an invariant only when Lean checks a concrete counterexample. Compare the number of avoided branch searches and the cost on valid goals. Include true original equations with an invalid strengthening to test that rejecting an invariant still leaves the original proof search available.

## Phase 4 follow-up · Screen inferred invariants with concrete counterexamples

**Hypothesis.** Shallow constructor inputs expose some invalid strengthening proposals more cheaply than full induction and rewrite search. A second accumulator seed can expose transformations that agree at the identity alone.

**Method.** Use at most four shallow inputs from a closed, nonindexed inductive type. Enumerate nullary constructors first, then fill one constructor layer with nullary field values or Nat literals from zero through two. Try seed two for a Nat accumulator or the second shallow value for a list, followed by the original identity. The screen skips motives with other free variables and contexts with proof assumptions or focus-dependent declarations. For each ground instance it uses Lean's decidability procedure and asks the kernel to check the resulting negation proof before discarding the invariant. An inconclusive probe or a probe capped at 24,000 raw heartbeats leaves the conjecture available. The previous hybrid branch solver and fixed-induction FIFO fallback are shared with the baseline. [Implementation](../Helianthus/Search/Equations.lean)

**Comparison.** Reuse the tree and Nat fold suites and the earlier TIP validation. Add a reset family in which an arithmetic or list accumulator is cleared at a constructor. Starting at the identity makes the original statement true. The reset invalidates both proposed orientations at a nonidentity seed. The fixture and manifest were fixed before preflight, with digests `1805dc1903ef05c04abc8ff5f639f73d0ea54a811a2ab9aa79565dfe8e95c7f6` and `bb173edaa1884b4a2e7af25f7c51d7873040193e8e313fd5371e9444977092a1`. Preflight distinguished Lean's auxiliary declaration for the theorem under construction from genuine contextual assumptions. It also showed that checking identity seeds first could exhaust the list probe before reaching the nonidentity reset case. The scored schedule tries the second seed first. [Reproduction commands](../benchmarks/README.md#screen-accumulator-invariants-with-concrete-counterexamples)

| Target | Hybrid heartbeats, rounded | Screened heartbeats, rounded | Original goal |
| --- | ---: | ---: | --- |
| False tree weight | 1,625,000 | 388,000 | Open |
| False Nat sum | 367,000 | 76,000 | Open |
| Nat addition with reset | 72,500 | 43,100 | Proved by fallback |
| List append with reset | 85,800 | 65,100 | Proved by fallback |

For each of those four goals the screen rejected both invariants after four ground attempts and skipped both induction trials on every repeat. It reduced total tactic work by 76% and 79% on the false goals, and by 41% and 24% on the true reset goals. Both reset proofs came from the original equality after the screen had ruled out the stronger proposals.

On the six true Nat and tree folds, screening added about 22,000 to 25,000 raw heartbeats per goal. Most probes reached their cap before the schedule ended. Every surviving invariant used the same induction and branch solver as before. The evidence favors selective screening when failed induction is expensive.

The earlier TIP controls tried no ground instances. The tree-flattening invariant has a free element type, so the screen passed it directly to induction. All 58 proofs across 70 scored invocations passed independent replay. Both variants produced the same coverage, branch outcomes, and certificate sizes throughout the comparison.

The Lean build and all 33 regression tests passed. The new regression checks both reset counterexamples, both fallback proofs, and preservation of a sibling goal.

**Next experiment.** Compare the full screen with a short off-identity probe that tries fewer constructor inputs before starting induction. Test whether constructor equations that erase or inspect the accumulator can prioritize useful probes. Include deeper counterexamples that the current sampler misses, and measure the cost on true goals at each budget.

## Phase 4 follow-up · Direct short counterexample probes from equations

**Hypothesis.** A shorter screen can reduce the cost on true invariants. Constructor patterns in the defining equations can expose useful inputs that shallow enumeration never reaches.

**Method.** Keep the full screen as a reference. The short screen tests at most two inputs from the existing shallow generator at the nonidentity seed, with a cap of 16,000 raw heartbeats per invariant. The directed variant uses the same budget. It scans at most eight registered equations and first proposes instances of their input patterns when the equation drops the accumulator, pattern matches on it, or tests it in an explicit conditional. It fills free Nat fields with zero and other fields with their first available nullary constructor. Then it fills any remaining input slots from the shallow generator. Both methods require a kernel-checked negation to reject an invariant and otherwise use the previous hybrid proof search and fixed-induction FIFO fallback. [Implementation](../Helianthus/Search/Equations.lean)

**Comparison.** Compare unscreened hybrid, full screening, and both short screens on the existing reset, Nat, and tree suites. Add three targets with a depth-two counterexample at `next (next stop)`. The reset and accumulator guard expose the nested pattern in their equations. The third function tests the input via a helper and leaves the nested pattern outside the accumulator function's equations. The fresh manifest and fixture were fixed before preflight, with digests `c8630050cc445cd790059c2c3566d13f8bca5ca67e6561661532170a844c1be6` and `d1f2b80ebee1ff8ae499b7726118ca323d5e61e66d0334ec77c90c4039fbe382`. [Reproduction commands](../benchmarks/README.md#choose-shorter-and-equation-directed-counterexample-probes)

| Depth-two false target | Unscreened heartbeats | Full heartbeats | Short heartbeats | Directed heartbeats | Directed invariants rejected |
| --- | ---: | ---: | ---: | ---: | ---: |
| Explicit reset pattern | 368,924 | 410,673 | 385,398 | 309,181 | 2 |
| Explicit accumulator guard | 363,779 | 405,512 | 380,275 | 304,719 | 2 |
| Reset hidden behind an input test | 401,980 | 443,501 | 418,905 | 420,100 | 0 |

These are median raw tactic heartbeats over three repetitions. For the two explicit patterns, the directed screen found a counterexample on its first ground instance for each orientation. It skipped both invariant induction trials and reduced total tactic work by about 16% relative to unscreened hybrid and 25% relative to the full screen. Neither shallow screen rejected an invariant on any of the three depth-two goals. All methods left the original false goals open. The helper control shows the limit of using constructor patterns from the accumulator function's own equations.

On the two earlier reset goals, directing the sample to the reset constructor cut the instance count from four to two. The short shallow schedule hit its cap on both list-reset orientations and therefore ran both induction trials. That proof used 118,191 raw heartbeats with the short shallow schedule, 65,177 with the full screen, and 50,676 with the directed schedule. Both original reset proofs remained available through fallback. All three screens still rejected both candidate orientations on the earlier false tree-weight and Nat-sum controls.

Across the six true folds whose invariants survived, the full screen added 22,281–24,870 raw heartbeats compared with unscreened hybrid. The short shallow screen added 8,937–15,095, and the directed screen added 9,379–15,545. The equation analysis added roughly 400–500 raw heartbeats over the short screen on those true folds. All four methods had the same original-goal coverage and certificate sizes, and all 32 proofs across 76 scored runs passed independent replay.

The Lean build and all 34 regression tests passed. The new regression verifies the three concrete depth-two counterexamples and checks that directed rejection preserves a proof of an original equality through fallback.

**Next experiment.** When an accumulator update branches on a helper and one branch erases the accumulator, inspect one layer of the helper's registered equations for candidate input patterns. Compare with the current directed and short shallow probes under the same budget on independently structured helper-guarded folds. This tests whether the extra inspection recovers missed counterexamples without restoring the full screen's cost on true goals.

## Phase 4 follow-up · Screen guarded accumulators using helper equations

**Hypothesis.** A helper call in a reset guard can hide a constructor pattern that would otherwise lead the directed probe to a counterexample. A single inspection of registered helper equations can recover the pattern without increasing the probe budget.

**Method.** Keep the directed schedule and its limit of two inputs at the nonidentity seed with 16,000 raw heartbeats per invariant. If one branch of a conditional erases the accumulator and the other retains it, inspect the helper in the guard or in an operand of a guard equality. Look for an argument that is syntactically the input or one of its subterms. Inspect at most four registered equations for the helper. Consider closed results that select the erasing branch, with fixed arguments checked where both sides are closed. Substitute the corresponding constructor shape into the input and ground its fields as before. The heuristic can propose a mismatched sample. The kernel check of the negated ground instance is required for rejection. The tactic does not recurse into helpers called by those equations. [Implementation](../Helianthus/Search/Equations.lean)

**Comparison.** Reuse earlier screen controls and add a numeric list-header guard, a two-argument Boolean tree guard that resets on false, a wrapper that hides the list header one level deeper, and a valid fold whose guard never resets. Freeze the definitions before preflight at `1276eb55b21ed8511a69807a98b43ee43b873b5265bbb4bd1d84be42fb4e58f5`. Preflight replaced an unavailable rewrite name and a deprecated conditional lemma for the valid fold. The scored manifest digest is `056a04fd0f7ad45fecaa9b4a5a8e71dbceebda86789e96be5a8fdb86681d4a19`. All methods receive the same rewrite list. [Reproduction commands](../benchmarks/README.md#inspect-one-layer-of-helper-equations-before-screening)

| Fresh target | Short shallow heartbeats | Directed heartbeats | Helper heartbeats | Invariants rejected by helper screen |
| --- | ---: | ---: | ---: | ---: |
| False list fold with numeric header guard | 615,681 | 616,894 | 421,572 | 1 |
| False tree fold with Boolean guard | 1,908,329 | 1,909,935 | 462,868 | 2 |
| False list fold with helper wrapper | 672,741 | 674,108 | 674,299 | 0 |
| True list fold with a guard that never resets | 59,790 | 60,236 | 62,588 | 0 |

These are median raw tactic heartbeats over three runs. On the tree fold, the helper screen recovered the nested shape from the equation that returns false and skipped both induction trials. On the numeric header it skipped one trial. The other orientation reached the probe cap and went to induction. Tactic work fell by 76% and 32% respectively relative to the directed screen. The one-layer limit left the wrapper case open with both induction trials still running. The valid guarded fold retained its proof and used 2,352 more heartbeats with helper inspection than with the directed screen.

On the previous depth-two control whose guard hid the reset, the helper screen rejected both orientations and cut work from 420,050 to 321,951 raw heartbeats. The two explicit-pattern controls kept their two rejections.

On the eight earlier true controls, the helper mode added 63–65 raw heartbeats relative to the directed screen. The three methods agreed on original-goal coverage, induction branch outcomes, and certificate sizes. All 33 successful invocations across 75 scored runs passed independent replay, and screening outcomes were stable across the three fresh repetitions.

The Lean build and all 35 regression tests passed. The new regression checks the two fresh ground counterexamples and verifies that rejection in the Boolean false branch preserves the original fallback proof.

**Next experiment.** For Nat addition and multiplication, retain the first checked ground counterexample and transport it to the opposite orientation with the matching commutativity theorem. Check the transported proof in Lean before rejecting the second candidate. Compare against independent probes on the numeric header case and true arithmetic folds, where the screen should still leave induction available. List append remains an orientation-sensitive control.

## Phase 4 follow-up · Transport Nat counterexamples by commutativity

**Hypothesis.** A checked counterexample to one Nat accumulator orientation can rule out the other at the same input and seed. Reusing that counterexample can avoid further ground reduction or a full induction trial.

**Method.** Keep the input, seed, and closed negation proof from the helper screen. To refute the opposite orientation, compose an assumed equality in that orientation with `Nat.add_comm` or `Nat.mul_comm` and apply the retained proof. The kernel checks the new negation of the exact ground instance. If the first probe hits its 16,000-raw-heartbeat cap, probe the other orientation before starting induction. A checked counterexample from that probe gets up to 6,000 additional raw heartbeats for transport back to the first orientation. Cache the second probe result to avoid repeating it when proof search continues. Append uses two independent orientations. [Implementation](../Helianthus/Search/Equations.lean)

**Comparison.** Compare the revised schedule with independent helper probes on the earlier helper, directed, reset, Nat, and tree families. Add a false product-versus-length goal and a true list-emission goal. The latter has a false prefix invariant and a true suffix invariant. The fresh manifest and definitions were fixed before preflight at `41f7971b5d2a23d8b49b58ee05b19561c539a68c14ea21976c01dd9105ffaf9e` and `e9e9fbcf423b14e9bca2dae766d9f2d3aa8dda4b38d8a14aa1d1aa95e96d9ab9`. Preflight exposed that the first header orientation reached its cap. Forward-only transport therefore left one induction trial, motivating the bounded lookahead. [Reproduction commands](../benchmarks/README.md#reuse-nat-counterexamples-across-accumulator-orientations)

| Target | Independent heartbeats | Transport heartbeats | Induction trials, independent → transport |
| --- | ---: | ---: | ---: |
| False list fold with numeric header guard | 421,585 | 121,179 | 1 → 0 |
| False tree fold with Boolean guard | 462,852 | 459,560 | 0 → 0 |
| False product-versus-length fold | 74,451 | 69,142 | 0 → 0 |
| True orientation-sensitive append fold | 1,127,294 | 1,127,370 | 2 → 2 |

The table gives median raw tactic heartbeats across three runs. On the header case, both methods tried two ground instances. Lookahead kept the successful check from the second orientation, and the transported proof then ruled out the capped orientation. Total tactic work fell by 71%. On the false tree and product folds, transport halved the number of ground instances tested and saved 3,292 and 5,309 heartbeats respectively. Both probes reached their cap on the append control. Independent induction found the suffix proof and every run recorded zero transports.

The commutativity variant checked 15 transports across the scored runs. It preserved the original fallback proof on the true additive reset goal, even though both strengthened invariants were false. On the six earlier true Nat and tree folds whose invariants survived, it added 131–135 raw heartbeats and retained the same proof routes. All 28 successful invocations across 62 runs passed independent replay. Proof coverage and certificate sizes agreed between the methods, and screen outcomes were stable across repeats.

The Lean build and all 36 regression tests passed. The new regression checks a transported additive counterexample, a concrete false product instance, and the distinction between the two append orientations.

**Next experiment.** Evaluate a retained counterexample's input in the original statement at the original identity seed. If that separate ground check fails, try to build a verified refutation of the quantified original goal. Compare with current fallback search on false list and tree folds and retain the true reset controls, where the nonidentity witness should reject only the strengthened invariant.

## Phase 4 follow-up · Recheck screened counterexamples against the original statement

**Hypothesis.** Invariant screening can produce inputs that falsify a universal equation in its original form, including inputs deeper than shallow constructor sampling reaches. A separate check is necessary because an off-identity seed can invalidate a strengthening of a true original.

**Method.** Given the negation of a closed universal equality with one input, use the same commutative invariant screen and lookahead to find an input. Substitute it directly into the original equality, leaving the seed and the order of the equality unchanged. Allow up to 16,000 raw heartbeats per original-instance probe. Lean checks the negation of the ground equation. Applying it to the universal hypothesis at that input proves the refutation. If the first witness fails to yield a refutation, a different input from the other orientation can still be checked. Duplicate inputs are skipped. The CLI exposes the tactic as the opt-in `accumulator-counterexample` solver and uses the existing independent proof export and replay. [Implementation](../Helianthus/Search/Equations.lean) · [CLI](../atp.py)

**Comparison.** Use the existing helper, directed, Nat, tree, reset, and commutativity manifests. The direct baseline tests up to four shallow constructor inputs against the original equation within 48,000 raw heartbeats. Score it and the invariant-guided method on the negated manifest statements. Score the existing screened induction fallback on the positive statements as a separate proof control. The runner verifies each successful proof against its exact polarity in a fresh Lean process. [Reproduction commands](../benchmarks/README.md#recheck-screened-inputs-against-the-original-equality)

The invariant-guided method refuted eight of nine distinct false originals. Direct shallow sampling refuted three. The five additional refutations were the guarded list header, guarded tree branch, and all three depth-two path cases. The one-layer helper wrapper stayed open for both methods. The three shallow counterexamples produced the same certificate sizes with either method.

| False original | Shallow raw heartbeats | Guided raw heartbeats | Guided certificate bytes |
| --- | ---: | ---: | ---: |
| Guarded list header | 21,748 (open) | 56,014 | 19,801 |
| Guarded tree branch | 11,409 (open) | 30,309 | 14,274 |
| Depth-two reset hidden behind a helper | 12,803 (open) | 24,355 | 10,833 |
| Nat sum versus length | 15,792 | 26,825 | 12,557 |
| Tree weight versus count | 15,970 | 26,962 | 14,325 |

The guarded header and tree measurements are medians of three repetitions. Guided search spent roughly 11,000 additional raw heartbeats on each of the three shallow refutations. The screened positive solver left the false originals open. Guided screening found an invalid invariant for both true reset targets, but in each case its single original-instance check yielded no refutation. The positive solver independently proved both reset targets and the other true controls. All 27 successful runs across 81 invocations passed independent replay. The CLI test also replayed the guarded header refutation from its certificate and separately from its Lean source.

The Lean build and all 38 regression tests passed.

**Next experiment.** Try a capped direct shallow probe before invariant-guided refutation and reuse completed ground checks between them. Compare the schedule with both standalone methods on shallow and deep counterexamples and on true reset controls. This addresses the extra guided work on easy false goals while retaining access to deeper witnesses.

## Phase 4 follow-up · Try shallow refutation before guided refutation

**Hypothesis.** A short direct probe can cover easy cases at shallow-search cost, leaving the guided method to target deeper counterexamples. Sharing conclusive original-instance checks can avoid repeated work when an invariant is false at an input that satisfies the original equation.

**Method.** Try at most two shallow inputs within 18,000 raw heartbeats. Continue with the existing invariant-guided search if neither refutes the claim. All three variants use the same original-instance decision procedure, which reduces the decision for the negated equality and asks the kernel to check a proof if it returns true. When the decision reduces to false, the staged variant remembers the input for this exact original equality. A later request to check the same input uses that result. Unknown outcomes do not enter the table. The standalone shallow method retains four slots and 48,000 raw heartbeats. The CLI exposes the combined schedule as `accumulator-counterexample-staged`. [Implementation](../Helianthus/Search/Equations.lean)

**Comparison.** Repeat the existing suite of shallow and guided refutations, with the screened positive solver also run on both reset controls. Add a late-singleton control comparing a sum with a sum that excludes twos. The first shallow witness is the fourth input, `[2]`. The new manifest and fixture were fixed before preflight at `0227092a96e0d114ce1406beae1c3f693f55491c091fdae3039e8d06839059b3` and `e463dadb2e9467bb3cc0500c88bfe792d73d299d760665e6575a0b1702db5d76`. Every refutation is replayed against the original negation. [Reproduction commands](../benchmarks/README.md#try-shallow-refutation-before-invariant-guided-refutation)

| False original | Full shallow heartbeats | Guided heartbeats | Staged heartbeats |
| --- | ---: | ---: | ---: |
| Guarded list header | 20,381 (open) | 58,573 | 68,339 |
| Guarded tree branch | 10,753 (open) | 31,945 | 40,984 |
| Sum excluding twos | 21,809 | 21,692 (open) | 29,251 (open) |

The table gives median raw tactic heartbeats over three runs. The staged route found both deeper guarded witnesses after the shallow pass. The full shallow method alone reached `[2]` on the new control. The shorter schedule stopped before that input and its guided stage found no witness there.

Staged and standalone guided search each refuted eight of ten distinct false goals. Full shallow search refuted four, including the new late singleton. Staging used the shallow route on all three previously shared shallow successes and added 61 raw heartbeats to each standalone shallow run. The five deeper refutations all used the guided route and paid an extra 6,736–9,766 raw heartbeats for the first stage. The methods that refuted the same goals produced certificates of identical sizes.

The cache skipped one repeated original-instance check on each true reset and on the orientation-sensitive append control. Each skipped instance had already reduced to true at the original seed. The two reset goals still proved with the screened positive solver. All 32 successful runs across 92 invocations passed independent replay, including 12 staged refutations. The CLI tests replayed certificates and generated Lean source from both opt-in refutation solvers.

The Lean build and all 39 regression tests passed.

**Next experiment.** Retain the shallow input list and resume its untried slots when guided search exhausts its budget. Measure whether this recovers the late-singleton witness while preserving the early shallow and deep guided routes. Record the extra cost on true controls under a separate cap for the final shallow pass.

## Phase 4 follow-up · Resume shallow refutation after a guided miss

**Hypothesis.** Retaining the shallow schedule can recover late shallow witnesses after guided search fails, with little effect on goals already settled by the first two stages.

**Method.** Start with the existing two shallow slots and their 18,000-raw-heartbeat cap. Save the generated inputs and advance the cursor when a check starts. Retain conclusive original-instance results across all stages. Run guided search as before. On a miss, resume the untried inputs through slot four under a separate cap of 12,000 raw heartbeats. A missing accumulator candidate also allows the final shallow pass. Any accepted ground counterexample must still prove the exact original universal negation and pass the same replay. The CLI exposes the experiment as `accumulator-counterexample-resumed`. [Implementation](../Helianthus/Search/Equations.lean)

**Comparison.** Use the earlier refutation manifests without changes. Repeat the late-singleton and helper suites three times and run each remaining suite once. Compare with two-stage search on all goals and with standalone full shallow search on the late-singleton case. Use positive search on both reset controls. [Reproduction commands](../benchmarks/README.md#resume-shallow-refutation-after-guided-search)

On the late-singleton goal, the resumed solver found `[2]` on each repeat. The final pass checked the two untried inputs using 9,770 raw heartbeats. Median total tactic work was 42,825 raw heartbeats, compared with 29,293 for the two-stage miss and 21,848 for the successful full shallow scan. The resumed proof had the same certificate size as the direct shallow proof.

Resumption refuted nine of ten distinct false goals, up from eight for the two-stage schedule. The earlier eight refutations kept their routes and certificate sizes. Total tactic work increased by 54 raw heartbeats on the three early shallow successes and by 137–142 on the five guided successes. The wrapped helper remained open.

The final pass ran on all ten true controls. It spent 4,895–8,676 raw heartbeats, increasing total tactic work by 5,121–8,893. Both reset goals remained provable by the positive solver. All 32 successful invocations across 65 runs passed independent replay. The CLI also replayed the saved certificate and Lean source for the late singleton.

The Lean build and all 41 regression tests passed. The new Lean regression reaches the late witness both with an accumulator candidate and with an ordinary list equality.

**Next experiment.** Test bounded helper-alias following when a guard calls a wrapper whose equation simply forwards its arguments to another helper. Keep the resumed schedule as the reference and include fresh direct and wrapped guards. This targets the remaining wrapper miss and measures whether one extra lookup affects useful shallow and guided routes.

## Phase 4 follow-up · Follow one forwarding equation in a guard

**Hypothesis.** A guard's constructor patterns can remain useful when its caller names a simple wrapper. Recognizing a forwarding equation should let the existing probe reach those patterns within the same budget.

**Method.** When the selected helper has a single registered equation, recognize a constant application that passes the same telescope variables once each in their original order. Inspect the forwarded helper's equations once, using the original call's argument positions and the same reset-branch criterion. Generate and check ground samples as before. The schedule retains its two invariant inputs at 16,000 raw heartbeats per orientation, the bounded commutativity check, and the resumed shallow tail. The forwarding equation selects a candidate input. The refutation proof still comes from checking the original equality at that input and applying the resulting negation to the original universal hypothesis. [Implementation](../Helianthus/Search/Equations.lean)

**Comparison.** Compare resumed and forwarding refutation on the previous helper, Nat, append, and late-singleton controls. The fresh tape suite uses a Boolean guard for a depth-three reset, with direct, one-wrapper, and two-wrapper forms. A separate true case wraps a guard that never resets. Run the positive solver on that suite as a proof control. Freeze the manifest at `f97e89f3d19a1c26e7f76e5ff7129c2982a4f87a44d3797138408e819cf6e229` and the fixture at `fd3eababfea885d458f63bd25ee6048b02f7321ebb4efe875c49a598699e54e8`. [Reproduction commands](../benchmarks/README.md#follow-one-forwarding-equation-in-a-guard)

| Fresh tape target | Resumed raw heartbeats | Forwarding raw heartbeats | Refutation result |
| --- | ---: | ---: | --- |
| Direct guard | 35,620 | 35,620 | Both refuted |
| One wrapper | 36,736 | 35,987 | Forwarding refuted |
| Two wrappers | 36,765 | 37,277 | Both open |
| True wrapped guard | 36,361 | 38,185 | Both open |

The table reports medians over three repetitions. The one-wrapper proof used the same depth-three input as the direct proof. Forwarding exposed it on the first invariant probe. The true wrapped control added 1,824 raw heartbeats and retained its independently verified positive proof.

The previously missed list-header wrapper refuted with `[0, 7]` in 69,203 median raw heartbeats. Its certificate was 10,958 bytes. Across the full comparison, forwarding refuted eight of nine distinct false goals, compared with six for resumption alone. Shared refutations kept their routes and certificate sizes. The only measurable work changes on shared outcomes were 1,824 additional heartbeats on the true wrapped tape case and 512 on the false two-wrapper tape case. All 33 successful invocations across 74 runs passed independent replay. The CLI test also replayed the certificate and generated Lean source for the list-header wrapper.

The Lean build and all 43 regression tests passed.

**Next experiment.** Freeze a validation suite built from independently authored recursive programs with separately checked true equations and counterexamples. Compare the resumed and forwarding solvers under the same caps, keeping the engineered wrapper controls for comparison. Measure whether forwarding helps outside the guard patterns used to design it before increasing its depth limit.

## Phase 4 follow-up · Validate refutation search on external recursive programs

**Hypothesis.** Refutation coverage on sourced recursive programs can reveal whether forwarding is useful outside the constructed guard controls and where failures come from other parts of search.

**Corpus.** Select four program families spanning an additive counter, a guarded optional index, a guarded array-backed prefix, and a tree traversal. Port OCaml 5.3.0's length and index loops over finite lists using mathematical Nat for their counters, with the index predicate fixed to equality with one. Specialize Lean 4.36.0's array-backed prefix routine to positive Nat elements, preserving its return of the original list on exhaustion. Encode SICP's empty, atom, and pair cases explicitly and implement the specified left-to-right fringe. The programs or specifications come from independent sources. Each paired true equation and false alternative is authored for this experiment. [OCaml list source](https://raw.githubusercontent.com/ocaml/ocaml/5.3.0/stdlib/list.ml) · [Lean list implementations](https://raw.githubusercontent.com/leanprover/lean4/v4.36.0/src/Init/Data/List/Impl.lean) · [SICP §2.2.2](https://web.mit.edu/6.001/6.037/sicp.pdf#page=176)

**Protocol.** Freeze the eight cases at manifest digest `f9b182a1c6c5c7d91265cbb57bde23bce69b4d3b513bf2de362967af3b968f1c` and the definitions at `c382878a1017ce656dd2c134fa686451db158beb54421114a7918921686e6dbe` before scoring. Check all eight labels with the isolated oracle at `6be62b8d6260fe382ef239e817553e208b363429657b0bc1d70907e628d2f048`. The oracle uses inductive proofs for the true equations and concrete Lean-checked counterexamples for the false ones. Validate the exact manifest statements and audit the oracle's axioms. Benchmark workers and replay import the definitions fixture. The oracle is outside both environments. Compare resumed and forwarding refutation with the existing caps and keep the screened positive solver as a proof control. Score the external suite three times and the earlier forwarding tape suite once. The solver digest is `7e26fb6839cd640c07f719c534bf191ece29f2159097ba1e3cf804db925f74cc`. [Oracle](../benchmarks/oracles/ExternalRefutation.lean) · [Reproduction commands](../benchmarks/README.md#external-programs-for-refutation-transfer)

| False equation | Oracle input | Both refuters | Median raw heartbeats |
| --- | --- | --- | ---: |
| Length equals sum | `[0]` | Early shallow refutation | 15,766 |
| First matching index equals matched value | `[1]` | Resumed shallow refutation | 30,391 |
| Positive prefix equals positive filter | `[0, 1]` | Open | 28,635 |
| Left-to-right fringe equals its reversal | `pair (atom 0) (atom 1)` | Open | 30,522 |

The resumed and forwarding solvers each refuted two of the four false originals. All external cases had identical routes, certificate sizes, and median tactic heartbeats across those solvers. The positive solver verified length and leaf count and left the true index and array-prefix equations open. The independent oracle verified all four true equations and all four false alternatives.

The sample contains no usable forwarding reset guard. The length loop has an unconditional additive update. Index search returns an optional result, the prefix routine uses an Array accumulator, and fringe has no explicit accumulator. The missed prefix refutation needs a list of length two. The missed fringe refutation needs a compound tree with unequal leaves. The shallow schedule exercises singletons and atoms on these inputs, so extending alias depth alone would leave both misses open. This public sample tests transfer across different program shapes and gives no estimate of the gain when suitable forwarding guards occur in external code.

On the engineered controls, forwarding again refuted the one-wrapper tape case and both solvers refuted the direct case. The two-wrapper case stayed open. All 21 successful runs across 80 invocations passed independent replay. Across the external repetitions, the resumed and forwarding refuters used identical raw tactic heartbeats for every matched run.

The Lean build and all 44 regression tests passed, including the manifest-to-oracle check at trust level zero.

**Next experiment.** Add a small constructor-depth-two probe after the existing shallow schedule and test whether it reaches a mixed two-element list and a tree with unequal leaves. Compare with the frozen schedule on both external misses, the earlier late singleton, the guarded tape controls, and the true equations. Measure the cost on goals that remain open.

## Phase 4 follow-up · Probe depth-two constructor inputs

**Hypothesis.** Filling recursive fields with small constructor values and varying choices across field positions can expose mixed compound witnesses without slowing goals that already close in the shallow or guided stages.

**Method.** Append a stage to the forwarding schedule with a cap of 18,000 raw heartbeats and at most four additional inputs. Use the saved shallow list and select its first two nonnullary values for direct recursive fields. Use zero and one as Nat field values, and nullary constructors for other field types. For each root constructor with a direct recursive field, produce two variants by rotating each field's choices by its position. Interleave those variants across root constructors and skip duplicates and existing shallow inputs. Reuse completed original-instance checks. A candidate only refutes a goal when Lean checks the ground disequality and its application to the original universal hypothesis. [Implementation](../Helianthus/Search/Equations.lean)

**Comparison.** Score the previous external suite over three repeats and the late-singleton and forwarding tape controls once. The manifests, reference oracle, and early search stages are shared. The external manifest digest remains `f9b182a1c6c5c7d91265cbb57bde23bce69b4d3b513bf2de362967af3b968f1c`. The two misses motivated the probe so this is a follow-up on a known corpus. The CLI exposes the experiment as `accumulator-counterexample-depth-two`. [Reproduction commands](../benchmarks/README.md#probe-depth-two-constructor-inputs)

| False external equation | Forwarding raw heartbeats | Depth-two schedule raw heartbeats | Route |
| --- | ---: | ---: | --- |
| Length equals sum | 15,766 | 15,766 | Shallow |
| First matching index equals matched value | 30,391 | 30,391 | Resumed shallow |
| Positive prefix equals positive filter | 28,635 (open) | 43,148 | Depth two |
| Left-to-right fringe equals its reversal | 30,522 (open) | 51,156 | Depth two |

The depth-two probe used its first input in each new refutation. Checking `[0, 1]` used 9,241 raw heartbeats in the final probe and yielded a 9,622-byte certificate. Checking `pair (atom 0) (atom 1)` used 13,034 and yielded a 9,688-byte certificate. The new schedule refuted all four false external equations. The two earlier shallow successes kept their routes, proof sizes, and tactic heartbeats.

The four true external equations each received two extra ground checks and stayed open on the refutation side. Total work increased by 7,858–14,750 raw heartbeats on them. The true tape case added 14,865 and the still-open depth-three two-wrapper case added 15,360. The earlier direct and one-wrapper tape proofs and the late singleton kept their previous routes and certificate sizes. The direct tape proof added two raw heartbeats. The other two used the same tactic work. All 24 successful runs across 58 invocations passed independent replay, and the CLI replayed both the compound list witness certificate and its generated Lean source.

The Lean build and all 46 regression tests passed.

**Next experiment.** Return to positive proof search on the true array-backed prefix equation. Test whether the prover can infer a relation between the original input, the array accumulator's list view, and the remaining suffix. Compare with the current fixed and inferred induction tactics on the known prefix control and fresh array-backed loops. This addresses a proof gap exposed by the external suite.

## Phase 4 follow-up · Infer relational array prefix invariants

**Hypothesis.** A buffer-view equality can handle an array-backed list loop that returns `out.toList` on exhaustion. If the loop returns the original list on exhaustion, recording how the original decomposes into the buffered prefix and remaining suffix should close the same induction proof.

**Method.** Unfold one wrapper equation and locate the empty array and input list among the helper's arguments. Inspect up to eight helper equations for an empty-suffix return and a recursive call that consumes the head and performs `out.push head`. Quantify over the buffer and induct on the suffix. The candidate equality compares the helper's result to `out.toList ++ spec suffix`. When a separate original input is returned at the base case, add `original = out.toList ++ suffix`. The inductive step transports this equality to the pushed buffer by `Array.toList_push` and associativity of append, then applies the induction hypothesis at that buffer. Bounded simplification and at most one guard split per branch check the remaining equations. The final proof instantiates the empty buffer and discharges the initial premise by reflexivity. [Implementation](../Helianthus/Search/Equations.lean)

**Comparison.** Keep the eight previous statements unchanged and freeze the three fresh cases at `fb0e5c50557c497eae20a64b4437b9a5f3e23fd4c86a7aa89371adf5a10465f7`. The fresh module digest is `1b2e22d155597dc345a976cc2527ed3be42e7999fb84bf29ed5b33982059ebb5`. It includes a polymorphic full traversal, a guarded prefix that returns the buffer view, and a false filter alternative. The separate oracle at `2694c9c97f244b888a700c6f9b1ed92b0fc21d36a96087a478469d77bd77c0c2` proves the manifest's exact labels and is outside the search and replay imports. Compare fixed induction with simplification and FIFO, the earlier hybrid accumulator solver, the array-view-only ablation, and the relational solver. Both new variants use the same fixed FIFO fallback. Run the known suite once and the fresh suite three times and replay each successful certificate independently. The runner provides the induction variable and permitted rewrite rules. [Fresh manifest](../benchmarks/data/equational-array-prefix-validation.json) · [Oracle](../benchmarks/oracles/ArrayPrefix.lean) · [Reproduction commands](../benchmarks/README.md#infer-array-prefix-invariants)

| True target | Fixed simp | Fixed FIFO | Hybrid accumulator | Array view only | Relational array prefix |
| --- | --- | --- | --- | --- | --- | --- |
| OCaml length | Open | Open | Proved | Open | Open |
| OCaml first matching index | Open | Open | Open | Open | Open |
| Lean-derived positive prefix | Open | Open | Open | Open | Proved |
| SICP leaf count | Proved | Proved | Proved | Proved by fallback | Proved by fallback |
| Fresh polymorphic copy | Open | Open | Open | Open | Proved |
| Fresh guarded prefix, reversed goal | Open | Open | Open | Proved | Proved |

The retained-original tests needed the decomposition premise in the inferred invariant. The fresh guarded loop needed the buffer view alone and used the same proof in both variants. On the polymorphic copy, simplifying with the shape premise too early rewrote the original argument and hid the specialized induction hypothesis. Applying that hypothesis before general simplification closed the branch. A separate human-written oracle proves the copy by tracking only its return value, so the premise is specific to this tactic's candidate equality.

The relational proofs for the known prefix and fresh copy used 315,856 and 73,502 raw tactic heartbeats and produced 196,807- and 66,492-byte certificates respectively. The fresh guarded prefix used 229,433 raw heartbeats and a 160,971-byte certificate with either variant. Fresh proof work and certificate sizes agreed across all three repetitions. On the tree control, recognition added 1,070 heartbeats to the fixed FIFO proof and left its certificate size at 22,463 bytes. All five false equations remained open on the positive side. All 16 successful invocations across 85 runs passed independent replay. The equational solver digest was `33d0ba66e7eb03842d61c382e031fb3dcd3b756d60ad68f3e710731b99e6b7f7`.

The tactic handles an initially empty array and recognizes a direct push in a tail-recursive list step. Its candidate keeps other helper arguments fixed. It covers the constructed validation shapes and the one known external prefix, under the supplied equations and a single guard split per branch. The hybrid still covers the additive counter, so the two approaches address different representations. No protected test cases were used.

The Lean build and all 48 regression tests passed, including the fresh manifest's oracle audit and the direct comparison with the array-view-only tactic.

**Next experiment.** Try lifting the additive accumulator invariant through `Option.map` for the remaining true OCaml index equation. Test the `none` and `some` branches separately and compare against fixed and hybrid induction on the existing case and fresh optional-result loops. This investigates a different result representation on a failure already exposed by the external corpus.

## Phase 4 follow-up · Infer offsets through optional results

**Hypothesis.** A list loop that carries an additive index and can return `none` needs an induction invariant that shifts the payload of `some`. Composing those shifts directly may take less work than splitting on the reference loop's recursive result.

**Method.** For equalities over `Option Nat`, inspect both sides and allow one wrapper equation. Look for a zero argument and check up to eight helper equations for an empty list that returns `none` and a recursive call on the tail that updates the counter by successor or addition. Generalize the offset and compare the loop call to `Option.map (offset + ·)` of the reference result. Induct on the list and allow one split on a guard. The fusion variant simplifies nested maps through `Option.map_map` and normalizes Nat addition. The case-splitting variant uses the same invariant and arithmetic rules. It explicitly splits the tail result into `none` and `some` when a branch stays open. Both apply the resulting proof at zero and simplify the identity map. Each simplifier invocation allows at most 512 steps. [Implementation](../Helianthus/Search/Equations.lean)

**Protocol.** Compare both variants with fixed induction using simplification or FIFO rewrite search and with the hybrid accumulator solver. Both variants share the fixed FIFO fallback. Run the known external suite once and the fresh suite three times, with separate certificate replay. Keep the prior external manifest unchanged. Freeze the fresh manifest at `92db3d7eab1443ef55aad299c19044cfa0ef5e0651f03d455606b91c5bcc5095` and the fixture at `c4e5df9b6aff10200c47baaf252ad6f63bd70229a5e2a92b7e3fcbb78f9c9473` before scoring. The separate Lean oracle at `392571a45ef19a74e476d3cdbe169bca7addcae228966473fd5483c709f2163b` checks the manifest's labels and witnesses. Its declarations are outside both search and replay imports. [Fresh manifest](../benchmarks/data/equational-option-offset-validation.json) · [Oracle](../benchmarks/oracles/OptionOffset.lean) · [Reproduction commands](../benchmarks/README.md#infer-offsets-through-optional-results)

| True target | Fixed simp | Fixed FIFO | Hybrid accumulator | Offset cases | Offset fusion |
| --- | --- | --- | --- | --- | --- |
| OCaml length | Open | Open | Proved | Open | Open |
| OCaml first matching index | Open | Open | Open | Proved | Proved |
| Lean-derived positive prefix | Open | Open | Open | Open | Open |
| SICP leaf count | Proved | Proved | Proved | Proved by fallback | Proved by fallback |
| Fresh two-slot search with arbitrary predicate | Open | Open | Open | Proved | Proved |
| Fresh one-based first-false search | Open | Open | Open | Proved | Proved |

| Inferred proof | Case split raw heartbeats | Fusion raw heartbeats | Case split certificate bytes | Fusion certificate bytes |
| --- | ---: | ---: | ---: | ---: |
| OCaml index | 274,526 | 220,667 | 196,461 | 191,599 |
| Two-slot search | 301,002 | 227,213 | 231,154 | 226,958 |
| One-based search | 297,330 | 226,918 | 245,365 | 241,488 |

The fresh results are medians over three repetitions. Certificate sizes agreed across all repetitions. The one-based proof's raw heartbeat counts varied by two for each tactic. Median tactic time fell from 94 to 87 ms on the two-slot search and rose from 96 to 111 ms on the one-based search. The external index run used 108 ms for case splitting and 85 ms for fusion.

The nested maps encode a shift by the recursive step and then by the offset. Composition combines them into the same sum used by the helper, so the fusion proof can keep the tail result abstract. This saved about 20–25% of tactic heartbeats and reduced certificate size by about 2%. The first implementation constructed the shift as a direct `Nat.add` application. This left goals such as `some offset = some (Nat.add offset 0)` open under the supplied simplifier rules. Building the motive with the same overloaded `+` syntax as the source equations exposed those redexes to the existing lemmas.

The fresh off-by-one control stayed open and cost a median 651,395 raw heartbeats with fusion and fallback. Fixed FIFO alone used 321,123. On the unrelated tree proof, recognition added 954 raw heartbeats to the fixed FIFO proof and preserved its certificate size. The extra induction attempt therefore matters most on goals that match the recognizer and fail later.

The recognizer is limited to `Option Nat`, a zero-seeded counter, and a direct tail call with a visible additive update. The solver receives a focus variable and rewrite rules. The known target informed the design, and the two independently checked fresh loops are constructed validation cases. No protected test cases were used. All 20 successful proofs from 85 runs passed independent replay. All five false controls stayed open on the positive side. The solver digest was `0e50eafc4b864a2c48f9727594f3fac34020889de17c56ae77c5f3830f750303`.

The Lean build and all 50 regression tests passed, including the fresh oracle audit and the direct comparison of both tactics on the OCaml index goal.

**Next experiment.** Test a shape-based dispatcher for plain accumulators, array-backed prefixes, and optional indices. Compare it with a fixed-order portfolio using the same solvers and budget on the frozen mixed suites. Measure proof coverage and work on false or open goals as well as successes, and run fixed induction once when the selected approach leaves the goal open.

## Phase 5 · Equational invariants and bounded refutation

**Frozen scope.** Analyze the Lean 4.36.0 equational solver at SHA-256 `0e50eafc4b864a2c48f9727594f3fac34020889de17c56ae77c5f3830f750303` and runner at `bc11c878481470fbb08b1147614162d30ec27296861c631aa28f50d109692abd`. The external, array-prefix, and optional-index manifests retain their recorded Phase 4 digests. Scope covers plain accumulator induction and its FIFO fallback, the array and option extensions, and the refutation schedule through depth two. The new theory module states the mathematical fragments independently of the tactic code. Benchmark search and replay continue to use their existing explicit imports. [Lean theorems](../Helianthus/Theory/Equational.lean) · [Frozen solver](../Helianthus/Search/Equations.lean) · [Runner](../benchmarks/run.py)

### What the invariant schemes prove

| Scheme | Sufficient equations in the Lean model | Result |
| --- | --- | --- |
| Plain accumulator | The empty loop returns its seed. Each step combines the seed with the current contribution. The reference puts that contribution before the tail result. The operation is associative with the relevant identity laws. | The loop equals `combine seed (spec xs)` for every seed. A left identity discharges the original seed. Flipping the operation gives the corresponding reversed scheme. |
| Array prefix | A retained element is pushed and recurses on the tail. A rejected element returns the buffer view. The empty branch agrees with the view whenever `original = out.toList`. | If `original = out.toList ++ xs`, the helper returns `out.toList ++ xs.takeWhile keep`. The premise is preserved by a push and is immediate at the original input and an empty buffer. A helper whose empty branch always returns `out.toList` needs no decomposition premise. |
| Optional offset | Both searches return `none` on the empty list and share an element-dependent test. A hit returns the helper offset plus the reference payload. A miss adds the same stride that the reference applies to its recursive result. | The loop equals `(spec xs).map (offset + ·)` for every offset. The two shifts compose by associativity, while `none` is preserved. At zero the map is the identity. |

The array premise is equivalent to the needed base equality when the suffix is empty and the actual return is `original`. Quantifying over an arbitrary buffer without the premise would require that same original list to equal every buffer view. The premise works because it tracks a relation that the loop preserves. For the optional loop, `map (offset + ·) (map (stride + ·) r) = map ((offset + stride) + ·) r` works with an abstract tail result `r`; the theorem covers both optional constructors uniformly. The plain list model captures the associativity behind the inferred motive. The tree and Nat recursor implementations have separate branch proofs and fall outside this particular list theorem. [Invariant and projection theorems](../Helianthus/Theory/Equational.lean)

### Soundness and coverage

Recognition proposes a motive. The proof uses Lean's recursor, checked proofs of all branches, and a separate application at the seed. Wrapper equalities and reversed goals use transitivity and symmetry. The FIFO route transports fully instantiated equalities through typed application contexts, then composes paths at a common expression or a checked conversion. Screened failures use kernel-checked ground disequalities. A witness against an off-identity invariant licenses rejecting that invariant. It becomes an original refutation only after a separate check gives `lhs input ≠ rhs input` at the original seed. Then `fun h => different (h input)` proves the original universal negation. The true reset controls illustrate the distinction. Standalone benchmark replay checks the resulting term against the original goal and audits its axioms. [Proof construction](../Helianthus/Search/Equations.lean) · [Reset controls](#phase-4-follow-up--screen-inferred-invariants-with-concrete-counterexamples) · [Independent replay](../benchmarks/protected.py)

The model theorems cover every input satisfying their displayed hypotheses. This is a sufficiency result for the proof schemes. Executable success also requires recognition, appropriate supplied equations, and closing the generated branches within budget. The array and option recognizers inspect at most eight helper equations per candidate and allow one wrapper unfold. The array route requires an empty seed, a direct push, and a suffix argument. It keeps other arguments fixed. The option route requires a visible zero seed and a direct additive or successor update on a list-tail call. A checked diagnostic proved `firstIndexAux xs 1 = (firstIndex xs).map (1 + ·)` with the model while the frozen tactic rejected the nonzero seed. Other recognizable calls can fail during branch solving, as the off-by-one control does. Fixed FIFO can miss existing paths through its limits, restrictions on matching and congruence, or failure to try the right conversion pair. None of these failures establishes falsity.

The formal refutation model shows that any finite list of Nat probes can miss a false universal equality. Place the only exception above the maximum sampled value. In a checked diagnostic, `equations_refute_accumulator_depth_two` leaves `¬ (∀ n : Nat, (if n = 3 then 1 else 0) = 0)` open. Its shallow Nat inputs are `0`, `1`, and `2`, the expression provides no accumulator guidance, and the depth-two constructor stage skips Nat. A checked witness at `3` refutes it. On inductive types, sampling uses the available constructors and small fields. Indexing, free parameters, missing closed field values, deeper witnesses, and expensive or unavailable decidability can all limit coverage. The theorem about finite probes applies to sampling alone. The diagnostic exhibits a miss of the frozen combined schedule. [Finite-probe theorem](../Helianthus/Theory/Equational.lean) · [Sampler](../Helianthus/Search/Equations.lean)

### Termination, cost, and memory

- **Induction and simplification.** The list schemes generate two constructor cases independent of input length. For the binary-guard model they allow at most one guard split per constructor case. The explicit option variant can split each remaining recursive-case goal once more. The fusion variant simplifies the composed shift on a symbolic payload. Each main branch simplifier call in the array and option tactics has a 512-step cap. This bounds the scheduled branch work in units of simplifier steps, with recognition, conversion, elaboration, and proof checking charged separately. A simplifier step can still traverse or build a large expression. The plain hybrid tries at most two orientations and caps each branch's first simplifier attempt at 32,000 raw heartbeats before restoring the branch for FIFO. The runner supplies an enclosing Lean heartbeat limit and process timeout.
- **FIFO rewrite fallback.** Per branch, the queue holds up to 128 states, paths extend up to six edges, and the loop attempts at most 768 matches. The extra conversion check stores up to 64 tested pairs and takes up to 4,000 raw heartbeats per probe, limited by the enclosing budget. With `R` indexed rule orientations, `Q` queued states, `L` application positions per expanded state, and `T` attempts, the FIFO variant has `O(R + QL + TQ)` bookkeeping operations under unit-cost head keys, hashing, and peer tests. The peer scan accounts for `TQ`. Matching, reducing, and building congruence proofs carry their actual costs. The index, queue, current positions and frames, and tested pairs retain `O(R + Q + L + 64)` entries. Expression nodes, frame spines, and accumulated proof terms take additional space. The cap on generated term size bounds queued expressions by `max(256, 2 × largest endpoint node count)` nodes each, with possible sharing. The term cap does not bound temporary terms or the exported proof.
- **Refutation.** The depth-two schedule tries up to two early shallow inputs, resumes within the first four, and offers up to four compound inputs. The corresponding stage budgets are 18,000, 12,000, and 18,000 raw heartbeats. Guided probes have their own limits and recheck retained witnesses against the original goal. Constructor enumeration inspects up to four heads at each queried type. Compound roots have at most six fields and at most two variants. The reuse table stores inputs that passed the original equality check. Ground tests can still allocate reduced terms and proof terms of varying sizes. Exhausting the schedule leaves the goal open. [Search and budget implementation](../Helianthus/Search/Equations.lean)

**Empirical cost.** The plain hybrid used 70% fewer raw heartbeats and 28% more certificate bytes across three weighted-tree successes. The array scheme gained three proofs on the compared public cases. Optional fusion used about 20–25% fewer tactic heartbeats than explicit splitting across its three shared proofs, with mixed elapsed time. On the fresh false off-by-one goal it roughly doubled the work of the fixed FIFO route. The compound refuter preserved the early external refutations and recovered two misses while adding ground work on true and still-open cases. These are comparisons on specific validation workloads. An average cost for general mathematical input would need a workload distribution and broader data. [Hybrid](#phase-4-follow-up--try-simplification-before-fifo-on-accumulator-branches) · [Array](#phase-4-follow-up--infer-relational-array-prefix-invariants) · [Option](#phase-4-follow-up--infer-offsets-through-optional-results) · [Refutation](#phase-4-follow-up--probe-depth-two-constructor-inputs)

**Theory checks.** `lake env lean -t 0 -DwarningAsError=true Helianthus/Theory/Equational.lean` checks the theory independently of the search modules. An axiom audit found only `propext` and `Quot.sound` among the ten theorems. The executable boundary diagnostics also checked at trust level zero. The Lean build and all 50 regression tests passed.

**Disposition.** The retained equational methods are ready for a bounded integration experiment. Their joint coverage and scheduling cost remain to be measured. Keep the proposed dispatcher in that round, with a fixed-order comparison and work on false and open goals alongside proof coverage. Park deeper guard unfolding, larger witness shapes, and nonzero-seed tactic support. Reopen a parked extension when an independently authored failure family or mixed-portfolio measurements show a recurring gap attributable to it. The next discovery cycle can pursue a different gap, such as deterministic premise selection for finite-set proofs via membership and extensionality, where remaining obligations can become candidates for verified sufficient conditions.

## Phase 3 · Select premises for finite-set inclusions

**Capability gap.** In a context with many set inclusions, the relevant proof can depend on a small chain and on joining separate obligations for a union. Test whether a search on the inclusions can avoid instantiating element-level implications across unrelated parts of the context. The initial presentation is `List α`, with `⊆` for inclusion, `++` for union, and `∀ x, x ∈ a ↔ x ∈ b` for equality by membership. This lets the pilot use Lean's existing membership lemmas and pinned toolchain.

**Candidate.** Index local proofs of `a ⊆ b` by `b`. Build an index of append terms in the goal and the inclusion premises, descending into the operands. Starting from the facts `target ⊆ target` and `[] ⊆ target`, propagate through reachable incoming edges using transitivity. If `a ++ b` is reached, each operand is included in the target. If both operands are reached, publish a proof for their append. Queue each expression once and process it in discovery order, with stable local-premise order and left operand before right. Stop once the source is reached. Membership equivalence uses two such searches and combines the proofs at an arbitrary element. The indexing and activation pattern follows earlier demand-driven Horn work. Here the enabled facts and the union rule are derived from a goal about sets. [Prototype](../Helianthus/Search/FiniteSet.lean) · [Horn analysis](#demand-driven-horn-proof-search)

**Decision rule.** To advance to validation, the prototype should prove the clean chain and intermediate union, prove the noisy chain through the same relevant subset of premises, and show a work advantage on the noisy case over normalized Aesop and Grind or solve a case they leave open. The noisy comparison isolates work in a disconnected portion of the context. It does not predict behavior on dense, reachable premises. Retain the approach after the next round only if it preserves useful coverage on family-disjoint cases and reduces proof work or adds coverage under the same budget. Park it if results depend on disconnected synthetic noise and no independent workload shows a benefit. New set operations, relevance ranking in dense graphs, and partial-result extraction are different hypotheses for later rounds.

**Pilot protocol.** Compare the prototype with Aesop and Grind after the same introduction of local premises and baseline normalization by `List.subset_def` and `List.mem_append`. Score two repetitions with independent certificate replay. The development cases include a clean and noisy pair, an intermediate union, cyclic premises, extensional union equality, a false converse, and an independently proved filter inclusion outside the prototype's vocabulary. The manifest was set at `dd37dbece29137a0697eb090f4ca8e394ec1ec7091aa4a874f5aa453e663e620` before scored runs. During preflight, standard instance projections required default definitional equality in the recognizer, and the shared normalization needed its unused-lemma linter disabled for cases without append. The scored statements stayed fixed. [Manifest](../benchmarks/data/finite-set-development.json) · [Reproduction commands](../benchmarks/README.md#select-premises-for-finite-set-inclusions)

| Development goal | Selector raw heartbeats | Normalized Aesop | Normalized Grind |
| --- | ---: | ---: | ---: |
| Clean chain | 10,923 | 268,107 | 78,774 |
| Chain with 16 unrelated inclusions | 27,273 | 3,282,331 | 346,369 |
| Inclusion through an intermediate union | 13,749 | Open | 89,033 |
| Membership equivalence of reordered unions | 17,169 | 75,692 | 56,240 |
| Chain with a cycle | 9,276 | 160,736 | 76,065 |
| Filter inclusion | Open | 122,935 | 89,471 |
| False converse of inclusion | Open | Open | Open |

The table reports medians rounded to whole raw heartbeats for proofs. The selector reached five sets and examined three local premises for both the clean and noisy chain. Indexing the 16 extra premises raised its tactic work, since the index still reads all local inclusions. The noisy proof used about 1/120 of Aesop's and 1/13 of Grind's raw heartbeats. Median tactic times were about 8, 411, and 59 ms respectively. The selector's certificates were smaller on every shared success. All 32 successes from 42 invocations replayed independently. The selector proved five of the six true statements, as did Aesop on a different subset. Grind proved all six. The selector's work and certificate sizes agreed across both repetitions. [Raw runs](../results/finite-set-phase3.jsonl)

**Limits.** Search uses syntactic keys, local inclusions, and append structure. Filter, intersection, difference, and general set-expression normalization fall outside this fragment. On the filter control the tactic reached only the target and `[]`. Lean independently proves the inclusion with `List.filter_sublist`. A concrete counterexample rejected the false converse at `[]` and `[1]`. When search exhausts it leaves the goal open. Extracting and verifying a useful missing inclusion remains a separate research question. Independent transfer and speed on other workloads remain to be measured. [Fragment regression](../benchmarks/test_finite_set.py)

The Lean build and all 51 regression tests passed. The prototype source digest was `15609ccdbc0b01308df06c0a17fa793ed067fadaee4c1edbb84217eb5a819121`.

**Disposition.** The pilot met the gate for Phase 4. For the first validation experiment, freeze independently authored set-membership specifications by family. Include chains with both disconnected premises and distracting premises attached to a reached target. Compare the same three solvers under one budget and measure how the selector's work changes when irrelevant premises lie inside its reachable graph.

## Phase 4 · Validate finite-set selection with connected premises

**Hypothesis.** The selector's savings transfer to independently sourced append-inclusion specifications. Connecting distractors to a reached target should increase the number of premises searched, even when the useful proof remains the same.

**Protocol.** Keep the Phase 3 tactics and baseline normalization. Adapt four Coq 8.18 lemmas. `incl_appr` gives inclusion under right-side padding, `incl_app_app` gives pairwise inclusion under append, `in_rev` gives membership preservation by reversal, and `incl_cons` adds a known member to an included list. In the Lean statements, add an empty append to the first, swap the target components in the second, embed the reversal under append in the third, and append two included lists under the cons in the fourth. The last two are true controls that exercise operations beyond the selector's structural append vocabulary. Add a false converse of the first family. The three authored chain controls isolate the effect of connecting 12 irrelevant leaf inclusions through a hub. Keep the order of the two useful edges and of all distractors fixed in the noisy pair. Run two repetitions with the same heartbeat limit and independent replay. [Coq 8.18 list library](https://docs.rocq-prover.org/v8.18/stdlib/Coq.Lists.List.html) · [Reproduction commands](../benchmarks/README.md#transfer-and-connected-premise-controls)

The validation manifest was frozen at `066f600f8fc6577a94701f83334fb2b76c7ba5b4e89900c21e7ebbb4b50e55ae`. Its families and IDs are disjoint from the unchanged development manifest at `dd37dbece29137a0697eb090f4ca8e394ec1ec7091aa4a874f5aa453e663e620`. The selector's source digest remains `15609ccdbc0b01308df06c0a17fa793ed067fadaee4c1edbb84217eb5a819121`. The oracle at `6cb14a9e400cbb297236ec977beaa9d05bdbf201ddde4fbc2aba2ed0e5d92dc6` checks the labels against the exact manifest and is outside the benchmark search and replay imports. [Manifest](../benchmarks/data/finite-set-validation.json) · [Oracle](../benchmarks/oracles/FiniteSetTransfer.lean)

| Validation goal | Selector raw heartbeats | Normalized Aesop | Normalized Grind | Selector premises visited / indexed |
| --- | ---: | ---: | ---: | ---: |
| Right-side padding | 14,698 | 101,036 | 64,034 | 1 / 1 |
| Swapped append | 16,772 | 268,552 | 77,570 | 2 / 2 |
| Reversal under append | Open | 243,649 | 61,233 | 0 / 0 |
| Cons with known membership | Open | 577,325 | 118,635 | 2 / 2 |
| False converse of padding | Open | Open | Open | 0 / 1 |
| Clean chain | 8,505 | 107,983 | 59,210 | 2 / 2 |
| Disconnected hub | 21,726 | 2,795,821 | 267,088 | 2 / 15 |
| Hub connected to the target | 40,184 | 3,606,936 | 269,581 | 15 / 15 |

The table reports medians for successful proofs, rounded to the nearest whole raw heartbeat. The selector proved two of four true Coq-derived goals and all three chains. Both normalized baselines proved all seven true goals, and all three left the false converse open. On the two sourced append proofs, the selector used about 22–23% of Grind's work and 6–15% of Aesop's. Both misses were outside the structural vocabulary. Reversal leaves an opaque list expression in the graph. The cons goal needs the explicit membership premise and a rule connecting it to inclusion of a cons cell. [Scored runs](../results/finite-set-phase4-transfer.jsonl)

Changing only the attachment increased the selector's work by about 85%. It visited 15 premises and reached 17 sets with the connected hub, compared with two premises and four sets with the disconnected hub. The two checked terms each had 307 proof nodes, and the certificates were 10,536 and 10,537 bytes. The connected selector used about 15% of Grind's raw heartbeats and 1.1% of Aesop's. Median tactic time for the connected case was about 10 ms for the selector, 49 ms for Grind, and 422 ms for Aesop. The experiment isolates one kind of reachable noise under the specified premise order. Other graphs and orderings can change how far the queue runs before reaching the source.

All 38 successes across 48 invocations passed independent replay. The selector's work, outcome, and certificate sizes agreed across both repetitions. None of the scored cases used the protected split. The runner digest was `35b1b2800f2ceb260942a57e14977fa5e27fe0173fb5cf2935154abc82967b83`.

The Lean build and all 52 regression tests passed, including the validation manifest's exact statement and axiom audit.

**Review after experiment one.** The unchanged core transferred within the append fragment and the connected control identified a concrete cost of demand-driven scheduling. Move the retained append selector to Phase 5. Formalize the closure rules over the finite graph of recognized expressions, relate ordinary exhaustion to completeness for those rules, and bound work in terms of indexed premises and the portion reached before success. Treat cons and reversal coverage and deferred proof construction as separate hypotheses to revisit after theory.

## Phase 5 · Finite-set closure and search cost

**Frozen scope.** Analyze the append-based finite-set tactic at SHA-256 `15609ccdbc0b01308df06c0a17fa793ed067fadaee4c1edbb84217eb5a819121` and the runner at `35b1b2800f2ceb260942a57e14977fa5e27fe0173fb5cf2935154abc82967b83`, on Lean 4.36.0. The development and validation manifests retain the Phase 4 digests. The Lean theory studies the graph extracted from the goal and local context. The argument from the executable queue to the model follows the source control flow. [Lean theory](../Helianthus/Theory/FiniteSet.lean) · [Frozen implementation](../Helianthus/Search/FiniteSet.lean)

### Soundness and completeness of the extracted graph

A vertex is a recognized list expression for the goal's element type. An inclusion premise is an edge from its left side to its right side. An append record identifies the whole and its two operands. With a fixed target `t`, publishing a vertex `v` asserts `v ⊆ t`. The seeds are `t` and `[]`. From a reached right side, transitivity publishes the corresponding predecessor. Reaching an append publishes both operands by the two inclusions into the append. Reaching both operands publishes the append via `List.append_subset`. The executable tactic builds a Lean proof at each publication. The `Derives.list_subset` theorem proves soundness for any interpretation by lists respecting the empty node, inclusion edges, and append records. Two directional proofs give an elementwise equivalence. [Soundness theorem](../Helianthus/Theory/FiniteSet.lean#L116)

The model also characterizes what can follow from those records. Give one abstract element a membership truth value at each vertex. Require absence from the empty vertex, preservation along inclusion edges, and disjunction at each append. A source is derivable exactly when every such interpretation transfers membership from the source to the target. For the reverse implication, take the complement of the derivable vertices as the membership assignment. Closure makes this satisfy all inclusion and append records. An absent source is assigned membership and the target is assigned absence. The same construction gives a one-element countermodel using any closed set that omits the source. The Lean model proves the countermodel for the recorded constraints. Additional facts in the original Lean context, such as `List.mem_reverse`, may rule it out as an interpretation of the original problem. [Entailment and countermodel](../Helianthus/Theory/FiniteSet.lean#L86)

### What ordinary exhaustion establishes

Each publication adds a witnessed vertex to the map and appends it to the queue exactly once. At ordinary exhaustion every published vertex has been popped. Thus incoming inclusion edges and the child rules for reached append nodes have been processed. If both operands of an append were published, the callback at the later pop sees both in the known map. This also covers a repeated operand. Every graph rule with satisfied premises has therefore published its conclusion. Lean proves that a set with these closure and witness properties equals the derivable set. The proof treats the properties as assumptions, and the queue argument above is a source-level analysis of how they arise. Early success needs only the witness. A heartbeat cap or an error in extraction or elaboration stops the attempt before ordinary exhaustion and gives no closure guarantee. [Exhaustion theorem](../Helianthus/Theory/FiniteSet.lean#L50) · [Queue implementation](../Helianthus/Search/FiniteSet.lean#L79)

The result applies to the *extracted* graph, which keys vertices by syntactic expression. The model covers append associations and order changes when its two-direction closure supplies both inclusions. Subset facts hidden behind unrecognized proposition heads, convertibly equal expressions that have different keys, and rules about cons, filter, and reversal can all affect the original goal outside the graph. The tactic exposes an open goal on failure. The abstract countermodel is a theoretical result and remains outside its runtime output.

### Work before success or exhaustion

Let `L` be the number of local declarations inspected, `P` the number of indexed inclusion entries, `A` the number of distinct recognized append nodes, and `V` the number of distinct vertices including the empty seed. Graph construction queues the two goal endpoints, two endpoints per inclusion, and two operands per recognized append. It uses `O(L + P + A + V)` structural operations assuming amortized constant-time array and hash operations with unit-cost keys. It retains `O(P + A + V)` entries and references. Recognizing types, conversion tests, and hashing or comparing Lean expressions carry their own costs.

Let `B` be the vertices actually popped, `P(B)` the number of inclusion entries keyed by a vertex in `B`, `W(B)` the number of append wholes in `B`, and `C(B)` the number of append operand incidences indexed under `B`, counting each slot separately. The structural search work is `O(|B| + P(B) + W(B) + C(B))`, plus the cost of constructing proof terms as vertices are published. The executable premise counter counts bucket entries, including edges whose source already has a proof. Lean proves that with no repeated pops this count is the number of indexed destinations in `B`, bounded by `P`. Apply the same count to the two parent-index entries per append to bound their total by `2A`. The queue has at most `V` distinct publications, so the worst structural search work is `O(V + P + A)` under the stated cost model. [Formal visit bounds](../Helianthus/Theory/FiniteSet.lean#L165)

The known map retains one proof and the queue retains one reference per published vertex, including vertices left queued when success arrives. Proof terms can share references to earlier witnesses. The number of retained entries therefore describes graph and queue storage, while the sizes of Lean expressions, temporary terms, certificates, and replay carry separate costs. For equivalence the tactic reuses the index and runs the directional search twice. Its fixed ordering comes from the input declaration order and FIFO publication order. The order affects `B` at early success and its proof choice. Ordinary exhaustion gives the same closure for any order satisfying the processing conditions.

**Empirical interpretation.** The matched Phase 4 controls each index 15 inclusion entries. Moving the hub's destination from an unrelated list to the target changes `P(B)` from 2 to 15 and total published vertices from 4 to 17. The raw work rises from 21,726 to 40,184 heartbeats while the returned proofs retain 307 nodes in both cases. The counter theory accounts for the 13 extra bucket visits. It makes no claim that elaboration and proof construction cost the same per visit or that the workload represents arbitrary mathematical contexts. [Matched controls](#phase-4--validate-finite-set-selection-with-connected-premises)

**Verification.** The model checks with `lake env lean -t 0 -DwarningAsError=true Helianthus/Theory/FiniteSet.lean`. The axiom audit found only `propext`, `Classical.choice`, and `Quot.sound` across the twelve public theorems. Independent checked count examples for the matched controls give exactly two and fifteen visits. The Lean build and all 52 regression tests passed.

**Disposition.** The append selector is ready for a bounded integration round as a candidate for inclusion and membership-equivalence goals. Compare it with the same broader tactics in an ATP-level portfolio and measure work on open goals. Park new set operations and changes to proof construction until independent validation exposes repeated coverage gaps or the mixed portfolio identifies proof construction as a material cost. The next discovery cycle can explore a distinct gap, such as deterministic witness synthesis for integer divisibility proofs.

## Phase 3 · Synthesize integer divisibility witnesses

**Capability gap.** Goals of the form `d ∣ p` ask for a quotient and a proof of `p = d * quotient`. For a nonzero literal `d` and an integer polynomial `p`, test whether constructing the quotient by coefficient division gives the arithmetic prover a useful equality goal. Commuted products and powers hide coefficients that are visible only after normalization.

**Candidate.** Normalize the dividend to a sparse array of monomials. Give each opaque integer subexpression an index at its first occurrence, sort factor indices, and merge coefficients for matching products. Addition, subtraction, negation, multiplication, and small literal powers expose coefficients. If every surviving coefficient has zero remainder modulo the divisor, divide each coefficient by it and reconstruct a Lean quotient. Submit the quotient as the existential witness and close the original multiplication equation by reflexivity or `grind only`. The proof checker validates the equation against the original dividend. The prototype accepts at most 256 normalization visits, 256 pairs per product, 256 monomials after a sum, and degree eight. It expands powers through four. Unsupported subexpressions can serve as atoms. A rejection leaves the divisibility goal open. [Implementation](../Helianthus/Search/IntDivisibility.lean)

**Decision rule.** Advance if the candidate constructs checked nonlinear witnesses that both direct baselines miss, or if it repeatedly reduces tactic work on shared nonlinear successes. Keep parity and an assumed multiple as true out-of-fragment controls. A method with gains limited to a single engineered polynomial should remain in development until transfer is measured.

**Pilot protocol.** Compare the quotient tactic with direct `omega` and `grind` after the same introductions. Use a common heartbeat and process limit, score two repetitions, replay accepted certificates, and record the cost of constructing the witness separately from proving its equation. Freeze the eight development goals at `83985664f238fb7d5aaebee5772beb30d817f854b1a53932d37a9e284ed3e774`. The oracle at `520e9660157631b79e016de76e289744823a9c1c7461f99b62fb962e2d08b9b9` supplies hand-chosen witnesses, a parity argument, and the counterexample `x = 1` to the false linear goal. Verify its exact statements and audit their axioms outside search and replay. [Manifest](../benchmarks/data/int-divisibility-development.json) · [Oracle](../benchmarks/oracles/IntDivisibility.lean) · [Reproduction commands](../benchmarks/README.md#synthesize-integer-divisibility-witnesses)

| Proved goal | Quotient raw heartbeats | Direct `omega` | Direct `grind` | Quotient certificate bytes | `grind` certificate bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| Affine cancellation | 69,197 | 79,292 | 12,411 | 28,057 | 25,923 |
| Commuted products | 119,023 | Open | 146,760 | 92,510 | 584,967 |
| Difference of squares | 123,311 | Open | 155,693 | 179,626 | 923,710 |
| Negative divisor | 144,909 | Open | 176,038 | 222,944 | 1,227,207 |
| Zero polynomial after cancellation | 64,875 | Open | 104,681 | 35,813 | 416,758 |

The table gives median raw heartbeats rounded to whole counts. The quotient tactic and direct `grind` both proved five of seven true development goals. Direct `omega` proved the affine goal. All three left the false linear goal and the two true boundary controls open. For the four shared nonlinear successes, the quotient route used about 18–38% fewer tactic heartbeats and produced certificates about 81–91% smaller than direct `grind`. Certificate sizes and normalized term counts were stable across both trials. All 22 successes across 48 invocations replayed independently. [Scored runs](../results/int-divisibility-phase3.jsonl)

The difference-of-squares witness is `2 * x * y`. Constructing and elaborating the witnesses for the four nonlinear goals used 4,025–11,037 raw heartbeats each. Proving the resulting equality accounted for roughly 90–95% of the tactic work on those goals. In the affine control, direct `grind` was substantially cheaper. The two true misses distinguish the supported coefficient test from general divisibility. `x * (x - 1)` is even for all integer inputs even though its formal coefficients are odd, and a local hypothesis can supply a multiple whose formal polynomial coefficients are indivisible. The two boundary proofs in the oracle use parity and an assumption respectively.

The Lean build and all 54 regression tests passed. The candidate digest was `364c6474322513a1a264109f15b5bd1ec068432522d2d36f1cc70841eacf945c` and the runner digest was `ecf035e174323f1afe5c400f12c7108a9148bccadf4b16ff09cc0bcbeb695a16`.

**Disposition.** Advance to Phase 4 under the shared-work gate. Freeze a family-disjoint, independently sourced validation suite with larger coefficient-normalization cases and true goals that require parity or a local divisor. Keep the direct baselines and cost breakdown, so the next experiment can test transfer and see whether equality certification remains the dominant cost before changing the checker.

## Phase 4 · Validate integer divisibility witness synthesis

**Hypotheses.** Explicit quotients reduce certificate size on independently sourced polynomial families under the same search budget. Checking the witness equation remains the main cost even when the polynomial has more factors or surviving terms than the development cases.

**Protocol.** Hold the quotient tactic, `omega`, and `grind` fixed. Adapt Sophie Germain's factorization to divisibility by four after subtracting the pure fourth power. Use the multinomial theorem to form a cube with its pure powers removed and a quartic with all terms supported on fewer than three variables removed. Use the unit-step fourth forward difference of `x^4` for a constant quotient. For boundary cases, use the modulus-three instance of Fermat's little theorem and derive cubed congruence from divisibility of a difference of powers. These require value-level residue reasoning or a local divisibility premise. The false control changes the divisor of the cube from three to nine. The sources supply the identities or general specifications. The exact Lean benchmark presentations are adaptations, and the false claim was constructed as a control. [Germain identity](https://theoremoftheday.org/Binomial/GermainId/TotDGermainIdentity.pdf) · [Multinomial theorem](https://ximera.osu.edu/math/combinatorics/combinatoricsBook/combinatoricsBook/multinomialTheorem/multinomialTheorem) · [Finite differences, IGNOU](https://egyankosh.ac.in/bitstream/123456789/31290/1/Unit-12.pdf#page=3) · [Fermat's little theorem](https://www.james-renshaw.me.uk/math1001/chapter-prime-modulus.html) · [Difference of powers](https://www3.cs.stonybrook.edu/~pramod.ganapathi/doc/discrete-mathematics/sequences.html)

The seven validation goals were frozen at `0094d14b2125242c9989a81e23f868c707b0ae0493e1ea9cb8f7591a28d55288` before running two repetitions. The runner enforces disjoint families and IDs against the unchanged development manifest. The independent oracle at `74b8b095e796317e82d5fe341a1fc5fad9d2a80d3180e93eca5677b67a7bafe9` checks the exact statements and uses the concrete valuation `(1, 1, 1)` for the false claim. The frozen tactic digest is `364c6474322513a1a264109f15b5bd1ec068432522d2d36f1cc70841eacf945c`. Successful certificates are checked by the existing standalone replay and axiom policy. [Validation manifest](../benchmarks/data/int-divisibility-validation.json) · [Oracle](../benchmarks/oracles/IntDivisibilityTransfer.lean) · [Commands](../benchmarks/README.md#transfer-to-sourced-divisibility-specifications)

| Validation goal | Quotient raw heartbeats | Direct `grind` raw heartbeats | Quotient certificate bytes | Direct `grind` certificate bytes | Witness equation share |
| --- | ---: | ---: | ---: | ---: | ---: |
| Germain factorization | 171,104 | 171,259 | 387,997 | 1,606,426 | 94% |
| Multinomial cube | 293,546 | 224,268 | 265,452 | 1,084,108 | 91% |
| Multinomial quartic | 264,346 | 383,157 | 247,252 | 1,613,675 | 92% |
| Fourth forward difference | 172,016 | 269,460 | 388,710 | 1,340,781 | 96% |

The table reports medians over two repetitions with raw heartbeats rounded to whole counts. The quotient tactic and direct `grind` each proved four of six true goals. Direct `omega` left all seven goals open. All three left both true boundary cases and the false modulus control open. The quotient tactic rejected the Fermat cubic at its coefficient test and the cubed congruence at its literal-divisor check. The oracle independently closes the former by a split on three residue classes and the latter by supplying the local divisor's witness. All 16 successful runs out of 42 passed standalone replay. Certificate sizes and witness-construction counts agreed across repetitions. [Raw runs](../results/int-divisibility-phase4-transfer.jsonl)

Certificate sizes fell by about 71–85% on all four shared proofs. Raw tactic work fell by about 31% on the quartic and 36% on the finite difference, rose by 31% on the cube, and was within 1% on the Germain case. The cube kept seven monomials and used the most work in both candidate construction and equation checking. The separate effect of surviving monomial count remains open because the source expressions also vary. Checking the witness equation consumed roughly 91–96% of total tactic heartbeats, consistent with the developmental bottleneck. The validation runner digest was `4a762b8adba809485e4b034afde81cfe07958d338ee3f003919538063645a663`.

**Review after experiment one.** The frozen coefficient method retained its certificate-size advantage on the new polynomial families, and two shared proofs used less tactic work. Its limits are now visible both in the mixed work results and in the two missed true goals. Move the retained method to Phase 5. Formalize sufficient conditions for the coefficient witness, the boundary between formal polynomial division and pointwise divisibility, and the costs of expansion and certificate construction. Revisit a dedicated equality certificate as a separate experiment after the analysis.

The Lean build and all 55 regression tests passed, including the validation manifest's exact statement and axiom audit.

## Phase 5 · Integer polynomial quotient theory

**Frozen scope.** Analyze the quotient tactic at `364c6474322513a1a264109f15b5bd1ec068432522d2d36f1cc70841eacf945c` and the evaluator at `4a762b8adba809485e4b034afde81cfe07958d338ee3f003919538063645a663`. The development and validation manifests retain their recorded digests. The new Lean module formalizes a sparse list-based reference model, the coefficient check, and its semantic boundary. The runtime tactic retains its array-based candidate synthesis and existing equality checker. [Reference model](../Helianthus/Theory/IntDivisibility.lean) · [Frozen tactic](../Helianthus/Search/IntDivisibility.lean)

### Sufficient and necessary conditions

The model evaluates a monomial by multiplying its coefficient by the values of its indexed factors. A polynomial evaluates to the sum of its monomials. Lean proves that merging matching factor lists preserves the sum, zero coefficients can be dropped, and sorting factors preserves the product. Pairwise expansion preserves multiplication. The expression-normalization theorem combines these laws for literals, atoms, addition, negation, subtraction, multiplication, and natural powers. The reference proofs reason about an arbitrary integer valuation of the atom indices. [Normalization theorem](../Helianthus/Theory/IntDivisibility.lean#L164)

If `d` divides each stored coefficient, multiplying the coefficient-wise quotient by `d` gives back the original coefficient table. This uses Lean's exact integer division identity and covers negative divisors. Multiplication by `d` commutes with evaluation, so the expression equals `d` times the evaluated quotient at every valuation. Lean also proves the converse for a sparse table with one entry per factor key: if an integer polynomial quotient exists in that formal monomial basis, every stored coefficient is divisible by `d`. The canonical basis uses sorted factor indices so that commuted monomials have the same key. The converse assumes a unique key per term. In the executable tactic, sorted products and merging on insertion maintain that property by construction. [Exact quotient](../Helianthus/Theory/IntDivisibility.lean#L174) · [Formal quotient criterion](../Helianthus/Theory/IntDivisibility.lean#L238)

The formal-polynomial criterion is stricter than divisibility at every integer input. The model verifies that `x^2 - x` is even for every integer `x`, by parity, while its coefficient of `x^2` is one. Therefore it has no formal integer-polynomial quotient by two in the same basis. The Phase 4 Fermat cubic exhibits the same separation at modulus three. Local congruence premises can also change which integer substitutions are admissible. The literal, nonzero divisor requirement and the lack of premise use further limit the frozen recognizer. A failed coefficient test gives no counterexample to the original goal. [Lean counterexample](../Helianthus/Theory/IntDivisibility.lean#L254) · [Validation boundaries](#phase-4--validate-integer-divisibility-witness-synthesis)

### What a dedicated checker would verify

1. **Relate the reified input to the goal.** The atom table and recognized operations must make evaluation of the syntax definitionally equal or provably equal to the original dividend. Surface head names alone provide no certificate for that correspondence. Instances, casts, and indexing must agree.
2. **Check normalization and exact division.** Use the denotation-preservation theorem and a closed Boolean computation that checks zero remainders. The `dvd_of_exact_check` theorem packages the resulting witness and equality. An implementation that consumes an external trace would need to check each trace step or check the reported normal form through a proved computation.
3. **Return the theorem at the exact original type.** The witness is the evaluated quotient. Connect the proved multiplication equality to the original expression and replay the resulting term under the usual trust and axiom policy.

With manually reified inputs, the theory proved the development difference of squares and the validated Germain example at trust level zero. Each applies `dvd_of_exact_check` with a closed coefficient check discharged by `rfl`. An earlier reference using library merge sort and propositional key equality computed the right answer under executable evaluation, while the corresponding closed examples were stuck under kernel reduction. Structurally recursive insertion sorting and Boolean factor keys made both computations reduce in the final reference. The soundness proof needs the sorting routine to return a permutation of the factors. Emitting these certificates from the actual tactic and measuring their cost remain separate experiments. [Boolean checker theorem](../Helianthus/Theory/IntDivisibility.lean#L195)

```lean
import Helianthus.Theory.IntDivisibility

open Helianthus.Theory.IntDivisibility

private def difference : Expr :=
  .add (.sub (.pow (.add (.atom 0) (.atom 1)) 2) (.pow (.sub (.atom 0) (.atom 1)) 2))
    (.mul (.mul (.literal 2) (.atom 0)) (.atom 1))

example (a b : Int) : (3 : Int) ∣ (a + b)^2 - (a - b)^2 + 2 * a * b :=
  dvd_of_exact_check (fun i => if i = 0 then a else b) 3 difference (by rfl)
```

### Termination, space, and cost

The reference model recurses over finite syntax, lists, and natural exponents. The executable parser also has explicit search limits. It makes at most 256 normalization visits, expands literal powers through four, applies at most three pairwise products for one expanded power, and rejects a product requiring more than 256 input-term pairs or a resulting term of degree above eight. Sums are checked for at most 256 surviving terms, with a larger temporary table possible during merging. Powers above the expansion limit and unrecognized expressions can become opaque atoms. The limits bound candidate discovery. The equality tactic and kernel replay have separate costs and budgets.

For a product with `m` and `n` terms, maximum factor-list length `D`, and at most `B` live monomials, sorting and merging take `O(mn(D log(D + 1) + B(1 + D)))` structural operations in the frozen algorithm. This counts linear table lookup and possible shifts from deleting a cancelled term. Charge coefficient multiplication, addition, and later division by their own bit costs. A sum of two tables uses linear scans for every inserted term. Rebuilding the quotient takes `O(B(1 + D))` arithmetic expression applications plus one remainder and at most one exact division per surviving term. Live storage includes the atom table, sparse intermediate tables with up to `D` factor references per monomial, coefficients, and recursion state. Temporary elaborator expressions and certificates have separate sizes. The reference's simple insertion sort was chosen for kernel reduction on the checked examples. These bounds describe the frozen search and do not predict the cost of substituting the reference checker.

In Phase 4 the equality tactic consumed 91–96% of measured raw tactic heartbeats. A replacement checker could reduce that search effort and still spend time processing normalization during kernel checking. A useful comparison therefore measures candidate construction, equality and kernel checking, replay, and certificate bytes on the same frozen problems. The two closed reference demonstrations establish feasibility for these examples. [Validation results](#phase-4--validate-integer-divisibility-witness-synthesis)

**Verification.** The theory and both reified examples passed Lean at trust level zero. The eleven public theorems use only the standard allowed axioms `propext`, `Quot.sound`, and `Classical.choice`. The Lean build and all 55 regression tests passed. The reference model digest is `ea42bfe3f1e9ff3da8320648a02f9d01d367118009d2257ddf1ceffc8e2ef01d`.

**Disposition.** The literal-quotient tactic is ready for a bounded integration experiment. Queue the dedicated checker as a separate experiment with an equal-budget comparison against the frozen equality route. Park residue splitting and local-divisor inference until independent cases show recurring coverage gaps worth a separate round. For the next discovery cycle, consider deterministic construction of small algebraic countermodels for universal identities, with each candidate checked in Lean.

## Phase 3 · Construct countermodels for universal algebraic identities

**Capability gap.** A false identity quantified over a type and its binary operation may require inventing the operation as well as the input values. Ordinary ground sampling over values leaves the operation unspecified. The pilot uses unconditional identities over one binary operation and at most four element variables, with carriers `Fin 1` through `Fin 3`.

**Candidate.** Reify each side as an application tree. For a fixed carrier and valuation, evaluate from left to right. At the first unset cell, branch on its possible values in increasing order. Repeated requests to the same cell reuse the assignment. When evaluation has produced two distinct outputs, finish the table by filling all unset cells with zero. Those cells were unused in the evaluations that determined the result. Build the operation and input terms in Lean and prove the concrete disequality by `decide`. Apply it to the instance of the original identity to obtain a refutation. This is a bounded comparison of two cell-assignment schedules for unconditional identities. Finite-algebra model search with partial assignments has established prior work, including Mace4. [Implementation](../Helianthus/Search/AlgebraCountermodel.lean) · [McCune, Mace4 Reference Manual and Guide](https://arxiv.org/abs/cs/0310055)

**Baseline and decision rule.** Compare with assigning every cell in row order before evaluating the two sides. Both modes use the same carrier order, valuation order, candidate values, witness checker, and limit of 4,096 visited partial or complete assignments per goal. A visit in demand-driven search can include term evaluation; a visit in full-table search can consist only of choosing the next cell. Compare both visit counts and actual tactic work. Advance if demand-driven scheduling reduces work on shared refutations or reaches a checked model the baseline misses under the shared cap. Defer broader claims until transfer to independent identities and comparison with stronger model-finding schedules.

**Pilot protocol.** Freeze the seven constructed cases at `d764dc1276771006df2834731c91d51276228467690be5f8935b5cdaa77db0bc`. They include commutativity, associativity, left self-distributivity, mediality, two right-iteration identities, and a true reflexive control. A separate oracle proves the true identity and refutes the six false ones, including a four-element refutation outside the search range. Run both schedules twice against the exact negations with independent Lean replay. [Manifest](../benchmarks/data/algebra-countermodel-development.json) · [Oracle](../benchmarks/oracles/AlgebraCountermodel.lean) · [Reproduction commands](../benchmarks/README.md#construct-algebraic-countermodels)

| Identity | Demand-driven visits | Full-table visits | Verified outcome |
| --- | ---: | ---: | --- |
| Commutativity | 9 | 41 | Both refute on two elements |
| Associativity | 8 | 25 | Both refute on two elements |
| Left self-distributivity | 8 | 23 | Both refute on two elements |
| Mediality | 32 | 88 | Both refute on two elements |
| Third vs. first right iteration | 29 | 4,096 | Demand-driven refutes on three elements |
| Eighth vs. second right iteration | 166 | 4,096 | Both open, with a separate four-element refutation |
| Reflexive identity | — | — | Both recognize reflexivity before search |

For the third-versus-first goal, fix the right operand at zero and define `f(y) = op y 0`. Demand-driven search assigns `op 0 0 = 1`, `op 1 0 = 2`, and `op 2 0 = 0`, then completes the other six cells with zero. At `y = 0` the two sides evaluate to zero and one. No carrier of size one or two can refute this identity. After one update every point is on a cycle of length one or two, so two more updates fix it. For carriers through size three every point is on a cycle after two updates, and the cycle length divides six. This explains the open eighth-versus-second control. A four-cycle refutes it. Independent enumeration of the unary maps on carriers through size three checked these size claims.

On the four shared two-element successes, demand-driven search cut visits by about 64–78%. End-to-end raw tactic work fell by 0.3–0.8%, and certificate sizes agreed for each shared proof. The size-three proof used 31,517 raw heartbeats and a 2,124,474-byte certificate. The eighth-versus-second control used 3,992 raw heartbeats for complete demand-driven search in the configured size range and 45,522 for capped full-table search. Visit counts and reported models agreed across both repetitions. The two approaches refuted five and four of six false cases respectively. All 18 successes across 28 runs passed independent replay. [Scored runs](../results/algebra-countermodel-phase3.jsonl)

The Lean build and all 57 regression tests passed. The solver digest was `bd78e5bca6646c6c1bf2f5cd210659a521a14da8f2a2b941b94e0fbebf8281b1`, and the runner digest was `968613a6dbe21de79a7df15ebd3e551c45a91fd541138de68efba8bce7b30db1`.

**Disposition.** The extra size-three refutation meets the pilot's gate. For Phase 4, compare the frozen schedules on independently authored one-operation identities, with controls whose minimum countermodel sizes are known. Record search and certificate construction separately to investigate why fewer visits produced only modest total-work savings. The pilot treats unconditional identities. Axioms on the operation and identities over multiple operations are separate extensions.

## Phase 4 · Validate algebraic countermodels and measure certificate cost

**Hypotheses.** Assigning operation cells on demand transfers to independently authored identities under the same visit cap. Search savings may contribute little to total tactic heartbeats when constructing and checking the Lean refutation is more expensive than finding the table.

**Protocol.** Translate the Equational Theories Project's equations 3, 14, 3744, and 329857 into universal claims over a type and one explicit operation. They test idempotence, a nested involution law, the bypass law, and a six-operation Sheffer law. Each has a two-element countermodel certified by the independent oracle. A singleton satisfies every identity in this language, establishing the lower bound for these four cases. Add a constructed interchange identity with a checked three-element countermodel. The regression enumerates every operation and valuation on one and two elements for that control. The validation manifest `c7244721e0ed6a97007c46059614bfb7e650b0a925601b5fdd2223461ed2b633` has disjoint IDs and families from the unchanged pilot. The pilot's reflexive and four-element controls remain available on development. [Published laws](https://raw.githubusercontent.com/teorth/equational_theories/main/equational_theories/Equations/Basic.lean) · [Validation manifest](../benchmarks/data/algebra-countermodel-validation.json) · [Independent oracle](../benchmarks/oracles/AlgebraCountermodelTransfer.lean)

Use the same table search, visit cap, term decoder, and proof construction as the pilot. Instrument raw heartbeats separately for visiting the search tree and for constructing and checking the proof term in the tactic. Goal decoding and diagnostic output are outside the two component counters. External certificate export and independent replay remain separate from tactic work. Compare two repetitions of validation, and confirm development outcomes under instrumentation. [Commands](../benchmarks/README.md#transfer-and-certificate-cost)

| Identity | Visits, demand / total | Search raw heartbeats, demand / total | Proof construction and checking, demand / total | Verified outcome |
| --- | ---: | ---: | ---: | --- |
| Idempotence, 3 | 5 / 22 | 568 / 640 | 14,194 / 14,194 | Both refute on two elements |
| Nested involution, 14 | 7 / 29 | 661 / 759 | 18,380 / 18,380 | Both refute on two elements |
| Bypass, 3744 | 6 / 22 | 1,005 / 1,089 | 20,229 / 20,229 | Both refute on two elements |
| Sheffer, 329857 | 8 / 26 | 810 / 920 | 24,551 / 28,818 | Both refute on two elements |
| Sandwiched interchange | 75 / 4,096 | 1,532 / 33,395 | 37,004 / — | Demand-driven refutes on three elements |

Demand-driven search reduced visits by 69–77% on the four sourced laws. Its search heartbeat reductions were 8–13% on those laws. Proof construction and tactic-side checking accounted for about 87–92% of its total tactic heartbeats across the five validation successes. The first three sourced goals produced identical completed tables, valuations, and certificate sizes under both schedules, with under 0.5% savings in total tactic heartbeats. The full-table schedule hit its visit cap on the size-three control. Its first valuation on three elements binds `x` and `y` to the same value, so the two sides agree for every operation at that valuation. The demand-driven route reached a distinguishing valuation and needed five of the nine cells before completion. [Transfer runs](../results/algebra-countermodel-phase4-transfer.jsonl)

The Sheffer case separated the stages. Demand-driven search saved 110 raw heartbeats during search and 4,267 during proof construction and checking. It produced a different table at the same valuation. The completed demand-driven table had two nonzero cells and the full-table result had three, so the generated Lean operation used two and three `ite` branches respectively. The certificates were 10,035,810 and 43,062,912 bytes, with median independent verification times of about 2.12 and 6.62 seconds. This comparison shows that the choice of countermodel can affect the cost of verification even at the same carrier size.

All 18 validation successes across 20 runs passed independent replay. All nine successes across the 14 development reruns also passed. The development outcomes, visits, and completed models reproduced the pilot. Validation outcomes, models, work counters, and certificate sizes agreed across repetitions. The first preflight hit timeouts even on a minimal Lean import. The build and preflight subsequently completed with the same toolchain, before scoring. [Development reruns](../results/algebra-countermodel-phase4-controls.jsonl)

The instrumented solver digest is `6f4057a234a41610bd465bf97227ea82096858c9a56a3cae2653b78479c23ba4`. The runner digest is `d16c7dd41a18bc76068ef5f28aa5765b140f38b16f212bb4576bd94a6017b796`, and the oracle digest is `d1f09f0733afca0c9fc0f41d7837a654e80e8c5bf13bb503c05e980c2df47a5e`.

The Lean build and all 59 regression tests passed, including the independent labels and smaller-carrier check.

**Review after experiment one.** The unchanged cell-assignment policy transferred on published laws and found an additional verified refutation on the fresh size-three control. The component measurements explain the small changes in work for the shared models and expose variation from the chosen table. Move the retained method to Phase 5 to prove that completed tables preserve the outputs of partial evaluations, characterize completeness under exhaustion and the effect of the cap, and estimate search and certificate costs separately. A shared valuation precheck and a smaller proof encoding remain distinct follow-up hypotheses.

## Phase 5 · Soundness and completeness of algebraic countermodels

**Frozen scope.** The analyzed solver is `6f4057a234a41610bd465bf97227ea82096858c9a56a3cae2653b78479c23ba4` and the runner is `d16c7dd41a18bc76068ef5f28aa5765b140f38b16f212bb4576bd94a6017b796`. The development and validation manifests retain their recorded digests. The Lean reference model represents a table cell by its pair of operands and stores an optional result. In the tactic, the pair corresponds to row-major address `a * n + b`, and the sentinel `n` corresponds to an unset cell. Both evaluators visit the left operand and then the right operand before looking up a cell. This correspondence follows from inspection of the code. The reference proofs formalize the search rules. Runtime witnesses are checked by applying the original universal identity to the constructed `Fin n` operation and valuation and proving the resulting concrete disequality. [Reference model](../Helianthus/Theory/AlgebraCountermodel.lean) · [Frozen tactic](../Helianthus/Search/AlgebraCountermodel.lean)

### Completing a partial table

Lean proves by structural induction that any extension of a partial table preserves a successful evaluation. An evaluation that requests a cell proves that entry is unset. The same facts lift to comparison of the two sides. If the partial comparison establishes disequality, every completion yields that disequality. In particular, finishing the table by assigning zero to the unused cells preserves the refutation. If the partial comparison establishes equality, every completion agrees on that valuation and the entire branch can end. A separate Lean check replays the pilot's three-cycle refutation with this theorem, using only the column `op a 0 = a + 1` on `Fin 3` and kernel reduction for the partial comparison. [Stability and completion](../Helianthus/Theory/AlgebraCountermodel.lean#L49)

### What exhaustion establishes

Every possible result of a requested cell defines a branch. A total operation extending the table follows exactly the branch specified by its entry at that cell. An exhausted search has an equal comparison at each leaf and explores every value at each request. Lean proves that exhaustion establishes agreement for every completion at that valuation. For the converse, if all completions agree, the partial comparison cannot return a disequality because completion preserves it. Each request assigns an unset entry and strictly decreases the number of missing cells. This gives a terminating construction of the exhaustion tree and an upper bound of `n²` assignments along any branch on `Fin n`. Starting from empty tables, exhaustion for every valuation is equivalent to validity over all operation tables and valuations on that carrier. The full-table baseline also has this coverage when uncapped, by enumeration of every table. [Exhaustion proof](../Helianthus/Theory/AlgebraCountermodel.lean#L158) · [Fixed-carrier theorem](../Helianthus/Theory/AlgebraCountermodel.lean#L257)

The tactic searches sizes one through three in order under one shared 4,096-visit cap. A returned witness is at the smallest available size because the search finished each smaller size before reaching it. A capped run can leave valuations and assignments unexplored. Even a run that exhausts all three sizes can miss a larger countermodel, as the four-cycle control shows. The tactic leaves the goal open when it finds no witness. Its decoder accepts one unconstrained binary operation, one to four element variables, and a combined Lean expression-size bound of 256 for the two sides. Operation axioms, additional operations, constants in terms, and quantified premises are outside this analysis. [Search limits](../Helianthus/Search/AlgebraCountermodel.lean#L74) · [Four-cycle control](../benchmarks/oracles/AlgebraCountermodel.lean)

The unrestricted one-operation language has a separate finite bound. Lean proves that structurally distinct terms have a countermodel on their combined subterms. The operation returns the application tree when that tree is a tracked subterm and otherwise returns a fixed element. With each occurring variable assigned to its own leaf, each tracked subterm evaluates to itself. The two distinct roots therefore differ. The carrier has at most as many elements as the two trees have subterm occurrences, with repeated subterms sharing a carrier element. This directly constructs a model and bounds its size, which may exceed the tactic's three-element limit. Lean also proves that if substituting a valuation makes the two term trees syntactically identical, they agree for every operation on that valuation. This explains the `x = y` branch of the interchange control and justifies a shared valuation precheck. [Relabeling theorem](../Helianthus/Theory/AlgebraCountermodel.lean#L279) · [Finite subterm countermodel](../Helianthus/Theory/AlgebraCountermodel.lean#L293)

### Search and certificate costs

For carrier size `n > 0`, `v` variables, and `T` term-tree nodes, an uncapped search visits at most `n^v · Σ(j = 0..n²) n^j` states. This is the full-table tree size when every valuation and table is visited. Demand-driven search can finish a branch before assigning all cells, and both modes can stop at the first witness. A full three-element tree has 29,524 visits per valuation, already above the shared cap. That explains why the full-table search could spend its remaining budget on the first size-three interchange valuation even though the sides agree there. With unit-cost indexing, `K` visited states take `O(K(T + n²))` work apart from goal decoding, valuation generation, and proof construction. A visit evaluates at most `T` nodes, and updating a table may copy `n²` entries. Depth-first traversal stores at most `O(n²)` active search frames and `O(n⁴)` table entries if each frame retains a separate array. Decoded terms use `O(T)` space and the current carrier's materialized valuations use `O(v n^v)` entries.

The emitted operation has one `ite` test for each of the `s` nonzero cells. A direct evaluation of the concrete disequality can spend `O(T(s + 1))` comparisons in this cost model. Lean's proof construction, serialization, and independent replay have separate costs. Phase 4 measured about 87–92% of demand-driven tactic work in proof construction and tactic-side checking. Its two Sheffer witnesses had the same carrier size, but two versus three nonzero cells and 10,035,810 versus 43,062,912 certificate bytes. That motivates testing a reflected checker for a small table and valuation, with proof construction and replay timed separately. [Phase 4 measurements](#phase-4--validate-algebraic-countermodels-and-measure-certificate-cost)

**Verification.** The Lean build and all 59 benchmark regression tests passed. The model also passed `lake env lean -t 0 -DwarningAsError=true Helianthus/Theory/AlgebraCountermodel.lean`. The 23 public theorems were audited with `#print axioms`. Their dependencies are within the runner's allowed set of `propext`, `Classical.choice`, and `Quot.sound`. Separate Lean examples checked the three-cycle refutation, equality under the collapsed interchange valuation, and the three-element tree count.

**Disposition.** The bounded search is ready for an ATP-level integration round with coverage, cost on open goals, and usefulness of verified partial results measured under a shared budget. When returning to the thread, test a compact certificate if independent replay cost or portfolio measurements confirm that large certificates are a bottleneck. Test the valuation precheck if new independently authored cases spend a substantial share of the visit budget on collapsed valuations. For the next Phase 3 cycle, investigate deterministic reuse of verified proofs across sibling goals that differ only in the names of local variables. Compare against solving the same obligations independently under the same budget, and include near matches whose hypotheses differ.

## Phase 3 · Reuse proofs across sibling goals

**Hypothesis.** A deterministic cache can avoid repeating proof search when sibling obligations have the same target and ordered local context up to renaming. Compare with running the same tactic independently on every sibling, using the same Lean heartbeat limit and measuring raw heartbeats over the complete sibling-solving block. Keep the method for a Phase 4 transfer test if it saves work on repeated obligations and rejects a match with different hypotheses. Park it if independently sourced proof scripts show few repeated obligations or the lookup cost consumes the savings.

**Prototype.** Abstract each declaration type over earlier locals in declaration order, then abstract the target over all locals. The resulting array of expressions is the cache key. A solved obligation supplies a proof abstracted over the same telescope. On a hit, instantiate that proof with the current locals in order. The cache lives for one invocation, visits siblings in goal order, and skips contexts containing local definitions or unresolved metavariables. The wrapped tactic must close each goal it handles. Matching currently requires the same context order and expression structure, so definitional equivalence and unused extra hypotheses can yield misses. [Tactic](../Helianthus/Search/SiblingReuse.lean)

**Reproduction.** Run `lake build Helianthus.Search.SiblingReuse` and then `lake env lean -j 1 -t 0 Helianthus/Benchmark/SiblingReuseCases.lean`. The pilot compares repeated arithmetic obligations using `omega` and distinct inexpensive obligations using `assumption`. It also checks reuse with dependent `Fin` binders and rejection of a same-target pair where the second premise admits a concrete counterexample. [Pilot](../Helianthus/Benchmark/SiblingReuseCases.lean)

| Constructed pilot | Independent raw heartbeats | Reuse raw heartbeats | Reuses / solver calls |
| --- | ---: | ---: | ---: |
| Four arithmetic obligations | 131,500 | 63,368 | 3 / 1 |
| Two distinct assumption goals | 584 | 1,273 | 0 / 2 |

Two runs with the separately compiled tactic module agreed exactly. The repeated arithmetic obligations used about 52% less work. The distinct goals added 689 raw heartbeats with no reuse. The dependent-binder example reused one proof, and the different-premise control rejected the false goal. Lean checked the pilot with trust level zero and warnings as errors. The arithmetic proofs both used only `propext` and `Quot.sound`, and the dependent example was axiom-free. The prototype omits elaborator auxiliary declarations from the context key and checks that the abstracted proof is closed before storing it.

**Disposition.** Advance the prototype to a bounded Phase 4 experiment. Freeze it and compare with independent solving on fresh sibling obligations produced by induction and case splits. Measure match frequency and work on both repeated and distinct goals, and include near matches with changed dependent hypotheses. The constructed pilot establishes that reuse can pay off when a solver does appreciable work on repeated obligations. It leaves the frequency of such repetitions in existing proof searches open.

## Phase 4 · Test sibling proof reuse on standard-library statements

**Hypothesis.** Exact reuse across renamed locals saves enough solver work to offset lookup overhead on sibling goals from ordinary induction and case splits. Freeze the tactic at `951eb6827518c6a2f606f8f586b95650ab0740ec1b85bb0074de30ef54189ec0`. Take five statements from the pinned Lean standard library and supply matched proof setups for both arms. The List statements are specialized to `List Nat`. Measure raw heartbeats after the split and use the same closing tactic sequence and 200,000-heartbeat declaration limit for both arms. The statements are independently sourced. The proof scripts are experimental adaptations, and these public library cases are a diagnostic sample. The closing scripts use explicit constructor equations, local hypotheses, Omega or Decide. They omit the existing proofs of the target statements from the closing rules. [List append laws](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/List/Basic.lean#L622) · [Nat addition](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/Nat/Basic.lean#L154) · [De Morgan's law](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/Bool.lean#L173) · [Nat maximum](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/Nat/MinMax.lean#L108)

| Statement | Setup | Siblings | Hits | Independent raw heartbeats | Reuse raw heartbeats |
| --- | --- | ---: | ---: | ---: | ---: |
| Append associativity | List induction | 2 | 0 | 27,676 | 29,218 |
| Length of append | List induction | 2 | 0 | 78,164 | 79,171 |
| Addition commutativity | Nat induction | 2 | 0 | 46,340 | 47,189 |
| Boolean De Morgan | Two Boolean case splits | 4 | 0 | 8,275 | 9,047 |
| Maximum commutativity | Split on order | 2 | 0 | 191,354 | 192,083 |
| Changed dependent premise (control) | Conjunction split | 2 | 0 | 3,348 | 4,084 |

All 12 sourced siblings needed independent solver calls. Across the five sourced pairs, measured work rose from 351,809 to 356,708 raw heartbeats, about 1.4%. The induction cases have different targets and the successor branches carry induction hypotheses. In the order split the target stays the same but the premises differ. The Boolean branches contain different constructor literals before reduction, which the exact fingerprint preserves even when the expressions reduce to the same equality. The dependent control has the same target in both branches and distinguishes premises about different values of a `Fin` index. The Phase 3 false near-match and positive reuse controls also reproduced.

**Reproduction.** Run `lake build`, then `lake env lean -j 1 -t 0 -DwarningAsError=true Helianthus/Benchmark/SiblingReuseTransfer.lean`. Both repetitions agreed exactly. All 12 declarations checked, with axiom dependencies limited to `propext` and `Quot.sound`. The fixture digest was `a5e870756e531e6a04e51972a709c691cb9fb2cdb6658f8556e4475ab5e44c3e`. [Transfer fixture](../Helianthus/Benchmark/SiblingReuseTransfer.lean)

**Review after experiment one.** This sample shows no transfer benefit for the frozen exact matcher. Keep it experimental. For the second bounded experiment, inspect sibling goals from existing recursive and case-split benchmarks for duplication after cheap constructor reduction. Then measure whether reusing a proof across those matches pays for normalization and lookup under a shared budget. Keep the differing-premise controls and count the cost on unmatched goals. The Boolean cases motivate this hypothesis, while their cheap closing tactic makes them a useful test of whether a new hit actually saves work.

## Phase 4 · Reduce closed Boolean targets before sibling proof reuse

**Hypothesis.** Weak-head reduction of the operands of closed Boolean equalities exposes repeated branch targets, and avoided solver calls outweigh the reduction and caching costs. Compare independent solving, exact reuse, and reuse after reduction under the same 200,000-heartbeat declaration limit. Each arm receives the same branches and closing tactic. The new opt-in tactic reduces the two operands before constructing the fingerprint. It keeps premise types exact and applies the cached proof to the original goal. Lean checks the resulting term using definitional equality. The existing exact tactic shares the driver with the reduced variant. Its previous transfer suite reproduced all outcomes and hit counts with small heartbeat differences.

**Protocol.** Replay De Morgan's law and add distributivity with eight Boolean branches. Try both `decide` and `rfl` to see whether savings persist across closers. Test list-map emptiness, induction on the length passed to `List.replicate`, and append length after list induction followed by another constructor split. These are adapted proof scripts for statements from the pinned Lean library. A false control presents two targets that reduce to the same equality, but only the first has a premise that implies it. [Boolean laws](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/Bool.lean#L163) · [List lemmas](https://raw.githubusercontent.com/leanprover/lean4/v4.36.0/src/Init/Data/List/Lemmas.lean) · [Append length](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/List/Basic.lean#L622)

| Statement and closer | Independent raw heartbeats | Exact reuse | Reduced reuse | Reduced hits / goals |
| --- | ---: | ---: | ---: | ---: |
| De Morgan, Decide | 8,292 | 9,730 | 5,440 | 3 / 4 |
| Distributivity, Decide | 13,919 | 15,010 | 6,503 | 6 / 8 |
| De Morgan, reflexivity | 17,543 | 18,307 | 8,252 | 3 / 4 |
| Distributivity, reflexivity | 30,192 | 31,311 | 10,971 | 6 / 8 |
| List-map emptiness | 10,269 | 10,983 | 11,041 | 0 / 2 |
| Replicate emptiness | 13,891 | 14,692 | 14,762 | 0 / 2 |
| Append length | 127,162 | 128,445 | 128,621 | 0 / 4 |

The exact cache had zero hits in every case. On Boolean branches the reduced matcher saved about 34–53% with Decide and 53–64% with reflexivity compared with independent calls. The two Boolean statements have four and eight branches. De Morgan reduces to one distinct equality and distributivity to two. The recursive and constructor-split List cases had zero hits and paid about 1–8% more than independent solving. The two emptiness cases include goals with open operands or distinct local contexts. Append length is a Nat equality, outside the normalization rule. The changed-premise control rejected the false branch. Weak-head reduction here uses Lean's existing resource limit and can be expensive on arbitrary closed Boolean expressions.

**Verification.** The build passed. Two runs of `lake env lean -j 1 -t 0 -DwarningAsError=true Helianthus/Benchmark/SiblingReuseReduction.lean` agreed exactly. All 21 scored declarations checked. The axiom audit found only `propext` and `Quot.sound` in the arithmetic closing cases, and the remaining cases were axiom-free. The tactic digest is `18f5741ff4030668ff26ae44b0bddcb295e7e6e4731e013703ef5e28256f3be8`. The fixture digest is `4a1151113f602ebeea7c6d0207107febc37fdf12f57dd1642e0e139d3c1e26ba`. [Experiment](../Helianthus/Benchmark/SiblingReuseReduction.lean)

**Review after experiment two.** Move the narrow retained method to Phase 5. Analyze proof transport under dependent local contexts and definitionally equal targets, and state the conditions under which saved closure cost pays for fingerprinting and reduction. Keep broader normalization and default scheduling experimental until an independently sourced workload shows repeated, expensive branch obligations.

## Phase 5 · Proof transport and cost of sibling reuse

**Frozen scope.** The tactic digest is `18f5741ff4030668ff26ae44b0bddcb295e7e6e4731e013703ef5e28256f3be8` and the fixture digest is `4a1151113f602ebeea7c6d0207107febc37fdf12f57dd1642e0e139d3c1e26ba`. The new Lean reference model formalizes dependent proof transport and the additive cost criterion. The runtime matcher and its tactic budget are frozen. [Lean model](../Helianthus/Theory/SiblingReuse.lean) · [Runtime matcher](../Helianthus/Search/SiblingReuse.lean)

**Soundness.** A telescope records the type of each local as a function of the preceding locals. The cached proof is a lambda over that telescope. Lean proves by induction on the telescope that applying this proof to a well-typed tuple of locals yields the source target at that tuple. If the source and destination targets have a common form at that tuple, equality transports the proof to the destination. The reference theorem takes explicit equalities. At runtime, definitional equality from weak-head reduction lets Lean check the application against the original target directly. The dependent-binder check exercised a `Fin n` local together with a reducible Boolean equality. A separate theorem exhibits a false branch with the same target as a provable branch and a different premise.

The runtime key abstracts each retained local type over the preceding locals, then abstracts the target over the full ordered context. Matching keys therefore supply the same telescope under renaming. On a hit, the current locals supply its arguments in order. The tactic omits elaborator auxiliary declarations and checks that the stored proof has no outstanding free variables or metavariables. It skips local definitions and contexts with unresolved term or universe metavariables. The correspondence between the implementation and the model follows by inspection. The Lean kernel separately checks the resulting proofs, including conversions.

**Coverage and termination.** The cache recognizes matching ordered contexts with structurally equal targets, plus the opt-in case where weak-head reduction of closed Boolean operands gives the same equality. Context reordering, extra irrelevant premises, and open Boolean operands can hide reusable proofs. Every successful hit substitutes for a solver call. Misses still depend on the supplied closing tactic, and search can fail when a tactic leaves goals open or the shared resource budget runs out. The outer traversal is finite for a finite initial list of sibling goals. Normalization and closure consume the ambient Lean budget. Even for closed Boolean operands, weak-head reduction can be expensive if the expressions invoke large computations.

**Cost.** In a paired additive model with equal closure work on representative goals, Lean proves that reuse is faster exactly when the work avoided on duplicate solver calls exceeds the cost of matching. That overhead includes fingerprint construction, reduction, cache operations, abstracting stored proofs, and applying cached proofs. With `U` representative goals, `H` repeats, uniform independent closure cost `c` and uniform per-goal overhead `f`, reuse wins precisely when `H · c > (U + H) · f`. This is a conditional cost model. Actual closing costs vary by target and proof state, and heartbeats measure the entire block. For `B` siblings there are at most `B` key attempts and at most `B` cached entries. The cache retains a key and a proof expression per stored representative until the invocation ends, so its expression storage depends on the sizes of those keys and proofs. Reduction work and proof-term checking have separate costs. A constructive upper bound for arbitrary closed-Boolean normalization would require restricting or independently bounding it.

The Phase 4 `decide` comparison illustrates the threshold. Distributivity avoided six calls and fell from 13,919 to 6,503 heartbeats. With no hits, the three List cases paid 772, 871, and 1,459 additional heartbeats respectively. These measurements support selective use in repeated Boolean branches, with the share of such branches in the wider ATP workload still unknown.

**Verification.** The full Lean build passed. The reference model and the reduction benchmark passed at trust level zero with warnings treated as errors. A separate Lean example checked transport across a dependent `Fin n` context and a definitionally equal target. The reference model's five public theorems have empty axiom dependencies. All 21 benchmark declarations replayed with the recorded heartbeat and hit counts.

**Disposition.** Retain the opt-in prototype. Return for a bounded integration experiment when an independently sourced ATP workload shows recurring expensive sibling obligations and enough duplicate closure work to justify matching. That experiment should measure whole-portfolio coverage, cost on open goals, and usefulness of verified partial results. Keep broader normalization parked until traces show repeatable misses caused by a specific normalization gap. For the next Phase 3 cycle, explore deterministic witness synthesis for existential list decompositions from membership or index constraints. Compare against general proof search and measure whether explicitly constructing the prefix and suffix improves coverage under the same budget.

## Phase 3 · Compose witnesses for existential list decompositions

**Gap and hypothesis.** General proof search may fail to construct the prefix and suffix around a distinguished element, even with evidence locating an occurrence. A small, deterministic set of goal-directed rules can recover such splits through nested list constructors. Keep the prototype for Phase 4 if it solves multiple composed goals that direct application of the membership theorem leaves open and offers a useful coverage or work advantage against general tactics. Park it if independent cases mostly reduce to one library lemma or require unsupported witness conditions.

**Mechanism.** For a goal of the form `∃ pre suf, xs = pre ++ x :: suf`, try the library's membership-to-decomposition theorem, an empty-prefix witness at the head, and backward steps through a cons or either side of an append. Each backward step shrinks the intended list expression and uses a checked lemma that extends the resulting prefix or suffix. The prototype uses Lean's bounded backtracking solver with depth eight and can consume local evidence. For the indexed goal form, construct `xs.take i` and `xs.drop (i + 1)`, prove that the prefix length is `i`, and expose `xs[i]` at the head of the remaining list using the bounds proof. The contribution here is the bounded composition of witness rules and the indexed goal entry point. The underlying list decomposition lemmas are established library results. [Tactic](../Helianthus/Search/ListDecomposition.lean) · [Membership decomposition](https://raw.githubusercontent.com/leanprover/lean4/v4.36.0/src/Init/Data/List/Lemmas.lean) · [Indexed drop](https://raw.githubusercontent.com/leanprover/lean4/v4.36.0/src/Init/Data/List/TakeDrop.lean)

**Pilot.** Use one direct membership goal, three composed goals, and an indexed goal. Keep a true boundary case whose prefix must exclude the distinguished element, plus a false control with membership evidence for an unrelated list. Compare Aesop, Grind, direct application of `List.append_of_mem` using an assumption, and a stronger membership baseline. The latter applies the library lemma then searches for membership through the same list constructors at depth eight. Each probe starts from the same goal snapshot and receives the same 200,000-heartbeat limit. A closure must have no remaining goals or unresolved metavariables. Probe timings count work before restoring the state. The structural proofs themselves finish the enclosing declarations and are checked by the kernel.

| Goal | Aesop | Grind | Direct lemma | Membership search | Structural witness search |
| --- | --- | --- | --- | ---: | ---: |
| Direct membership | Open | Open | 3,093 | 12,372 | 21,681 |
| Occurrence in the left branch of nested appends | Open | Open | Open | 61,473 | 107,168 |
| Occurrence under a cons in the right branch | Open | Open | Open | 113,116 | 548,868 |
| Occurrence at the head of a right branch | 196,214 | 42,703 | Open | 64,385 | 326,677 |
| Indexed decomposition with exact prefix length | Open | Open | Open | Open | 4,817 |
| Prefix excluding the element | Open | Open | Open | Open | Open |

Numbers show raw heartbeats for successful probes in one run. Structural search closed five cases against one each for Aesop and Grind. The stronger membership baseline closed all four membership cases with about 43–80% less work than structural search on those shared successes. The indexed result uses its explicit length constraint, which the membership baseline cannot discharge. The pilot shows complementary coverage from the index rule and a cost problem with generic backtracking over split rules. It does not establish a gain over the membership baseline on ordinary occurrence goals. The false control was rejected, and the true boundary case was independently checked using the library's stronger prefix theorem.

**Verification.** Run `lake build` and `lake env lean -j 1 -t 0 -DwarningAsError=true Helianthus/Benchmark/ListDecompositionCases.lean`. All five candidate proofs checked at trust level zero with only `propext` among their transitive axiom dependencies. The direct membership proof was axiom-free. Repeated runs agreed on closure outcomes and candidate heartbeats. [Pilot and controls](../Helianthus/Benchmark/ListDecompositionCases.lean)

**Disposition.** Advance the indexed route to Phase 4 on fresh instances, including goals where the index is identified by a local equality or lies on either side of an append. Compare against the existing direct `take`/`drop` construction and the membership-first route where applicable. Retain structural backtracking as a baseline. Revisit it if independently sourced goals reveal a recurring need to construct the actual prefix and suffix before discharging additional conditions, where a single unconstrained membership witness is insufficient.

## Phase 4 · Transport indexed list decompositions

**Hypothesis.** Constructing a witness on the part of a list that contains the selected element, then extending its prefix or suffix, uses less proof-search work than taking and dropping on the full append. A separate index-equality rule can transfer the recorded prefix length when the selected element uses a different index expression. Keep the Phase 3 entry point as the baseline and add the transport rules under `list_index_decomposition`.

**Protocol.** Use six constructed adaptations of the library's left and right append indexing laws and take/drop decomposition. Compare the Phase 3 tactic, direct application of the membership decomposition theorem, a handwritten take/drop proof, and the transport tactic from the same goal snapshot under the same 200,000-heartbeat limit. The handwritten append proofs use take and drop on the whole append, then rewrite its indexed element to the appropriate operand. The transport tactic proves the split on that operand and moves the other list into the prefix or suffix. Its alias rule checks index equality with a local assumption or Omega. Keep an arithmetically equivalent right index with the addition order reversed and a false prefix-length control. [Append indexing lemmas](https://raw.githubusercontent.com/leanprover/lean4/v4.36.0/src/Init/Data/List/Lemmas.lean) · [Indexed drop](https://raw.githubusercontent.com/leanprover/lean4/v4.36.0/src/Init/Data/List/TakeDrop.lean) · [Fixture](../Helianthus/Benchmark/ListIndexDecompositionCases.lean)

| Goal | Phase 3 | Handwritten take/drop | Transport |
| --- | ---: | ---: | ---: |
| Explicit alias | Open | 4,117 | 18,285 |
| Alias derived by arithmetic | Open | 33,903 | 49,776 |
| Index in left operand | Open | 82,801 | 37,563 |
| Index in right operand | Open | 130,910 | 49,635 |
| Plain index | 4,962 | 2,858 | 4,464 |
| Right index in opposite addition order | Open | 93,528 | Open |

The table gives raw tactic heartbeats for successful probes. The membership-only route left all six goals open because these targets also constrain the prefix length. Transport closed five goals, including four the Phase 3 tactic left open. It saved about 55% and 62% on the two append cases against the explicit whole-append construction. On the alias cases it spent extra work inferring which wrapper theorem to apply, and the arithmetic case also proved the equality. The reversed offset is provably equivalent, but the current append rule requires the syntactic form `xs.length + j`. The tactic rejected the false case, whose impossibility was checked separately by taking lengths of both sides. These are tactic-work comparisons on small symbolic goals. They leave end-to-end runtime and transfer across families open.

**Verification.** The full Lean build passed. Two runs of `lake env lean -j 1 -t 0 -DwarningAsError=true Helianthus/Benchmark/ListIndexDecompositionCases.lean` agreed exactly. The five transported proofs checked and used only `propext` and, for the arithmetic alias, `Quot.sound`. The open reordered-offset control has a separate Lean proof.

**Review after experiment one.** Retain append transport for a second bounded Phase 4 experiment. Test whether separating the requested prefix length from the position of the selected element lets a bounded arithmetic check recover reordered and reassociated offsets without erasing the canonical-case savings. Include nested appends and false offsets, and measure the additional work on misses under the same budget.

## Phase 4 · Check arithmetic offsets in nested list decompositions

**Hypothesis.** Compose a witness through nested appends at its canonical position, then use arithmetic to compare that position with the requested prefix length. This should recover reordered and reassociated offsets while keeping the existing tactic as the first attempt on canonical cases.

**Mechanism and protocol.** Reuse the two append transport lemmas with an explicit indexed witness as their premise. The new opt-in tactic `list_index_decomposition_arith` first calls the canonical tactic. On a miss it searches up to depth eight for an indexed decomposition of the original list at an inferred position. It then unfolds append lengths in the position equality and calls Omega. Both arms start from the same goal snapshot with the same 200,000-heartbeat budget. Tighten the shared probe so tactic recovery cannot count a proof with `sorry` as solved. Check three canonical goals, three reordered or nested offsets, a repeated-operand case, and a concrete false length. The nested and repeated goals are constructed adaptations, so these data test the intended mechanism. [Tactic](../Helianthus/Search/ListDecomposition.lean) · [Fixture](../Helianthus/Benchmark/ListIndexOffsetCases.lean)

| Goal | Canonical tactic raw heartbeats | Arithmetic fallback raw heartbeats |
| --- | ---: | ---: |
| Canonical right offset | 50,217 | 48,752 |
| Canonical left offset | 37,674 | 36,308 |
| Plain index | 4,690 | 5,631 |
| Reversed offset | Open (52,378) | 383,432 |
| Reassociated nested offset | Open (60,589) | 947,663 |
| Nested right-then-left route | Open (68,906) | 495,014 |
| Late occurrence of a repeated operand | Open (69,867) | Open (136,511) |

The fallback closed all three targeted arithmetic cases. Canonical append controls remained within 4% of their original work. The plain-index control added 941 raw heartbeats. The three new proofs cost 383,432–947,663 raw heartbeats, including the failed canonical attempt. The repeated-operand case exposes a limitation of selecting one witness before checking the offset: the same operand and index expression can describe several occurrences, and an earlier occurrence can have a different prefix length. If the final arithmetic check fails, this tactic does not backtrack into the witness search. A separate Lean proof selects the last operand in that control. The tactic rejected the false off-by-one claim and the fixture checked its negation by comparing lengths.

**Verification.** The full build passed. Build the prior fixture with `lake build Helianthus.Benchmark.ListIndexDecompositionCases`, then run `lake env lean -j 1 -t 0 -DwarningAsError=true Helianthus/Benchmark/ListIndexOffsetCases.lean`. Two runs agreed exactly. Lean checked all six tactic proofs and the separate repeated-operand proof. Their axiom dependencies lie within `propext` and `Quot.sound`. The tactic digest is `afec05c1e540ce03f4c07993c16d04340858f1fe1fac209219446732bc7acd2e` and the fixture digest is `d2fc9b18878c7c44474d4e3c3aeb2ed3159995640c1548dc6585da248f378336`.

**Review after experiment two.** Run one final Phase 4 comparison with arithmetic checking inside the bounded occurrence search. Compare with the existing two-stage fallback on the repeated-operand control and fresh nested cases. The deciding question is whether deterministic occurrence routing can recover the requested occurrence and reduce work on false and unmatched offsets without imposing material overhead on canonical goals.

## Phase 4 · Check the offset while routing to a list occurrence

**Hypothesis.** If the requested offset is checked while a route can still be abandoned, a later matching occurrence can be used when an earlier one has the wrong prefix length. Compare against the two-stage fallback, which checks arithmetic after committing to one witness. Both methods try the same canonical tactic first.

**Mechanism and protocol.** The new opt-in `list_index_decomposition_routed` tactic starts from the repositioning lemma, which creates a witness goal and a position-equality goal. It tries closing the witness directly, then descending through the left and right append operands in order. At a candidate occurrence, success requires both the bounds evidence and the arithmetic equality after unfolding append lengths. Failure restores the goals before trying the next route. The traversal allows at most seven append steps, and both methods use the same 200,000-heartbeat limit. The pilot includes the previously missed last occurrence, a fresh middle occurrence, a fresh nested append with a unique matching operand, a canonical control, and a false offset checked separately by taking lengths. [Tactic](../Helianthus/Search/ListDecomposition.lean) · [Fixture](../Helianthus/Benchmark/ListIndexRoutingCases.lean)

| Goal | Two-stage raw heartbeats | Routed raw heartbeats |
| --- | ---: | ---: |
| Canonical right offset | 51,388 | 48,216 |
| Last occurrence of a repeated operand | Open (140,484) | 213,454 |
| Middle occurrence of a repeated operand | Open (97,473) | 156,282 |
| Unique occurrence in a nested append | 877,976 | 176,333 |
| False prefix length | Open (213,899) | Open (244,257) |

Routing recovered both repeated-operand goals and cut work by about 80% on the fresh nested goal. It preserved the canonical success in the same cost range. It used about 14% more work on the concrete false offset. The results establish the benefit of retaining alternatives for repeated operands in these constructed cases. They do not establish lower cost on misses generally or isolate how much of the nested-case saving came from the narrower choice of rules.

**Verification.** The full build passed. Build the shared probe with `lake build Helianthus.Benchmark.ListIndexDecompositionCases`, then run `lake env lean -j 1 -t 0 -DwarningAsError=true Helianthus/Benchmark/ListIndexRoutingCases.lean`. Two runs agreed exactly. All four routed proofs checked with axiom dependencies within `propext` and `Quot.sound`. The tactic digest is `1f4c637d618418e7a5ebb03b4a66a5d861b692c3e3e88992009c164d8e760308` and the fixture digest is `9ba253e40840c12619c9962615044696199608dd1ff36d630956a090ab8c52f0`.

**Review after experiment three.** Close the bounded Phase 4 round and move the retained routed tactic into Phase 5. Prove the relation between append routes and prefix lengths, state coverage under the depth limit and assumptions on arithmetic closure, and bound the cost of exploring alternate routes. Keep the tactic opt-in. Consider portfolio integration after an independently sourced suite shows recurring indexed decomposition goals and measures the cost of open or false cases.

## Phase 5 · Soundness and coverage of indexed append routes

**Frozen scope.** The tactic digest is `1f4c637d618418e7a5ebb03b4a66a5d861b692c3e3e88992009c164d8e760308` and the benchmark digest is `9ba253e40840c12619c9962615044696199608dd1ff36d630956a090ab8c52f0`. The Lean reference model represents an append expression as a tree. A route identifies a subtree and records its starting offset in the whole list. A route can stop at the root of any subtree, descend left with the same offset, or descend right and add the left list's length. Distinct positions can have the same operand list. The runtime tactic constructs proofs from the original expressions and their lengths. Its correspondence to the reference rules follows by inspection, and Lean checks the resulting proof terms. [Reference model](../Helianthus/Theory/ListDecomposition.lean) · [Frozen tactic](../Helianthus/Search/ListDecomposition.lean)

### Soundness and bounded coverage

Lean proves by induction on the route that an in-bounds index `i` in an operand starting at offset `o` supplies a split at prefix length `o + i`. The base case uses take and drop on the selected operand. Going up from a left branch extends the suffix, and going up from a right branch prepends the left list to the prefix. The model also checks that the resulting position is strictly below the whole list's length. An arithmetic proof of `o + i = requested` transports the split to the requested length. A separate Lean example with three identical two-element operands finds the element at local index one in the last operand at position five. It also checks that reaching the middle operand requires more than one append step. [Split and bounds theorems](../Helianthus/Theory/ListDecomposition.lean#L67)

The reference enumeration contains exactly the routes within its depth bound. Both directions of this equivalence are checked in Lean. The tactic first tries the canonical rules, then visits these candidate paths in root, left, right order, restoring the state on a rejected branch. A coverage claim for the executable requires the goal to match the supported existential shape, the local index and operand to be identifiable by the tactic's unification, the bounds evidence and offset equality to close with its local tactics, and the ambient resources to last through that route. The model's enumeration theorem does not establish completeness of Lean unification or Omega in arbitrary contexts. A witness outside the seven-step bound, requiring a different list representation or a rejected arithmetic proof, can remain open. A failed search leaves the goal open without drawing a conclusion about validity. [Enumeration theorem](../Helianthus/Theory/ListDecomposition.lean#L63)

### Termination and cost

In the reference model each descent consumes one unit of fuel. With depth bound `d`, Lean proves that the number of candidates is strictly less than `2^(d + 1)`. The maximum is attained structurally by a full binary append tree with depth `d`, counting the internal nodes as stop candidates. The routed fallback therefore has at most 255 structural candidates at depth seven, besides the canonical attempt. If the visible tree has `N` nodes, the bound is also at most `N` for that tree. This counts route positions even when their operands denote equal lists. The tactic explores alternatives sequentially, with at most `d + 1` active route frames. [Candidate count theorem](../Helianthus/Theory/ListDecomposition.lean#L101)

For a run visiting `V` positions, the structural work consists of at most a constant number of rule attempts per visited position. A single attempt may still incur Lean unification, normalization, proof construction, and state restoration costs. An admissible stop can also run arithmetic on its offset. Writing `A_k` for the work of the local checks at candidate `k`, the modeled checking contribution is the sum of the `A_k` over attempted candidates, with no input-independent constant claimed for each check. An offset expression has at most `d` added left-subtree length terms before simplification. The reference enumeration materializes candidates, while the executable uses depth-first tactic state. The stack bound alone does not bound bytes retained in Lean's metavariable states or certificates. Phase 4 measured about 80% less work on the fresh nested example and about 14% more work on the false offset. Those measurements fit the distinction between stopping at a useful candidate and paying to explore alternatives on a miss.

**Verification.** The build and the trust-level-zero theory check passed. All seven reference theorems were audited and depend only on `propext` and `Quot.sound`. The routed benchmark reproduced the four proof results, false control, and all heartbeat counts with the frozen tactic. The model digest is `e9bf018aac6f0bfdc59c94408def9d59daec817ba15ad1e1bcc3b91df3f79a8b`.

**Disposition.** Keep routing opt-in and park broader normalization. Return for bounded integration when an independently sourced workload shows recurring indexed decompositions and can measure their coverage alongside work on open goals. For the next Phase 3 cycle, investigate combining distinct sufficient conditions from failed searches into a single verified conditional result. Compare a guarded disjunction of independently verified conditions against the ATP's best single condition, with compactness and replay cost measured on both proof and refutation goals.

## Phase 3 · Combine verified sufficient conditions

**Gap and hypothesis.** When full proof or refutation search is inconclusive, the CLI ranks conditional candidates by obligation count and size, then returns the first that replays. Two approaches can expose different sufficient conditions for the same target. If Lean checks both `C₁ → G` and `C₂ → G`, a case split on `C₁ ∨ C₂` yields one certificate that covers either condition. The same rule applies with `G` replaced by the negated goal. Advance if both polarities can be composed and independently replayed with compact conditions. Park the method if fresh candidates are mostly equivalent or redundant, or joined replay cost consistently outweighs the additional conditions.

**Prototype.** The experimental `#atp_join_conditions` command takes two named conditions from the existing extraction workflow. It inspects the actual Lean theorem types, checks that both conclusions match the original `atp_target`, rejects definitionally equal premises, and rejects a disjunction that definitionally repeats the original target. It constructs the proof via `Or.elim` and exports a certificate with the existing exporter. The production CLI still selects its first verified candidate. Selection beyond a pair, logical implication between premises, and cases where an alternative repeats the target up to propositional equivalence remain open. [Prototype](../Helianthus/Search/Partial.lean)

**Pilot.** Use two constructed goals over opaque Nat definitions so a simplifier cannot decide the premises from their bodies. On the proof side, partial solvers choose different disjuncts and discharge the accompanying quantified arithmetic facts. On the refutation side, they specialize the same universal claim at zero and one. Rank the two single conditions using the CLI's ordering and compare the first with the disjunction. The replay harness verifies both source certificates and the combined certificate against independently reconstructed propositions in fresh Lean processes. Separate controls require rejection of duplicate premises and a proof with a mismatched conclusion. [Experiment](../benchmarks/partial_conditions.py)

| Polarity | Best single bytes | Joined bytes | Best single proof nodes | Joined proof nodes |
| --- | ---: | ---: | ---: | ---: |
| Proof | 14,929 | 40,543 | 487 | 1,333 |
| Refutation | 1,696 | 7,343 | 53 | 239 |

Both joined conditions admit either of the two alternatives and replayed on both runs. Certificates were about 2.7 and 4.3 times the best single sizes. The kernel declaration step took roughly 0.77–0.81 ms for the single proof and 1.39–1.54 ms for the joined proof. On the refutation it took roughly 0.20 ms for the single result and 0.33–0.34 ms for the join. Fresh-process timing was around one second and was dominated by startup on this small pilot. The samples demonstrate composition and cost. They do not establish how frequently useful alternatives occur in ordinary search.

**Replay limitation found during setup.** A candidate involving an inline `Classical.choice` proof pretty-printed a reference to `atp_target._proof_1` in its condition. The fresh evaluator could not elaborate that generated name, even for the original single condition. The pilot uses named opaque constants in an approved benchmark import instead. The existing condition-printing issue remains relevant to later CLI integration.

**Verification.** Run `lake build Helianthus.Search.Partial Helianthus.Benchmark.PartialConditionsCases` and `python3 -m benchmarks.partial_conditions`. Two runs agreed on all certificate sizes, node counts and verdicts. All twelve certificates replayed within the existing axiom policy. The full Lean build passed.

**Disposition.** Advance to a bounded Phase 4 comparison using candidates produced by the full partial-search schedule on fresh goals. First measure how often the verified candidates actually cover different sufficient conditions after deduplication and a bounded implication check. Compare the best single with a join capped at two useful alternatives, and track construction time, certificate size, and replay cost separately for proof and refutation. Keep the prototype outside the default CLI until that benefit is measured.

## Phase 4 · Screen partial-condition joins from the full search schedule

**Hypothesis.** The full partial-search schedule sometimes produces two verified sufficient conditions that cover different situations. Deduplication and bounded implication checks should remove alternatives that add no mathematical information, including disjunctions that merely restate the target.

**Protocol.** Use five fresh constructed statements over opaque fixture symbols, covering arithmetic disjuncts, a deliberately redundant disjunct, a conjunction, a universal goal, and an opaque control. Run all eleven partial-search attempts used by the CLI with the usual 25,000-heartbeat cap per attempt, including refutation at zero and one, on both polarities. Keep the normal ordering by count, expression size, and tactic order. Group identical printed conditions and replay candidates until one verifies for each group. Compare the best verified single condition with alternatives in rank order. Each comparison gives three independent 2,000-heartbeat entailment checks to Lean, one in each direction between the conditions and one from the target to their disjunction. A proved implication between conditions makes a union unnecessary. A proved implication from the target to the disjunction makes the disjunction logically equivalent to the target. A failed probe is inconclusive. Replay a joined certificate only for the first pair that passes this filter. [Harness](../benchmarks/partial_condition_transfer.py) · [Lean entailment probe](../Helianthus/Benchmark/PartialConditionTransfer.lean)

| Statement | Proof, produced / replayed distinct | Refutation, produced / replayed distinct | Retained join |
| --- | ---: | ---: | --- |
| Arithmetic disjuncts | 5 / 3 | 3 / 2 | — |
| Redundant disjunct | 5 / 3 | 3 / 2 | — |
| Conjunction | 3 / 1 | 5 / 4 | — |
| Universal inequality | 0 / 0 | 2 / 2 | Refutation |
| Opaque control | 0 / 0 | 0 / 0 | — |

The schedule produced 26 conditional candidates. All 17 distinct printed conditions replayed. Six polarities had at least two verified conditions, and the filter proved redundancy for nine of the ten pairs it checked. The only retained join refutes `∀ n : Nat, values n ≥ n + 1` under `values 0 = 0 ∨ values 1 < 2`. The best single used the first condition alone. The added alternative lets the user refute the target by a violation at index one as well as index zero. A separate Lean check instantiated the schema with a function that violates the inequality only at index two and satisfies neither condition, confirming that the joined condition does not exhaust the ways to refute the schema.

The joined certificate used 44,443 bytes and 1,481 proof nodes, compared with 24,541 bytes and 819 nodes for the best single. Kernel declaration time rose from about 0.77 ms to 1.24 ms. Standalone replay took about 1.25 s for both certificates. Each three-check entailment batch took roughly 1.29–1.64 s including a fresh Lean process. These are single-run timings and are dominated by process overhead at this scale.

During development, the weaker entailment probe accepted a conjunction refutation whose joined condition merely expressed De Morgan's law. Lean checked the reverse implication using Boolean identities on propositions, and the final probe applies those identities before structural search. In the final run no entailment process timed out. The screen remains incomplete and could admit other equivalent conditions.

**Verification.** The full Lean build and benchmark module build passed. Reproduce with `lake build Helianthus.Benchmark.PartialConditionTransfer Helianthus.Benchmark.PartialConditionsCases` and `python3 -m benchmarks.partial_condition_transfer`. The final harness digest is `70905d6229085fa4b63651bf628211a0be42212306c208e31ae1bd4079a09b86`, and the entailment probe digest is `116c5570fa67aaa14d7f14c950f8f9011e8533a1db681eed2e83c905d11d2093`.

**Review after experiment one.** Keep joins experimental. One of ten searched polarities yielded a useful join on this diagnostic suite, and most pairs were redundant. Test a different use of the same verified entailments in the next bounded experiment. When one condition provably implies another, compare replacing the incumbent with the weaker single condition against the existing size-first ranking. Batch the checks to measure whether the additional choices justify their cost. Include fresh goals where the weaker condition is syntactically larger and both remain strictly stronger than the target.

## Phase 4 · Prefer a verified weaker single condition

**Hypothesis.** Ranking exclusively by expression size can discard a condition that applies in more situations. A bounded entailment check can justify promoting a larger but weaker condition. Batching the same checks should reduce process overhead when several candidates compete.

**Protocol.** Run the full partial-search schedule on five fresh constructed proof or refutation targets, and use the replayed size-first winner as the incumbent. In rank order, compare it with each other verified condition. Promote the first alternative if Lean proves the incumbent implies it, and the bounded probe finds neither the reverse implication nor a proof that the original target implies the alternative. The last two checks guard against promotions for equivalent conditions and restatements. Missed implications are inconclusive. Replay validates every candidate before selection. For each target, compare one batch of three checks per pair against the same checks in separate Lean processes per pair. Require identical proved-implication sets from both modes. [Ranking experiment](../benchmarks/partial_condition_ranking.py) · [Entailment probe](../Helianthus/Benchmark/PartialConditionTransfer.lean)

| Target | Verified distinct conditions | Ranking decision |
| --- | ---: | --- |
| Refute indexed equalities | 2 | Promote the larger, verified weaker condition |
| Refute indexed inequalities | 2 | Keep incumbent. The propositional probe misses the arithmetic implication |
| Prove the disjunction with a restatement | 2 | Keep incumbent. Lean proves the larger alternative restates the target |
| Prove the disjunction with incomparable premises | 3 | Keep incumbent. The other single premise is incomparable under the probe, and the remaining one restates the target |
| Opaque control | 0 | No conditional result |

The equality refutation moved from `f 0 ≠ 3` to `f 0 = 3 → f 1 ≠ 4`. Lean checked that the first premise implies the second. Separate checked controls over arbitrary `f` confirm strictness of both comparisons in this schema. Choosing `f n = n + 3` except at one makes the new condition hold while the old condition fails. Choosing the same function except at two refutes the full target while neither returned condition holds. The promoted condition grew from 27 to 53 expression nodes and the certificate from 25,999 to 39,044 bytes. Both replayed. The index-order case missed the analogous improvement from `2 < f 0` to `f 0 ≤ 2 → 3 < f 1`. A separate Omega proof confirms this implication, and analogous concrete functions verify the strictness of both comparisons for that schema.

The batched and isolated processes proved the same implications. On the one target with two pairs, the two runs used 1.84–1.89 s batched and 3.06–3.41 s isolated, about 40–45% less wall time. Targets with one pair require one process either way, with wall-time differences in either direction. This comparison measures process overhead among entailment checks. The existing size-first CLI avoids their cost entirely.

**Verification.** The full build passed. Run `lake build Helianthus.Benchmark.PartialConditionTransfer Helianthus.Benchmark.PartialConditionsCases` and `python3 -m benchmarks.partial_condition_ranking`. Both repetitions agreed on candidate counts, replay results, implications, and promotions. The experiment reused the existing candidate collection and standalone replay for all nine distinct conditions. The ranking harness digest is `2e45e47857057045a1bbf447e2cb42e79a4ef56b79d669fc3d4816538712e378`. The production CLI still uses its existing ranking.

**Review after experiment two.** Run one final bounded Phase 4 experiment on arithmetic entailment. Add a separately budgeted arithmetic fallback for Nat inequalities after the propositional check. Test whether it recovers the missed order condition and transfers to fresh arithmetic goals while preserving the restatement guard. Compare coverage and batch cost against the current propositional probe before considering integration.

## Phase 4 · Add arithmetic entailment to partial-condition ranking

**Hypothesis.** A separately budgeted Omega check on unresolved entailments recovers useful weaker Nat conditions missed by the propositional probe. The extra checks can share a Lean process and can also prevent promotions when a proposed condition restates the target arithmetically.

**Protocol.** Replay the previously missed indexed-order case. Add two fresh indexed refutations, with scaled bounds and an affine relation between values, plus a proof-side arithmetic restatement, incomparable bounds, and an opaque control. Generate candidates with the full partial-search schedule, independently replay each distinct condition, and keep the size-first winner as the starting point. Compare the same ranking rule with the propositional batch alone and with Omega on every unresolved implication. Each propositional attempt has 2,000 heartbeats and each arithmetic fallback has a separate 1,000-heartbeat limit. Both arms use one Lean process per batch. A promotion requires a checked implication from the incumbent, and the probes must find neither a reverse implication nor proof that the original target implies the alternative. A missed implication remains inconclusive. [Benchmark](../benchmarks/partial_condition_arithmetic.py) · [Entailment probes](../Helianthus/Benchmark/PartialConditionTransfer.lean)

| Target | Propositional ranking | With bounded Omega | Incumbent bytes | Selected bytes with Omega |
| --- | --- | --- | ---: | ---: |
| Indexed order | Keep incumbent | Promote weaker condition | 34,330 | 55,499 |
| Scaled order | Keep incumbent | Promote weaker condition | 48,662 | 85,686 |
| Affine order | Keep incumbent | Promote weaker condition | 50,157 | 77,990 |
| Arithmetic restatement | Promote a restatement | Keep incumbent | 18,819 | 18,819 |
| Incomparable bounds | Keep incumbent | Keep incumbent | 15,226 | 15,226 |
| Opaque control | Open | Open | — | — |

Omega recovered the old order miss and both fresh inequality improvements. Each promoted condition also permits a violated bound at index one when the zero-index premise holds. Separate Lean checks instantiated the fresh schemas with concrete functions to witness the strict gain over the incumbents and a failure at a later index covered by neither returned condition. The arithmetic restatement is a separate benefit. The propositional probe established that `values 0 = 0` implies `2 * values 0 ≤ 4`, but missed that the whole disjunctive target implies the latter. Omega proved that second implication and blocked the promotion. It established no dominance between the incomparable bounds.

The promoted proof certificates cost about 55–76% more bytes than the incumbent certificates. In the first run, the five propositional batches took about 1.70–1.89 s each, and the combined batches took about 1.70–2.08 s. The largest observed increase in that run was 0.18 s. These wall times include Lean startup and do not independently isolate the cost of the arithmetic prover.

**Verification.** The full build passed. Reproduce with `lake build Helianthus.Benchmark.PartialConditionTransfer Helianthus.Benchmark.PartialConditionsCases` and `python3 -m benchmarks.partial_condition_arithmetic`. Both runs agreed on counts, entailments, ranking decisions, and certificate sizes. All 12 distinct candidate conditions replayed independently per run. Both batch variants agreed on the propositional proofs. The arithmetic harness digest is `7ac4d71182b8f9b88fb047744971a574fc12136c0bd5322b6b08daf0980ceff3` and the Lean probe digest is `368bba1785bbde6712a4765ac9dbdce030612fc4bab696f269b3933204fdaeb2`.

**Review after experiment three.** Close the bounded Phase 4 round and move the retained ranking rule to Phase 5. Formalize which proof-backed replacement decisions preserve or weaken a sufficient condition, which conclusions require proving both directions, and why failed probes cannot certify strictness. Analyze the cost of capped checks, batching, and replay. Keep the ranking experimental until independently sourced ATP goals establish a useful promotion rate and acceptable overhead.

## Phase 5 · Soundness and cost of partial-condition ranking

**Frozen scope.** The partial search and join implementation is `9f05ac6402e84ec28146f6c3d5d3b37fda4ea9290b0f37f3e1a5886b1c3d7cff`. The entailment probe is `368bba1785bbde6712a4765ac9dbdce030612fc4bab696f269b3933204fdaeb2` and the arithmetic harness is `7ac4d71182b8f9b88fb047744971a574fc12136c0bd5322b6b08daf0980ceff3`. The reference model distinguishes valid sufficient conditions, proof-backed comparisons, and the work budget for screening. [Lean reference model](../Helianthus/Theory/PartialConditions.lean)

### What the checked implications establish

For target `G`, a replayed certificate for `B → G` establishes that `B` is sufficient. A separately checked implication `A → B` establishes that every input satisfying the incumbent `A` also satisfies `B`. Both are needed. Lean checks a counterexample showing that an incumbent's proof and the forward comparison alone cannot establish sufficiency of the weaker alternative. If the reverse implication is also checked, the two premises are equivalent. Similarly, a checked `G → B` together with the certificate `B → G` makes the returned condition a restatement of the target. The same facts apply with `G` replaced by its negation. If two conditions are independently sufficient, the model also proves soundness of their disjunction by case analysis. [Coverage and restatement proofs](../Helianthus/Theory/PartialConditions.lean#L5)

In a family indexed by inputs, strict weakening needs the forward implication at every input and a counterexample to the reverse implication. Lean proves the classical equivalence between failure of the universally quantified reverse implication and existence of an input satisfying the alternative but violating the incumbent. The experimental probes return either a checked proof or a miss. A timeout, an exhausted tactic, or an unsupported formula yields no proof of the opposite. The model exhibits an accepted pattern in which both misses occur even though the premises are identical and both restate the target. The ranking therefore preserves coverage of the incumbent when it promotes an alternative, but does not certify strict improvement or proper partiality from missing proofs. Phase 4 used separate concrete functions to establish those properties for the promoted inequality schemas. The heuristic picks the first eligible alternative in the original size order and gives no global optimum over the candidate pool. [Strictness and probe rules](../Helianthus/Theory/PartialConditions.lean#L30)

### Screening, batching, and replay

For `n` independently replayed distinct candidates, the incumbent is compared to each of `n − 1` alternatives in a star around the incumbent. Each pair supplies the forward implication, reverse implication, and target-to-alternative check. The frozen procedure attempts three propositional checks per pair and at most three arithmetic fallbacks. The reference model proves the upper bound of `6(n − 1)` checks and a sum of assigned limits of at most `9,000(n − 1)` Lean heartbeats, using saturated subtraction for an empty pool. These limits count the configured proof-check budgets, with elaboration, declaration, startup, and reporting costs accounted for separately. Batching reduces screening process launches from one per pair to one per nonempty batch. It leaves the comparison count linear. A full all-pairs search would instead need quadratically many comparisons. [Budget bounds](../Helianthus/Theory/PartialConditions.lean#L72)

Candidate extraction and independent replay have separate costs. If `r` extraction attempts export certificates, grouping exact printed conditions may collapse several certificates to one condition. A failed replay within a group can require trying another certificate, so at most `r` replay attempts are needed to collect the ranked pool. Size-first selection can stop at its first successful replay. A promotion chooses a certificate already replayed during collection, whereas joining constructs and checks an additional certificate. The bytes and kernel cost depend on the particular proof terms. Phase 4 observed 55–76% larger certificates for the three arithmetic promotions and substantial process savings from putting multiple comparisons into one batch. Those results give cost examples under the frozen settings and do not establish a universal runtime or size bound.

**Verification.** The full Lean build and trust-level-zero reference check passed. The ten theorems were audited with `#print axioms` and used only `propext`, `Quot.sound`, and `Classical.choice`. All six frozen arithmetic benchmark cases reproduced their verified candidates, comparisons, selected conditions, and certificate sizes. The theory digest is `d3cd1575b8405939962a737ed19aa3188f909503f37789fa2b8915b160ea39de`.

**Disposition.** Retain the experimental ranker and join rule. Return for bounded CLI integration when independently sourced partial-search workloads show recurring nonredundant alternatives or useful weaker conditions. Measure the promotion and join rates, additional replay cost, and total latency on open goals under a shared budget. Include conditions whose printed forms need to survive independent reconstruction. For the next Phase 3 cycle, investigate verified finite-graph reachability evidence. Test whether deterministic graph search can produce either a checked path or a checked reachable-set obstruction, using the same input encoding and budget as a general-purpose baseline.

## Phase 3 · Produce checked paths and separating sets for finite graphs

**Gap and hypothesis.** General proof search may miss a canonical route through a concrete directed graph and may have no direct way to certify that a target is unreachable. Test whether a deterministic graph search can return either a path or a separating set whose verification is substantially simpler than the search. Retain the approach for Phase 4 if it closes multiple nontrivial goals on both polarities and the certificates replay. Park it if independent transfer is narrow or certificate checking dominates the cost without a coverage advantage.

**Method.** Represent a finite directed graph as an explicit edge list over Nat vertex labels. The proposition is inductively defined by reflexivity and a forward edge followed by a reachable suffix. The opt-in `graph_reachability` tactic searches breadth-first with an array queue, list-based membership, and input-order tie-breaking. It marks a vertex when enqueued and carries a reverse path in each queue entry. A found path omits the initial vertex, so the ordinary empty path proves reflexivity. On queue exhaustion the candidate separating set consists of the vertices discovered from the start. Search fuel is the edge count plus two, covering the intended upper bound of one start plus one newly discovered vertex per edge and a final queue check. The Lean theorem for a path uses checked edge membership at each hop and verifies the last vertex. The non-reachability theorem checks that the set contains the start, excludes the target, and is closed under all edges, then inducts on any hypothetical path. The kernel checks these concrete conditions after search. The pilot applies standard breadth-first search to a checked two-polarity interface. The underlying graph algorithm is established. [BFS reference](https://ocw.mit.edu/courses/6-006-introduction-to-algorithms-spring-2020/6afd7e9a85d7d36e204533569f9fccf6_MIT6_006S20_r09.pdf#page=3) · [Implementation](../Helianthus/Search/GraphReachability.lean)

**Pilot.** Compare with default Aesop, default Grind, and Aesop given the reachability constructors. Use the same six concrete propositions and 200,000-heartbeat tactic limit. The graphs include a branching diamond with a repeated edge, cycles, a self-loop, disconnected components, and isolated vertices. The probes restore the goal state between runs and exclude output with unresolved holes. Each graph result also closes a theorem checked by Lean. [Pilot](../Helianthus/Benchmark/GraphReachabilityCases.lean)

| Goal | Graph evidence | Graph raw heartbeats | Aesop with constructors |
| --- | --- | ---: | --- |
| Through the diamond | Two edges | 73,134 | Open |
| Around the cycle | Two edges | 56,514 | Open |
| Across disconnected cycles | Three-vertex separating set | 70,284 | Open |
| Against edge direction | One-vertex separating set | 17,741 | Open |
| From isolated vertex to itself | Empty path | 11,359 | 68,870 |
| From isolated vertex to another | One-vertex separating set | 25,329 | Open |

Default Aesop and Grind left all six goals open. Both runs agreed on the graph tactic's heartbeat counts and all outcomes. The expected diamond path goes through vertex one, and the disconnected case yielded the set consisting of vertices zero, one, and two. A malformed path and a set missing a required successor both failed their Boolean checks. The tactic also left attempts at the wrong polarity open. Standalone certificate export and trust-level-zero replay succeeded on the diamond path and the disconnected-cycle refutation, at 38,173 and 44,025 bytes respectively. The full Lean build passed and all six scored proofs passed the axiom audit. The tactic digest is `07ef8034c099d5cd408b004e0ec4611eeb76a475955c7357b9466879ea9efe80` and the fixture digest is `9a1b5a3ec2206be6945dfc6d58c62efa5488ed9aca6f97138977cb7f33dad65e`.

**Reproduction.** Run `lake build` and `lake env lean -j 1 -t 0 -DwarningAsError=true Helianthus/Benchmark/GraphReachabilityCases.lean`. To replay externally, use the original closed proposition as `atp_target`, solve it with `graph_reachability`, export the resulting theorem with `#atp_export`, and check the certificate with the standalone verifier. The tactic accepts closed goals in the prototype's reachability encoding. This comparison uses small constructed graphs and does not establish transfer to other encodings or an advantage over established graph-search implementations.

**Disposition.** Advance to Phase 4. Compare the frozen edge-list search with an adjacency-indexed BFS under the same certificate checks, on fresh independently sourced graph shapes with both reachable and unreachable pairs. Measure search separately from proof construction and replay to see whether indexing savings reach the verified result. Retain orientation, duplicate-edge, and isolated-vertex controls.

## Phase 4 · Index outgoing edges for checked graph reachability

**Hypothesis.** Building adjacency buckets once cuts the cost of finding neighbors during BFS, especially when a barrier requires visiting the entire reachable component. Keep the queue, visited-list representation, edge order, budget, and certificate checker shared between the edge-list and indexed routes.

**Protocol.** Use the cube skeleton and Petersen graph as independent graph shapes. Encode undirected edges in both directions for the reachable cases. Construct negative controls by orienting cube edges in increasing label order, duplicating the Petersen component without connecting the copies, and querying an isolated vertex after adding a duplicate cube edge. Include a sparse-label case. The indexed route builds dense source buckets in input order and falls back to the edge-list route when the bucket count would exceed 4,096. It checks the same original edge-list proposition and uses the same path and barrier theorems. Search counters cover Lean reduction and witness normalization. Certificate counters cover constructing and assigning the checked proof. Standalone replay is timed separately. [Cube generator](https://networkx.org/documentation/stable/reference/generated/networkx.generators.small.cubical_graph.html) · [Petersen generator](https://networkx.org/documentation/networkx-3.4/_modules/networkx/generators/small.html#petersen_graph) · [Benchmark](../benchmarks/graph_reachability_transfer.py)

| Graph and query | Edge-list search raw heartbeats | Indexed search raw heartbeats | Certificate bytes, either route |
| --- | ---: | ---: | ---: |
| Cube antipodes | 368,761 | 460,513 | 128,923 |
| Oriented cube, reverse direction | 34,787 | 93,502 | 67,320 |
| Petersen, reachable pair | 455,703 | 581,674 | 158,053 |
| Two Petersen components | 1,042,951 | 1,309,368 | 339,100 |
| Cube with duplicate edge and isolated target | 414,986 | 505,827 | 138,135 |
| Sparse labels, edge-list fallback | 20,370 | 22,336 | 12,493 |

The indexed tactic hit Lean's default recursion-depth limit on the Petersen case in preflight. The scored run applied the same depth limit of 4,096 to both tactics, with the checker retaining its ordinary settings. Indexing increased measured search work by about 22–28% on the four nontrivial dense traversals and by about 169% on the reversed cube, where the reachable set has a single vertex. The sparse case did a width pass before falling back and used about 10% more work. Tactic-side certificate construction stayed around 1,700–1,800 raw heartbeats. That counter excludes theorem finalization and export. The two schedules produced byte-identical certificates on every case, and standalone replay ranged from about 1.1 to 1.2 seconds per certificate. The experiment measures the combined cost of building buckets, traversing, and reducing the resulting witness in Lean. It does not isolate which step explains the loss.

**Verification.** Run `lake build` and `python3 -m benchmarks.graph_reachability_transfer`. All 12 certificates replayed. The Phase 3 control fixture also passed at trust level zero with warnings treated as errors after sharing the BFS driver.

**Review after experiment one.** Keep the edge-list route as the default. Test an executable search over decoded concrete edges in the next bounded round, with the same kernel-checked path and barrier obligations. Measure parsing, search, and certificate construction separately. This can test whether the indexing loss comes from evaluating the search through Lean reduction or persists in executable search.

## Phase 4 · Execute decoded graph searches outside Lean reduction

**Hypothesis.** The earlier adjacency-indexing loss came partly from reducing the search in Lean's metaprogramming evaluator. Decode the concrete edge list and endpoints into ordinary Lean data, run the existing BFS functions directly, and reify the witness as a literal list. The final path or barrier theorem still checks that list against the original graph proposition. Compare the two executable routes on the six transfer cases and a constructed 128-edge graph made from two disconnected 64-cycles. Rerun edge-list reduction on two representative controls. Record decoding time, executable search time, tactic-side proof construction time, and standalone kernel replay separately. [Benchmark](../benchmarks/graph_reachability_runtime.py) · [Implementation](../Helianthus/Search/GraphReachability.lean)

| Graph | Decode, edge-list route (ms) | Executable edge-list search (ms) | Executable indexed search (ms) | Standalone kernel declaration, edge-list route (ms) |
| --- | ---: | ---: | ---: | ---: |
| Cube antipodes | 0.537 | 0.196 | 0.198 | 5.47 |
| Oriented cube, reverse direction | 0.329 | 0.067 | 0.118 | 3.83 |
| Petersen, reachable pair | 0.526 | 0.170 | 0.194 | 7.36 |
| Two Petersen components | 0.885 | 0.324 | 0.252 | 23.29 |
| Cube with duplicate edge and isolated target | 0.490 | 0.185 | 0.210 | 9.50 |
| Sparse labels | 0.202 | 0.081 | 0.095 | 1.20 |
| Two 64-cycles | 2.696 | 3.466 | 0.549 | 565.05 |

The two matched edge-list controls used 2,915 versus 368,722 raw heartbeats on the cube and 6,145 versus 1,042,912 on the disconnected Petersen pair, including decoding and witness construction in the executable measurement. Executable indexing was roughly comparable or slower on most small graphs and reduced search time from about 3.47 ms to 0.55 ms on the constructed larger control. These are individual stage timings, so the small differences are provisional. The executable indexed route allocated slightly more measured heartbeats on every paired case even where wall time fell. The two executable routes produced byte-identical certificates. The executable and reduction controls produced differently serialized proof terms with the same witness kind and length and passed the same checker. Tactic-side proof construction took about 0.55–0.72 ms. On the larger case the 844,620-byte barrier certificate took about 0.49–0.57 s at the standalone kernel declaration step, showing that faster traversal leaves substantial verification work on this input.

**Verification.** The full build and Phase 3 controls passed. All 16 certificates independently replayed. Run `lake build` and `python3 -m benchmarks.graph_reachability_runtime`. The tactic digest is `9adc24e08e9919f83efaa79a1ed632d5c24103e73067395d72e4a9cd0419ad69` and the harness digest is `babee4ece225237ecbaad92ed6867fd7bdd6b1f6616f5ecadb2eadf4ff100991`.

**Review after experiment two.** Retain both executable routes as experimental. Run one final Phase 4 comparison on barrier verification. Compare the current list-membership certificate with a representation that checks membership more directly while proving closure against the original edges. Use larger reachable components, a malformed barrier control, and identical standalone replay settings. Decide whether certificate verification can improve independently of traversal before beginning Phase 5.

## Phase 4 · Pack graph barriers into bit masks

**Hypothesis.** Checking a bit at a vertex label costs less than searching the separating-set list for each tested edge endpoint. Compare list and bit-mask certificates using the same executable edge-list BFS and the same original reachability proposition. The proof of non-reachability uses the same closure induction in both checkers.

**Protocol.** Pack the vertices discovered by BFS into a natural number and test membership with `Nat.testBit`. The mask checker independently tests that the start bit is set, the target bit is clear, and every input edge preserves membership. Use the list certificate for barriers containing a label of 4,096 or above. Test the oriented cube, disconnected Petersen components, disconnected 64-cycles, a new pair of disconnected 128-cycles, and a sparse-label control. Check a malformed mask containing vertices zero and one while omitting required successor two. Keep the replay environments and limits the same for both encodings. [Implementation](../Helianthus/Search/GraphReachability.lean) · [Benchmark](../benchmarks/graph_barrier_transfer.py)

| Graph | Barrier vertices | List certificate bytes | Packed certificate bytes | List kernel check (ms) | Packed kernel check (ms) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Oriented cube, reverse direction | 1 | 68,480 | 67,150 | 4.27 | 3.16 |
| Two Petersen components | 10 | 350,700 | 331,380 | 24.75 | 13.35 |
| Two 64-cycles | 64 | 844,620 | 716,920 | 466.37 | 38.54 |
| Two 128-cycles | 128 | 1,687,610 | 1,431,180 | 1,968.43 | 65.62 |
| Sparse-label barrier | 2 | 15,685 | 15,685 | 1.41 | 1.49 |

The table uses first-run timings for the standalone kernel declaration step. Packed certificates saved about 15% of bytes on the two cycle cases. On the largest case the kernel step was about 30 times faster and total standalone replay fell from 3.54 to 1.59 seconds. The sparse-label control fell back to the list encoder and emitted the same bytes. The malformed mask failed and the corresponding complete mask passed. Packing changes the representation of discovered vertices. It leaves the original edge list in the certificate and still checks closure against every edge.

**Verification.** The full Lean build and trust-level-zero graph controls passed. Reproduce with `lake build` and `python3 -m benchmarks.graph_barrier_transfer`. Both runs replayed all ten certificates and produced identical bytes for each encoding across repetitions. The tactic digest is `3f67cb4a9db3519090b94bc8fb6604fb60725522bfdf0ace1a9e5d4c9a2915b8` and the benchmark digest is `0e080d8ff08fcdf67f5f8b240c2e94101b6a757f4c162686327663f1e4d40815`.

**Review after experiment three.** Close the bounded Phase 4 round and retain executable BFS and the packed barrier as opt-in methods. Move to Phase 5 to analyze termination and coverage for finite edge lists, verify the connection between packed bits and the discovered set, and give checking-cost bounds that account for label width. Use a later portfolio round to measure transfer to larger independently sourced directed graphs before changing the default tactic.

## Phase 5 · Coverage and certificate costs for finite graph search

**Frozen scope.** The solver digest is `3f67cb4a9db3519090b94bc8fb6604fb60725522bfdf0ace1a9e5d4c9a2915b8` and the barrier benchmark digest is `0e080d8ff08fcdf67f5f8b240c2e94101b6a757f4c162686327663f1e4d40815`. The reference theorems use the actual reachability relation and Boolean checkers. The executable search and tactic remain frozen. [Lean model](../Helianthus/Theory/GraphReachability.lean) · [Solver](../Helianthus/Search/GraphReachability.lean)

### Packed barriers

The reference packer folds bitwise OR over the masks with just bit `v` set, for each vertex label `v`. Lean proves by induction that testing bit `v` of the result is exactly membership in the original vertex list. Duplicate labels and order have no effect on the result of a membership check. Substitution proves equality of the packed and list checker outputs for every edge list and pair of endpoints. Both check that the start is in the set, the target stays outside it, and every edge out of the set stays in the set. Closure and induction on a hypothetical path then establish non-reachability. A length bound on labels also bounds the mask: if all labels are below `W`, the packed number is below `2^W`. The current tactic packs only when all discovered labels are below 4,096. Its checker still reads every original edge and also handles endpoint labels outside the mask. [Packing and equivalence theorems](../Helianthus/Theory/GraphReachability.lean#L10)

### Queue coverage and termination

Lean proves that extending a witnessed path by a graph edge gives reachability of the newly discovered vertex. The coverage theorem uses four invariants. The start is discovered, every discovered vertex has a path, every discovered vertex was processed at exhaustion, and every successor of a processed vertex was discovered. It follows that a vertex is reachable exactly when it is in the discovered set. The executable maintains these invariants by inspection of its queue transitions: the initial queue contains the start, an edge extension stores the child's reverse path, and each expansion scans all outgoing edges before moving the cursor. The bucket construction groups by source and preserves input order, so it supplies the same outgoing edges as a scan. Checking the target upon dequeue permits early success. At queue exhaustion, the invariant supplies the separating set. [Coverage theorem](../Helianthus/Theory/GraphReachability.lean#L51)

Enqueue-time marking prevents repeat visits. Every enqueued vertex belongs to the start plus the destinations of the input edges. Lean proves that any duplicate-free list drawn from that domain has at most `E + 1` entries, for `E` input edges, and that this allows at most `E + 2` checks including the final empty-queue check. This is the fuel used by both search routes. The proofs establish the mathematical exhaustion and fuel arguments under the stated invariants. They do not mechanize refinement of the array queue or certify that tactic elaboration stays within its resource limit. Closed graphs that reduce to concrete edges are the supported entry point. Failure to elaborate, decode, or verify leaves the goal open. [Fuel bound](../Helianthus/Theory/GraphReachability.lean#L61)

### Search and checking costs

With `R` visited vertices, scanning all edges at every expansion tests at most `R E` sources. Indexed expansion builds the buckets once, then scans the outgoing edges of expanded vertices. It still checks whether a destination has been seen against a list of up to `R` entries, so it does not have the linear bound of an adjacency-indexed BFS with constant-time visited membership. A path with `h` hops needs up to `h E` edge comparisons in the current list-based path checker. For a barrier of `S` vertices, the list checker performs at most `2 E + 2` membership tests, each costing up to `S` vertex equality comparisons. The packed checker replaces these with bit tests against a mask of at most `W` bits. In a word-array cost model a single bit read is constant time, while an implementation that shifts a multiprecision value can spend work proportional to its word length. No constant-time guarantee is claimed for Lean kernel reduction. In both encodings the edges remain in the proof, and rendering, kernel checking, and serialization have separate costs. The Phase 4 gains measure the actual behavior on the constructed cycle controls.

**Verification.** The full Lean build, trust-level-zero reference check, and malformed-mask controls passed. All seven public theorems passed the axiom audit. The frozen barrier rerun independently replayed ten certificates and reproduced their exact digests. The theory digest is `7f702c00fe30c7fd8336334c8debd0f3f565e198bb458e7d2437bb1efe0473db`.

**Disposition.** Retain the executable and packed methods as opt-in. Return for a bounded portfolio comparison when independently sourced directed graphs show recurring reachability queries across multiple sizes and label densities. Measure proof and refutation coverage, work on open and unsupported goals, and certificate replay. For the next Phase 3 cycle, investigate deterministic synthesis of modular contradiction certificates for inconsistent integer congruences. Compare a solver that constructs explicit contradiction witnesses with general arithmetic proof search.

## Phase 3 · Construct gcd witnesses for inconsistent integer congruences

**Gap and hypothesis.** Two local congruences about the same integer expression can contradict even when their literal moduli and residues differ. A tactic that searches directly for the shared gcd obstruction may spend less work than general integer arithmetic. Retain it for transfer if it closes several forms under a shared budget, materially reduces work, and rejects a compatible control.

**Mechanism.** Read hypotheses of the form `m ∣ x - a` with literal integer modulus and residue. Scan them in declaration order. For each pair with the same syntactic center `x`, compute `gcd(m,n)` and screen the difference `b - a` by remainder. On a candidate, Lean checks the concrete nondivisibility proposition and applies the gcd divisibility facts to both original hypotheses. Subtracting the two divisible expressions cancels the center and gives the forbidden difference. The rule checks against the actual local hypotheses. This is the established gcd obstruction for the generalized Chinese remainder theorem, applied as an opt-in search tactic. [Generalized CRT notes](https://www.math.uci.edu/~ndonalds/math180a/notes-full.pdf#page=44) · [Implementation](../Helianthus/Search/IntCongruence.lean)

**Protocol.** Compare the tactic with Omega and Grind at a shared limit of 200,000 heartbeats per probe. Use six constructed inconsistent systems with ordinary, negative, large, and zero moduli, a nonlinear center, and a later contradictory pair. Check satisfiable compatible and coprime systems with concrete witnesses. Include a goal whose centers agree only after a local equality is substituted. [Pilot](../Helianthus/Benchmark/IntCongruenceCases.lean)

| Contradiction | Witness gcd | Specialized raw heartbeats | Omega raw heartbeats | Grind raw heartbeats |
| --- | ---: | ---: | ---: | ---: |
| Parity clash | 2 | 13,402 | 66,030 | 44,409 |
| Negative modulus and residue | 6 | 14,134 | Open | 44,115 |
| Large shared factor | 500,001 | 13,387 | 65,987 | 44,400 |
| Nonlinear center | 7 | 13,864 | 66,419 | 53,268 |
| Later contradictory pair | 3 | 13,528 | 172,905 | 54,331 |
| Zero modulus | 8 | 13,675 | 52,383 | 43,913 |

The tactic and Grind closed all six supported goals. Omega closed five. The specialized proof used about 68–75% fewer tactic heartbeats than Grind on the shared successes. The late clash checked two same-center pairs and excluded the unrelated center from arithmetic screening. It rejected the compatible mixed-context control. On the equality-transport case it left the goal open until substituting the equality, while both general tactics closed the original. This is a narrow constructed pilot. It does not establish wider coverage or an advantage for goals outside the matched hypothesis form.

**Verification.** Run `lake build` followed by `lake env lean -j 1 -t 0 -DwarningAsError=true Helianthus/Benchmark/IntCongruenceCases.lean`. The full build passed. Two runs agreed on outcomes, gcd witnesses, and all specialized heartbeat counts. The six tactic proofs used only `propext` and `Quot.sound`. The large-gcd and negative-modulus cases also replayed as standalone certificates at 19,999 and 23,599 bytes.

**Disposition.** Advance to Phase 4. Freeze the current divisibility-form tactic and test independently sourced congruence systems, including compatible systems with checked witnesses. Compare with the two general tactics under the same budget. Use an explicit remainder-to-divisibility conversion as a separate arm so the cost and coverage effect of extending the front end are visible.

## Phase 4 · Screen remainder equations for congruence conflicts

**Hypothesis.** Convert remainder equations into divisibility evidence only for a selected conflicting pair. This should extend coverage to ordinary remainder notation without paying to elaborate a conversion for every local hypothesis. The existing divisibility entry point remains available. Both routes share the pair scan and gcd certificate. The new tactic also accepts the equality with the remainder expression on the right.

**Protocol.** Take the incompatible mod-10/mod-8 example from NPTEL as a matched divisibility and remainder pair. Change the final residue of its compatible three-modulus example from 11 to 10, and change the second residue in Carnegie Mellon's Exercise 3.3.46 from 15 to 14. The perturbations and mixed Lean encodings are constructed. Check the source systems with witnesses 33, 146, and 15 respectively. Include a single out-of-range remainder equation as a boundary. Measure the candidates and general tactics from the same goal state under a 200,000-heartbeat budget. [NPTEL lecture](https://archive.nptel.ac.in/content/storage2/courses/111103020/module2_lec4.pdf) · [Carnegie Mellon exercise](https://www.math.cmu.edu/~cnewstea/teaching/old/teaching/15-151-N17/infdesc.pdf#page=160) · [Transfer fixture](../Helianthus/Benchmark/IntCongruenceTransfer.lean)

| Goal | Divisibility-only | Remainder-aware | Omega | Grind |
| --- | ---: | ---: | ---: | ---: |
| Lecture pair, divisibility | 14,179 | 13,361 | 66,144 | 44,696 |
| Same pair, remainder | Open | 15,140 | 65,527 | 95,004 |
| Perturbed lecture system, mixed and reversed | Open | 15,819 | 116,510 | 103,333 |
| Perturbed exercise, mixed | Open | 13,939 | 66,021 | 75,428 |
| Single out-of-range remainder | Open | Open | 43,613 | 55,067 |

The successful probe counts are raw heartbeats from the first run. The new tactic closed three additional goals over the divisibility-only route. It used about 81–86% fewer raw heartbeats than Grind on those three, which both general tactics also closed. The two encodings of the lecture pair used the same gcd witness, and the remainder form added about 1,800 raw heartbeats within the remainder-aware tactic. The compatible control was rejected. The out-of-range equation has no valid solution, but the pair checker requires two congruences and does not use the range of a Euclidean remainder.

**Verification.** The full build and Phase 3 controls passed. Run `lake build Helianthus.Benchmark.IntCongruenceCases` and `lake env lean -j 1 -t 0 -DwarningAsError=true Helianthus/Benchmark/IntCongruenceTransfer.lean`. Two runs agreed on outcomes, gcd witnesses, and specialized heartbeat counts. All four candidate theorems passed the axiom audit, and the mixed, reversed triple independently replayed as a 24,928-byte certificate.

**Review after experiment one.** Retain the remainder-aware method. The next bounded experiment should test whether a cheap single-equation remainder-range check closes the observed boundary without materially slowing compatible or conflicting in-range systems. Keep the pairwise gcd rule and witness path fixed while comparing range-enabled and range-disabled variants. Keep general equality transport as a separate hypothesis.

## Phase 4 · Reject impossible integer remainder ranges

**Hypothesis.** A cheap range scan can catch impossible single equations while preserving the gcd path and adding little cost on in-range systems. With nonzero integer modulus `m`, Lean's Euclidean remainder lies between zero inclusive and `|m|` exclusive. The new tactic checks literal moduli and residues before the pair scan. On a violation it checks that the modulus is nonzero and that the residue is outside the range, then applies the library's `Int.emod_eq_iff`. Modulus zero skips this rule and still participates in the existing gcd route. Both variants use the same conversion and gcd certificate. [Implementation](../Helianthus/Search/IntCongruence.lean) · [Fixture](../Helianthus/Benchmark/IntCongruenceRangeCases.lean)

**Protocol.** Test an upper-bound equality, a negative residue in a reversed equation, and a residue above the absolute value of a negative modulus. Retain an in-range conflict, a zero-modulus pair conflict, a compatible in-range system, and a valid negative remainder at modulus zero. The two compatible controls have concrete witnesses checked in Lean. Measure pair-only and range-enabled variants from the same proof state under a 200,000-heartbeat budget. Run both probe orders to control for cache reuse. Compare the first position in each order, because running a probe second substantially lowered measured work even after proof-state restoration.

| Goal | Pair-only first raw heartbeats | Range-enabled first raw heartbeats |
| --- | ---: | ---: |
| Remainder equal to positive modulus | Open (662) | 22,315 |
| Negative residue | Open (1,209) | 21,280 |
| Residue above absolute value of negative modulus | Open (665) | 21,984 |
| In-range pair conflict | 16,237 | 16,255 |
| Zero-modulus pair conflict | 14,813 | 14,831 |
| Compatible in-range system | Open (2,094) | Open (2,135) |
| Valid negative remainder at modulus zero | Open (652) | Open (671) |

The range check closed all three single-equation contradictions. Grind closed all three, and Omega left the negative-modulus case open. Both specialized variants kept the same witnesses on the pair conflicts. In both probe orders the incremental range cost was 18 raw heartbeats on each conflict, 41 on the compatible system, and 19 on the valid zero-modulus case. These are small constructed systems. The measured overhead describes this fixture and does not bound cost in larger local contexts.

**Verification.** The full build passed. Run `lake build Helianthus.Benchmark.IntCongruenceCases` and `lake env lean -j 1 -t 0 -DwarningAsError=true Helianthus/Benchmark/IntCongruenceRangeCases.lean`. Repeat with `-Datp.rangeFirst=true` to reverse the two specialized probes. Both orders agreed on proof outcomes. The five scored proofs used only `propext` and `Quot.sound`, and the negative-modulus proof independently replayed as a 26,490-byte certificate. The tactic digest is `49319bf7845ee24e62e123fbe6f351c0580e2281bc968bfc8ed4e46706b3dc06` and the fixture digest is `64b802c25de75d85ce2bc8189dfdd0239489945cad0e4feefbb8000383392eb2`.

**Review after experiment two.** Run one final Phase 4 experiment on local equalities between congruence centers. Keep the direct gcd fast path. On a miss, compare syntactic matching with a bounded equality search that transports a selected congruence to a shared center. Include a chained equality, an irrelevant equality, and compatible controls to see whether the gain justifies the additional search. Then reassess the thread for Phase 5.

## Phase 4 · Transport congruences across local equalities

**Hypothesis.** A short equality path can connect congruences that qualify for the gcd test but have syntactically different centers. Keep direct range and gcd matching first. On a miss, screen arithmetic incompatibility before searching for a path. Build a graph from local integer equalities, include both orientations with their proofs, and search breadth-first in declaration order up to four equality steps. Transport one divisibility proof along the checked path and reuse the gcd certificate. [Tactic](../Helianthus/Search/IntCongruence.lean) · [Fixture](../Helianthus/Benchmark/IntCongruenceTransportCases.lean)

**Protocol.** Test a direct conflict, a nonlinear center linked to a local alias, a three-link path with a reversed equality and an irrelevant equality, and a true boundary requiring five links. Keep two satisfiable controls, one with disconnected centers and one where equal centers carry compatible residues. Compare direct and transport-enabled tactics in both probe orders under a shared 200,000-heartbeat limit. Use each tactic's first-position measurement to limit the cache effect observed in the previous experiment.

| Goal | Direct first raw heartbeats | Transport-enabled first raw heartbeats |
| --- | ---: | ---: |
| Direct conflict | 14,299 | 14,720 |
| Nonlinear alias | Open (786) | 19,077 |
| Three-link path | Open (855) | 22,236 |
| Five-link path | Open (1,593) | Open (10,102) |
| Disconnected centers | Open (819) | Open (2,947) |
| Compatible linked centers | Open (749) | Open (3,229) |

Both probe orders agreed on closure. Transport recovered the alias and the chain, at roughly 72% fewer raw heartbeats than Omega on both. Omega and Grind also closed the five-link goal. The direct control added 421 raw heartbeats, about 3%. The two satisfiable controls remained open, at an additional roughly 2,100–2,500 raw heartbeats. The depth-limit miss cost another 8,509. These are constructed goals and demonstrate transfer across explicit equalities in the supported encoding. The tactic compares whole center expressions and does not search for congruence under function application or derive additional linear equalities.

**Verification.** The full build and original congruence controls passed. Reproduce with `lake build Helianthus.Benchmark.IntCongruenceCases` followed by `lake env lean -j 1 -t 0 -DwarningAsError=true Helianthus/Benchmark/IntCongruenceTransportCases.lean`. Add `-Datp.transportFirst=true` for reverse probe order. The three specialized proofs used only `propext` and `Quot.sound`. The equality chain independently replayed as a 25,349-byte certificate. The tactic digest is `e2ca55cd78f04786a6b3c917ebf2641616ff6198478a44bb2c576f89cb9b13f9` and the fixture digest is `8b95f658395d6cf31aaf9a85cca13a7c3e476d9ecc864066e84baebe12d75f6d`.

**Review after experiment three.** Close the bounded Phase 4 round. Retain the range-aware and equality-transport tactics as opt-in methods. Move to Phase 5 to prove the scope of the pairwise gcd criterion, the soundness of equality transport, and the behavior of zero moduli and out-of-range remainders. Bound the separate costs of scanning pairs and searching equality paths. Defer stronger center normalization until an independently sourced workload shows recurring misses attributable to it.

## Phase 5 · Soundness and completeness of congruence screening

**Frozen scope.** The tactic digest is `e2ca55cd78f04786a6b3c917ebf2641616ff6198478a44bb2c576f89cb9b13f9` and the equality-transport fixture digest is `8b95f658395d6cf31aaf9a85cca13a7c3e476d9ecc864066e84baebe12d75f6d`. The new reference module proves the arithmetic and equality facts used in the retained rule. The tactic and budgets are frozen. [Lean model](../Helianthus/Theory/IntCongruence.lean) · [Tactic](../Helianthus/Search/IntCongruence.lean)

### Exactly when a pair conflicts

Lean proves that `m ∣ x − a` and `n ∣ x − b` have a common integer solution exactly when `gcd(m,n) ∣ b − a`. Necessity follows by subtracting the two differences after passing to the gcd. For sufficiency, the Lean proof constructs signed Bézout coefficients `u,v` using Euclidean recursion on the second operand's absolute value. If `b − a = gcd(m,n) · k`, the witness is `a + m · (u · k)`. Its differences from `a` and `b` are multiples of `m` and `n` respectively. The proof covers negative and zero moduli. Lean also proves that the actual nonzero-remainder test is equivalent to incompatibility, including when the gcd is zero. [Pair criterion and witness](../Helianthus/Theory/IntCongruence.lean#L35)

For a finite system on one shared integer center with nonzero moduli, the generalized Chinese remainder theorem extends pairwise compatibility to simultaneous compatibility. Divisibility by a negative modulus is equivalent to divisibility by its absolute value. The many-modulus nonzero result is taken from the cited theorem. The reference model separately verifies the finite-system case with a zero modulus: a constraint `0 ∣ x − a` fixes the value to `a`, and compatibility of every other constraint with it suffices. A separate Lean check exercises a signed modulus paired with zero and an inconsistent pair with both moduli zero. [Generalized CRT, Theorem 2.14](https://archive.nptel.ac.in/content/storage2/courses/111103020/module2_lec4.pdf) · [Zero-modulus theorem](../Helianthus/Theory/IntCongruence.lean#L58)

For `m ≠ 0`, Lean checks that the remainder equation `x % m = a` is equivalent to the conjunction of `0 ≤ a`, `a < |m|`, and `m ∣ x − a`. For `m = 0` it is equivalent to `x = a`. The range check and pair screening thus preserve the mathematical constraints of a fully recognized system. Nonliteral moduli or residues, unrecognized forms, and relationships involving distinct centers beyond supported equality paths fall outside this coverage. A compatible extracted subsystem may still be part of an inconsistent larger context. The tactic returns contradictions when found and leaves other goals open. [Remainder theorems](../Helianthus/Theory/IntCongruence.lean#L73)

### Equality paths and cost

Lean proves that composing a path of checked integer equalities gives equality of its endpoints and transports a divisibility proof across that equality. The executable starts with the source, explores both directions in declaration order, and marks a vertex when enqueued. By inspection of that breadth-first loop it searches the extracted graph for paths of at most four edges. Its coverage depends on recognizing both congruences, finding their syntactic centers in the graph, and completing within Lean's budget. The proof of transport is independent of the path limit. The theory does not certify the elaborator's queue implementation or extend the graph to equalities under function application. [Equality transport](../Helianthus/Theory/IntCongruence.lean#L83)

With `n` decoded hypotheses, direct screening compares at most `n(n−1)/2` pairs and performs gcd arithmetic only for pairs that match the center. The range scan makes at most one constant-count set of literal comparisons per recognized remainder equation. After the fast path misses, transport may perform arithmetic on all pairs but only searches for equality paths for arithmetically conflicting pairs. With `q` extracted equalities and `V₄` expanded vertices in a bounded search, that search scans at most `2q V₄` directed edges. Here `V₄ ≤ 2q + 1`, since a search can reach only the source and endpoints in the graph. The fallback repeats the search for each conflicting pair. This yields `O(n² q(q+1))` edge examinations in the worst case, apart from scans to find congruences and the cost of arithmetic, expression equality, elaboration, and proof checking. The retained proof uses at most four equality steps per transported certificate. Phase 4 observed about 3% overhead on the direct control and greater work on misses. Those are measured examples under a shared budget, with no universal runtime saving implied.

**Verification.** The full build and all congruence fixtures passed. The reference module passed Lean trust level zero with warnings treated as errors. Its nine public theorems passed an axiom audit with dependencies limited to `propext` and `Quot.sound`. The reference model digest is `1f08f38865e8ef81cbfa857be488358028b1a217790a582bdac4e7a3effacff9`.

**Disposition.** Retain the congruence tactics as opt-in. Return for bounded integration when independently sourced ATP problems show recurring congruence contradictions and support measuring extra cost on unsupported, compatible, and open goals. Park stronger normalization until traces identify a repeated equality or encoding gap. For the next Phase 3 cycle, investigate explicit matching and obstruction certificates for finite bipartite graphs. Compare deterministic augmenting-path search against a direct finite-assignment baseline, checking both successful matchings and deficient subsets in Lean.

## CLI follow-up · Look up imported proofs of a disjunct

An imported theorem can be an exact match for one branch while ordinary CLI search only returns a conditional proof. The CLI now includes `disjunction-library` after reflexivity and decidability. After introductions it recognizes an outer disjunction and tries Lean's library search on the left branch, then the right. For each branch the cap is 25,000 Lean heartbeats or one quarter of the remaining global budget, whichever is smaller. Each failed or resource-limited attempt restores the branch state. The resulting proof uses the ordinary standalone certificate replay. Users can select the lookup explicitly with `--solver disjunction-library`. [Tactic](../Helianthus/Search/Playground.lean) · [CLI](../atp.py)

The regression module contains an untagged theorem of an irreducible proposition. The default CLI found the theorem on the left, and explicit solver selection found it on the right after the left failed. Both certificates independently replayed. The regression uses an imported local Lean module. It establishes that theorem lookup is wired into the CLI and leaves Mathlib-scale recall and indexing costs for a separate benchmark. [CLI tests](../benchmarks/test_playground.py)

## CLI follow-up · Measure disjunct lookup on a pinned Mathlib slice

**Protocol.** Use Mathlib v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with its matching Lean, Batteries, and Aesop revisions. Scope imports to the module for each family. Test exact matches for arbitrarily large primes, distributivity of set intersection over union, and irrationality of square root two. Place the matching theorem on the left for primes and on the right for the other two. Each family also has a false near match checked by a separate Lean oracle. Run the CLI's forward search under the former portfolio, the current portfolio, and disjunct lookup alone. Each arm uses 200,000 Lean heartbeats and the usual 3,072 MB Lean memory cap. The 90-second process timeout allows for the initial import load. The oracle is separate from the proof search and every success must replay. [Benchmark](../benchmarks/mathlib_disjunctions.py) · [Reproduction](../benchmarks/README.md#imported-theorem-lookup-on-mathlib-disjunctions) · [Pinned Mathlib release](https://github.com/leanprover-community/mathlib4/releases/tag/v4.36.0)

| Goal | Former portfolio | Current portfolio | Lookup alone |
| --- | --- | --- | --- |
| Prime lower bound, exact left | Open (0.894 s) | Verified (3.656 s) | Verified (3.272 s) |
| Set distributivity, exact right | Verified by Grind (0.036 s) | Verified (3.148 s) | Verified (3.106 s) |
| Irrational square root, exact right | Open (0.255 s) | Memory error | Memory error |
| Prime upper bound, false | Open (0.179 s) | Open (3.898 s) | Open (3.722 s) |
| Set intersection variant, false | Open (0.286 s) | Open (3.594 s) | Open (3.247 s) |
| Irrational square roots of zero and one, false | Open (0.107 s) | Memory error | Memory error |

Times are the tactic-stage times from one run per arm. Lookup was the winning tactic for both verified current-portfolio goals. The prime certificate contains `Nat.exists_infinite_primes`. The set certificate contains `Set.inter_union_distrib_left` and is 5,954 bytes, compared with 567,257 bytes for Grind, about 99% smaller. The current ordering spends several seconds on lookup before reaching Grind on the set goal. The two completed near misses added about 3.3–3.7 seconds of tactic time, and no false goal received proof credit.

The irrationality module loaded and both oracle propositions checked. Both arms that invoke lookup then hit Lean's configured memory ceiling during tactic execution. The former portfolio exited normally with an open goal on both. The per-branch heartbeat caps therefore do not contain all resource failures of library lookup. An abort at this stage prevents later tactics in the same process from trying the goal. The result is scoped to the three imported modules and one measured run per arm. It establishes a useful recovered theorem, a proof-size tradeoff, and a resource failure worth addressing before broadening the feature. [Raw results](../results/mathlib-disjunctions-v4.36.0.jsonl)

**Verification.** Lean checked all six oracle labels and independently replayed all five successful certificates. The pinned dependencies built successfully. The harness digest is `38b9cfd617f851229ad7bb0300e08f8a7a4de7d008ca8eff40ec6ff55dcda609`.

**Next experiment.** Keep this research direction and isolate the lookup so a memory failure cannot abort ordinary search. Compare current ordering against lookup invoked after cheaper tactics, using this suite as a regression and a separate family for transfer. Measure coverage, open-goal cost, and certificate size to decide whether the saved proof work warrants early lookup.

## CLI follow-up · Isolate disjunct lookup and schedule it after ordinary search

**Change.** Run disjunct lookup in its own Lean worker. The default portfolio calls it after the ordinary tactics leave the goal open. Explicit solver order is preserved by splitting contiguous ordinary tactics and lookup into separate stages. A failed lookup records its status and diagnostic, and a memory abort or timeout leaves later requested stages available. The sampler runs once before the chosen solvers. The lookup worker gets at most 50,000 heartbeats and at most half the remaining budget, with a minimum of one heartbeat when there is still budget. If a worker aborts before reporting its work, the scheduler charges the assigned cap. Successful certificates still use independent replay against the original goal. [Implementation](../atp.py) · [Usage](../README.md#try-proof-search-on-your-own-statement)

**Protocol.** Rerun the six Mathlib cases with late lookup and with lookup isolated after reflexivity and decidability. Add set-image distribution and a false intersection variant as a fresh transfer family. Match Lean import scope, axiom policy, nominal aggregate tactic budget, per-process timeout, and memory limit. Compare total forward-search wall time, including worker imports and proof export, and separately record certificate size. Lean checks the labels in an independent oracle process. [Benchmark](../benchmarks/mathlib_disjunctions.py)

| Goal | Late isolated lookup | Early isolated lookup |
| --- | --- | --- |
| Prime lower bound | Verified by lookup, 7.29 s | Verified by lookup, 6.57 s |
| Set distributivity | Verified by Grind, 1.49 s | Verified by lookup, 5.94 s |
| Irrational square root | Contained memory limit, 12.00 s | Contained memory limit, 13.15 s |
| Prime reversed bound | Open, 7.04 s | Open, 8.54 s |
| Set wrong connective | Open, 6.37 s | Open, 7.89 s |
| Irrational square roots of zero and one | Contained memory limit, 11.21 s | Contained memory limit, 13.12 s |
| Set-image union | Verified by Grind, 1.67 s | Verified by lookup, 5.83 s |
| Set-image wrong connective | Open, 6.95 s | Open, 8.37 s |

Late and early isolation both proved three goals. Late scheduling avoided a lookup process on the two set successes, saving about four seconds each. It took about 0.71 s longer on the prime goal, which needed lookup either way. Both prime certificates were 2,512 bytes. The set distributivity and image certificates were roughly 567 KB through Grind and 5.95 KB and 5.42 KB through lookup. Both schedules contained the four previously fatal memory-limit events across the two irrational cases and left those propositions open to the CLI's later recovery logic. The explicit early schedule still ran ordinary tactics after the failed lookup. On completed negative controls, late scheduling saved roughly one extra Lean process launch over the early split. Lookup retains a measurable cost on open disjunctions. [Raw results](../results/mathlib-disjunctions-isolated-v4.36.0.jsonl)

The timings are a single paired run per goal and include startup. They motivate late lookup as the default for this scope while keeping explicit lookup selection available to users who prefer the library proof. Isolation addresses the fatal failure mode. It does not make the current library index fit the irrationality import.

**Verification.** `lake build` succeeded. Three targeted CLI regressions passed, covering native lookup memory abort, exact matches on either disjunct, and verified conditional recovery. Lean checked all eight oracle labels and independently replayed all six successful certificates across the two schedules.

**Disposition.** Keep the resource-isolated schedule. The next experiment should compare the existing library search against a bounded direct-match index of imported theorem conclusions. Start with the failed irrationality cases and separate exact-match controls, and measure memory, misses, and replayed proof quality under the same worker limits.

## Phase 4 follow-up · Scan imported theorem conclusions under a memory limit

**Hypothesis.** The irrationality failures came from building and querying Lean's general library-search index. A direct theorem application can use a small amount of additional memory by scanning already imported signatures. Keep an explicit solver if it verifies the square-root-of-two disjunction within the existing worker limit and proves a fresh exact-match goal while rejecting the false controls. Keep the general lookup available for any coverage the direct scan loses. The comparison is against Lean's `LibrarySearch.librarySearch` under the same outer branch and worker budgets.

**Mechanism.** Visit imported modules in reverse environment order and examine only theorem and axiom-shaped signatures. For each disjunct, strip leading binders from the candidate type and compare rigid syntax to depth 12, treating theorem bound variables as wildcards. Try Lean's ordinary theorem application with fresh universes on surviving candidates. Restore the metavariable state after a failure and accept only an application that closes every premise and whose transitive axioms are allowed. Lean independently replays the exported proof against the original disjunction. The scan holds no environment-wide index and caps each branch at 500,000 signature visits and 128 applications, alongside the existing heartbeat and worker limits. The bounded shape comparison can miss definitional matches. The scan also leaves some goals open when a theorem needs a premise, even if it is available locally. [Lean implementation](../Helianthus/Search/Playground.lean)

**Implementation findings.** Early runs missed known matches because `Or.inl` and `Or.inr` can leave the branch type represented by an assigned metavariable. Instantiating it before running the syntax filter exposed the intended proposition. The square-root case also exposed two elaborated forms of the same numeral. The target abbreviation named a proof nested in the `OfNat` instance, while the theorem type embedded it. The filter now compares the numeral's value and carrier and leaves instance conversion to Lean's application check. Lean can also export a proved theorem with an axiom-shaped signature, so the tactic checks transitive dependencies before accepting an application. [Lean environment implementation](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Environment.lean)

**Protocol.** Compare the two lookup-only solvers on the prior eight pinned Mathlib cases and three image-intersection cases. The fresh goals test a direct subset theorem, a false reversed inclusion, and a true equality whose corresponding theorem needs injectivity. Hold imports, axiom policy, 200,000 total heartbeats, worker memory cap, and 90-second per-process timeout fixed. Measure the largest peak RSS among forward-search workers with GNU Time, including import startup. Oracle and replay processes are separate. The test intentionally measures reuse of an available theorem as one branch of a larger goal. [Harness](../benchmarks/mathlib_disjunctions.py)

| Case | General lookup | Direct scan |
| --- | --- | --- |
| Prime lower bound | Verified, 6.42 s, 2,164 MiB | Verified, 3.26 s, 1,960 MiB |
| Set distributivity | Verified, 6.33 s, 1,995 MiB | Verified, 3.47 s, 1,813 MiB |
| Irrational square root | Memory limit, 11.33 s, 3,214 MiB | Verified, 4.57 s, 2,756 MiB |
| Irrational square roots of zero and one | Memory limit, 10.83 s, 3,214 MiB | Open, 4.87 s, 2,757 MiB |
| Set-image intersection inclusion | Verified, 6.29 s, 2,025 MiB | Verified, 3.45 s, 1,837 MiB |

The verified square-root certificate is 3,761 bytes. The shared successes have matching certificate sizes. The table uses one measured run per arm, with the unchanged general lookup measured before the final numeral matching fix. Search time includes Lean startup and proof export. Peak RSS includes startup and can exceed the configured Lean allocation limit because it measures process residency. [General lookup measurements](../results/mathlib-disjunctions-direct-final-v4.36.0.jsonl) · [Final direct scan measurements](../results/mathlib-disjunctions-direct-numerals-v4.36.0.jsonl)

Both arms verified five of six true goals and neither returned a proof for any of the five false controls. General lookup closed the injective-image equality using the local injectivity premise. The direct scan left it open after requiring zero remaining goals at theorem application. Across the four common successes, the scan cut forward-search time by about 45–49% and peak RSS by about 9%. Lean independently replayed ten successful search certificates across the two arms. The oracles checked all 11 labels in each run.

**Verification.** The final `lake build` succeeded. All three targeted tests passed, covering the four README CLI examples, reuse of an imported theorem on either disjunct, and recovery after a native lookup worker memory abort.

**Disposition.** Retain the direct scan as the explicit `disjunction-direct` solver. Freeze the current version for Phase 5 and characterize the fragment covered by the filter and premise-free application, including the effect of the declaration and application caps. Then evaluate a separate integration candidate that runs the direct scan before general lookup. Its value depends on the cost of an additional worker on open goals, the recovered proofs, and how often ordinary or partial search would have closed the goal anyway.

## Phase 5 · Coverage and cost of direct disjunct lookup

**Frozen scope.** Analyzed commit `d52bc5d` with Lean 4.36.0. The tactic SHA-256 is `78a99ad0cbd0de8a1756e1ff6e736d8060d632cb881546e0088db4d7e9400cbf` and the scheduler SHA-256 is `9b993e57b1873274d1f53b05895e6cd6f14d21534a7e436df13e872f93c1fc5a`. The reference module is separate from the production tactic and the CLI. [Tactic](../Helianthus/Search/Playground.lean) · [Reference module](../Helianthus/Theory/DisjunctionLookup.lean)

**Soundness.** The syntax comparison only admits candidates to Lean's theorem application. In particular, a theorem bound variable is a wildcard, universes are deferred, and numeral instances can pass with different syntax. Lean must still instantiate the candidate and discharge every resulting obligation. The branch wrapper checks for remaining metavariables and sorry terms and abandons attempts that overrun the branch budget. The scan checks transitive axiom dependencies, including for axiom-shaped theorem exports. The CLI independently replays the exported proof against the original target at trust level zero and applies its axiom policy again. The reference soundness theorem formalizes the logical step from a successful checked branch to either orientation of the disjunction. The proof term and replay provide the trust argument for the Lean metaprogram. The reference theorem abstracts over the metaprogram and the replay procedure.

**Coverage with fixed resource limits.** For one branch, linearize the module arrays in the scan's order. Take the first 500,000 declarations, filter by declaration kind, name and conclusion shape, then take the first 128 survivors. Failed applications and rejected axiom checks both consume one of the 128 attempts. If resource checks allow the scan to reach a candidate in that prefix and its single application returns a complete allowed proof, the scan finds a proof for that branch or has already found an earlier one. The reference model proves that success is equivalent to the existence of a closing candidate in the eligible prefix, before resource checks. Precise syntax compatibility, candidate order, successful argument and instance synthesis, and the remaining heartbeats all matter. For the right branch, the remaining budget is measured after the left branch. The CLI's independent replay must also complete before it reports success. [Reference module](../Helianthus/Theory/DisjunctionLookup.lean)

**Limits.** Bounded depth makes the signature comparison coarser. It can admit irrelevant declarations that consume the application counter. It can also reject a definitionally equal target with a different rigid head. A relevant theorem can be absent, filtered out, beyond either counter, or require side conditions that the direct application leaves open. The reference module includes budget misses and checks the actual tactic on a local definitional alias and on a branch provable by a local hypothesis. The pinned Mathlib example with the local injectivity premise was closed by general lookup.

**Termination and cost.** There are at most two branch attempts. For each branch with `D` imported declarations, the scan visits at most `V = min(D, 500000)` declaration records and attempts at most `min(V, 128)` applications. The branch budget is at most 25,000 heartbeats and one quarter of the worker budget remaining at branch entry. The tactic checks heartbeats every 256 visits and checks the elapsed heartbeats again for a successful branch. These are search budgets. Wall-clock and process memory containment come from the worker timeout and Lean's memory cap, including when a costly operation cannot return normally. The scheduler can reuse the remaining budget after a contained lookup failure.

Let `M` be the number of imported modules, `Lᵢ` the leading-binder traversal plus name and expression-inspection cost for visited declaration `i`, and `Aⱼ` the cost of application, rollback and axiom checking for attempted candidate `j`. The scan takes `O(M + V + Σ Lᵢ + Σ Aⱼ)` per branch. The depth-12 comparison descends through at most a binary tree of depth 12, with auxiliary costs for metadata stripping and name and literal comparisons. Application and audit have their own elaboration and dependency costs, so a count of applications gives no per-application time bound. The scan streams declaration entries without materializing the model's lists or a global index. Apart from the loaded environment, it holds the branch state, current inspection and application state, and the retained proof on success. Lean caches, failed candidate work and replay have runtime-dependent memory costs. Phase 4 measured peak worker memory including imports. Its four shared successes were 45–49% faster in single runs, and the irrationality success used about 2.69 GiB peak RSS.

**Verification and disposition.** The complete Lake build passed. Lean checked the reference file at trust level zero with warnings treated as errors. The three public theorems use only `propext` and `Quot.sound` in the axiom audit. The analyzed tactic and scheduler matched their frozen digests. Status is **ready for integration testing**. Compare the current portfolio with an arm that tries direct scan before general lookup under shared budgets. Include larger imports, ordinary-tactic successes, premise-dependent successes, and open goals. Score verified proofs and disproofs, verified conditional results, added worker startup and replay cost, and peak RSS. Use the portfolio-level result to decide whether to promote the solver, then rotate to a different capability gap.

## Integration experiment · Direct scanning before general disjunct lookup

**Hypothesis.** A fast direct scan after ordinary tactics can recover exact imported theorems that exhaust general lookup, or save work when it succeeds first. An extra worker can impose startup costs on open goals, premise-dependent goals, and the opposite polarity of a solved goal. Keep the candidate as opt-in unless the added coverage or cost savings justify that recurring work.

**Protocol.** Compare the current CLI against the same ordinary tactics followed by direct scan and general lookup, in separate workers. Run both polarities with the default 200,000-heartbeat budget, default Nat sampler, and 90-second per-process timeout. Score the final CLI result, including independent replay and recovery of conditional proofs. The seven pinned Mathlib cases cover exact lookup, an ordinary-tactic success, large irrationality imports, false controls, a premise-dependent theorem, and a fresh proof about the image of an intersection with a preimage. Lean checks each truth label in a separate oracle process. GNU Time measures peak RSS across preparation, primary search, and partial-search workers with measurements available. Overall wall time also includes certificate replay. The arm ordering is fixed within each case, so timing effects from cache and load remain possible. [Harness](../benchmarks/mathlib_disjunctions.py)

| Case | Current portfolio | Direct before general lookup |
| --- | --- | --- |
| Prime lower bound | Proved, 13.17 s | Proved, 11.43 s |
| Set distributivity | Proved, 7.61 s | Proved, 9.13 s |
| Irrational square root | Two conditional certificates, 26.59 s | Proved, 15.32 s |
| Irrational square roots of zero and one | Disproved, 17.52 s | Disproved, 20.12 s |
| Set-image wrong connective | Two conditional certificates, 19.69 s | Same conditions, 22.95 s |
| Injective image intersection | Proved, 7.54 s | Proved, 8.95 s |
| Image of intersection with a preimage | Proved, 7.45 s | Proved, 8.92 s |

The candidate raised full outcomes from five to six of seven. On the recovered irrationality goal, the current portfolio verified the implications from `Irrational √2` and from its negation, respectively. The new arm discharged the positive condition through an imported theorem and cut measured peak RSS from about 3,213 to 2,771 MiB. On the false set-image control, both arms returned the same two conditions. Those conditions remove the redundant `∨ False` and leave the substantive proof and refutation obligations open. The fresh set-image goal and the injective goal were both settled by Grind on the statement side. Direct-first still launched an extra worker on the negation.

The candidate launched 41 measured workers across the suite, compared with 35. Total wall time was 96.82 s versus 99.56 s, driven by the recovered irrationality case. The candidate took longer on five cases, by 1.41 to 3.26 s. The largest measured peak across the suite was about 3,214 MiB in both arms because the false irrationality control still reached the general lookup's memory limit. Each time is from one run. Lean checked all seven oracle labels and independently replayed 11 full results and six conditional certificates. All completed verdicts agreed with their labels. [Raw results](../results/mathlib-disjunctions-integration-v4.36.0.jsonl)

**Disposition.** Retain direct lookup as opt-in. The next integration experiment should gate both external lookup stages on evidence from ordinary search that the current polarity exposes a disjunction after introductions. An unknown or interrupted shape check should preserve existing lookup behavior. Keep the general lookup worker isolated and measure whether this recovers the startup cost without losing the verified irrationality result or worsening conditional coverage. If the gate leaves the open-disjunction cost too high, park default integration with a return trigger of broader measured coverage or a cheaper worker architecture.

## Integration follow-up · Gate disjunct lookup on Lean's goal shape

**Hypothesis.** The direct-first schedule should retain the irrationality proof while avoiding worker startup when the initial goal for that polarity cannot be handled by disjunct lookup. The first integration experiment showed that negations often pay this startup cost, even when Grind already proved the statement.

**Mechanism.** The opt-in `--gate-lookup` asks the ordinary worker for a shape check only after its tactics exhaust. The probe shares the lookup tactic's introductions and weak-head shape test, runs under at most 1,000 heartbeats from the remaining tactic budget, and restores its state. A completed non-disjunction check skips the subsequent isolated lookup stages. An absent or interrupted check leaves them eligible within the scheduler's remaining budget. Proof replay and conditional recovery still run through the normal CLI. The JSON report includes the probe result and the number of lookup workers skipped. [Lean shape check](../Helianthus/Search/Playground.lean) · [Scheduler](../atp.py)

**Protocol.** Run gated direct-first end to end on the seven prior integration cases and compare with their recorded current and ungated direct-first runs, all using the pinned Mathlib checkout, ordinary CLI limits, and GNU Time measurement. Run all three arms on image-intersection inclusion as a transfer case new to the full CLI comparison. Compare proofs, disproofs, conditional results, worker launches, and peak memory. Prior and gated runs are separate single passes, so measured worker counts are the more direct estimate of avoided startup work. [Benchmark harness](../benchmarks/mathlib_disjunctions.py)

| Case | Current | Ungated direct-first | Gated direct-first |
| --- | ---: | ---: | ---: |
| Prime lower bound | 13.17 s | 11.43 s | 8.12 s |
| Set distributivity | 7.61 s | 9.13 s | 6.15 s |
| Irrational square root | 26.59 s | 15.32 s | 11.22 s |
| Irrational square roots of zero and one | 17.52 s | 20.12 s | 20.23 s |
| Set-image wrong connective | 19.69 s | 22.95 s | 20.17 s |
| Injective image intersection | 7.54 s | 8.95 s | 6.08 s |
| Image of intersection with a preimage | 7.45 s | 8.92 s | 6.01 s |
| **Total** | **99.56 s** | **96.82 s** | **77.99 s** |

Gated direct-first kept all six full outcomes and both conditional certificates of ungated direct-first. The remaining open case returned identical conditions. The shape check skipped 12 lookup workers, all on negated goals, reducing measured worker launches from 41 to 29. The current schedule launched 35. Peak measured RSS on the recovered irrationality proof stayed near 2.71 GiB. The false irrationality forward goal still reached general lookup's memory limit, and the completed disproof remained available. Genuine open disjunctions still incur the cost of trying each enabled lookup method. [Prior measurements](../results/mathlib-disjunctions-integration-v4.36.0.jsonl) · [Gated measurements](../results/mathlib-disjunctions-gated-v4.36.0.jsonl)

On the image-intersection inclusion transfer case, all three arms verified the proof with Grind. Current, ungated direct-first, and gated direct-first ran in 7.50 s, 9.04 s, and 6.17 s, with four, five, and three measured workers respectively. Across the gated comparison and three transfer arms, Lean independently replayed nine complete results and two conditional proofs. All completed verdicts agreed with the oracle labels. [Transfer measurements](../results/mathlib-disjunctions-gated-transfer-v4.36.0.jsonl)

**Disposition.** Keep the gate and direct solver opt-in for now. For the last experiment in this integration round, compare current, gated general lookup, and gated direct-first on a broader suite with held-out library goals and many ordinary non-disjunction goals. Gated general lookup isolates the benefit of the gate from any benefit of the additional direct scan. Repeat the measurements to check the startup effect across runs and measure the cost on genuine open disjunctions. Use the observed coverage and overhead to decide which part, if any, to make the default.

**Verification.** The full Lake build and the regression that runs all four README CLI examples passed. Two targeted scheduler tests passed, checking that a quantified disjunction remains eligible, its negation skips lookup, and a missing shape result still allows lookup and recovery after a worker memory abort.

## Integration decision · Separate the lookup gate from the direct scan

**Question and decision rule.** Promote the gate if it preserves completed and conditional outcomes and consistently removes redundant workers. Promote direct-first only if fresh imported goals show a useful coverage or cost gain that justifies another worker on genuine open disjunctions. One known recovered theorem serves as a regression for the direct solver.

**Protocol.** Compare the ungated general portfolio, gated general, and gated direct-first. Use seven cases new to the integration comparison and two prior anchors. The seven cover four ordinary goals without an extra Mathlib import and three imported library goals about set preimages, irrationality under negation, and irrationality of integer square roots. The integer-square-root equivalence uses an untagged theorem and adds a harder lookup target alongside the two simplification lemmas. The anchors are the square-root exact match and the image-distributivity near miss that previously returned verified conditions. Run each case and schedule twice with rotating arm order, the default CLI heartbeat and Nat sampling limits, and a 90-second process timeout. Verify the oracle labels separately and count independent certificate replays. Record end-to-end time and peak memory in preparation and search workers. The cases are a targeted holdout for this schedule, sampled by hand. They support a portfolio decision for the sampled workloads. [Harness](../benchmarks/mathlib_disjunctions.py)

| Schedule | Full outcomes per nine cases | Verified conditional certificates over two runs | Measured workers over two runs | Total wall time |
| --- | ---: | ---: | ---: | ---: |
| Ungated general | 6 | 12 | 90 | 235.13 s |
| Gated general | 6 | 12 | 72 | 207.79 s |
| Gated direct-first | 8 | 4 | 66 | 155.38 s |

General lookup with the gate preserved every previous verdict and condition and saved one worker per run. Gated direct-first turned two pairs of conditions into complete proofs, one on the square-root-of-two regression and the other on the new integer-square-root equivalence. It verified the latter in 11.97 s on both runs, with a peak search-worker RSS of 2,773 MiB. Gated general ran in 26.71 and 26.84 s and reached the worker memory limit on the statement, with peak RSS of 3,215 MiB. Both newly complete proofs are from the same large Mathlib import. Across the four ordinary goals, mean time fell from 6.22 s to 5.05 s with gated general, and gated direct-first also averaged 5.05 s. The open set-image control carried the same verified conditions across every schedule. It cost about 1.74 s more on average with gated direct-first than with gated general. These are two runs per arm on the selected cases. [Main holdout measurements](../results/mathlib-disjunctions-gate-holdout-v4.36.0.jsonl) · [Integer square-root measurements](../results/mathlib-disjunctions-gate-holdout-integer-root-v4.36.0.jsonl)

**Disposition.** Integrated gated direct-first as the CLI default. Keep general library lookup as the fallback and preserve the ability to select either solver explicitly or disable gating with `--no-gate-lookup`. All 40 full outcomes agreed with the oracle labels, and Lean independently replayed those certificates and 28 conditional proofs. The gate provides a workload benefit outside the two exact matches. The two full proof recoveries justify the additional search on eligible goals for this portfolio choice. Revisit scheduling if an independently sourced suite of open disjunctions shows a material end-to-end regression. The next Phase 3 frontier is small counterexample synthesis for false set-transformation identities, motivated by the open set-image control in this experiment.

**Post-integration verification.** The full Lake build and four CLI regression tests passed, including the four README commands, both gate settings, imported theorem reuse, and recovery after an isolated lookup abort. A direct invocation of `atp.py` with the pinned Mathlib import and default solver flags replayed the integer-square-root proof and skipped both negation lookup workers.

## Phase 3 · Small counterexamples for set transformations

**Gap and hypothesis.** The default CLI previously left a false image-of-union equality open with conditional certificates. A small set valuation can expose the difference between two set transformations before the prover attempts to reason about arbitrary infinite sets. Compare the default gated direct-first portfolio with the same portfolio preceded by the experimental set refuter. Keep the prototype if it replays a refutation for the motivating case and a separate false transformation while preserving the truth controls. Park this encoding if candidate checks routinely fail to reconstruct the predicted membership difference or if fresh false variants need unsupported shapes.

**Mechanism.** Decode quantified `Set Nat` and `Nat → Nat` variables, union, intersection and image into a small expression tree. Each set is a bit mask over 0 and 1. Functions are identity, constant zero or constant one. The deterministic enumeration uses mixed radices, one digit per binder. It screens up to 256 assignments and tries up to eight predicted counterexamples in Lean. It handles equality, inclusion and either form disjoined with literal `False`. The replay applies the unmodified universal hypothesis to real Lean sets and functions, then checks a membership difference or a violated inclusion. The ordinary CLI independently verifies the exported refutation. The solver is opt-in and assumes the current Mathlib set API is imported. No theorem source or oracle script is available to the search beyond standard imported definitions and lemmas. [Prototype](../Helianthus/Search/SetCounterexample.lean)

| Pinned Mathlib case | Default portfolio | With set refuter | Assignments to selected witness |
| --- | --- | --- | ---: |
| Image of a union, wrong connective | Inconclusive, 20.13 s | Disproved, 13.33 s | 4 |
| Reversed image-intersection inclusion | Inconclusive, 20.87 s | Disproved, 14.52 s | 20 |
| Nested image transformation, wrong connective | Inconclusive, 8.81 s | Disproved, 6.47 s | 52 |
| Image of a union, true equality | Proved, 6.18 s | Proved, 6.19 s | |
| Image-intersection inclusion, true direction | Proved, 6.09 s | Proved, 6.10 s | |

On the motivating false equality, the solver chose the identity, the singleton containing 0, and the empty set. The left side contains 0 and the right side is empty. For reversed inclusion it chose the constant-zero map and distinct singleton sets. Their images intersect, even though the inputs do not. Lean independently checked the five oracle labels and replayed all seven full outcomes across the two arms. The three refutation certificates range from about 109 to 230 KB. The timings are from a single run per arm and include both goal polarities. [Raw results](../results/mathlib-set-counterexample-phase3-final.jsonl)

**Disposition.** Retain the solver for Phase 4 as an opt-in prototype. Test whether adding the fourth two-point map, the swap, covers fresh nested image failures that the identity and constants miss. Compare under the same assignment and replay budgets. Include the existing false controls, true identities, and a case designed to require a carrier larger than two points. Track screening effort, replay success, and certificate size before deciding whether to expand the carrier.

**Verification.** The full Lake build passed, and all four README CLI examples still pass. The set-refutation pilot ran with the pinned Mathlib checkout and the same CLI search budget in both arms. The new solver remains explicitly selected.

## Phase 4 · Add the two-point swap to set counterexample search

**Hypothesis and protocol.** The identity and constants are idempotent, so the initial palette cannot expose failures that depend on a non-idempotent map. Add the swap and compare the same full CLI portfolio, Lean release, Mathlib import, timeout, heartbeat budget, 256 assignment cap, and eight replay attempts per polarity. Retain the three Phase 3 false controls, two new nested-image claims with singletons as counterexamples, and the true iterated image-of-union identity. A third false claim compares the first and third images. Keep the swap if it verifies either new two-point witness and preserves the earlier verified refutations and the true control.

**Carrier control.** Every self-map of a two-point carrier is an identity, a constant, or a swap. Each satisfies `f³ = f`. Lean checked this pointwise on `Fin 2` by deciding the law for both output values and both input values. In `Nat`, the three-cycle `0 ↦ 1 ↦ 2 ↦ 0` applied to the singleton containing 0 has third image `{0}` and first image `{1}`. The independent benchmark oracle verifies that counterexample. Both two-point search arms should leave the universal equality open.

**Mechanism.** The fourth map permutes the two set membership bits. For replay it is represented by the closed Lean function `fun x : Nat => Nat.sub 1 x`, which maps 0 to 1 and 1 to 0. Its behavior outside the two-point carrier has no effect on the supported finite-set operations. The CLI validates every exported refutation against the original `Set Nat` statement. Expanding the function radix changes assignment order, so the original palette stays available as a separate opt-in solver. [Implementation](../Helianthus/Search/SetCounterexample.lean) · [Comparison harness](../benchmarks/mathlib_disjunctions.py)

| Case | Identity and constants | With swap | Assignments to refutation |
| --- | --- | --- | --- |
| Image of union, wrong connective | Disproved, 13.58 s | Disproved, 13.45 s | 4 → 5 |
| Reversed image-intersection inclusion | Disproved, 14.66 s | Disproved, 14.99 s | 20 → 26 |
| Nested image, wrong connective | Disproved, 6.58 s | Disproved, 6.48 s | 52 → 69 |
| Image-square idempotence | Inconclusive, 8.08 s | Disproved, 6.23 s | 8 with swap |
| Image-square intersection inclusion | Inconclusive, 11.07 s | Disproved, 5.91 s | 24 with swap |
| Third image equals first image | Inconclusive, 10.51 s | Inconclusive, 10.59 s | |
| Image-square union distribution | Proved, 5.97 s | Proved, 6.04 s | |

Both new witnesses use the swap and the singleton containing 0. A double image returns the singleton containing 0, while a single image contains 1. The two new certificates are 121,967 and 183,459 bytes. The three shared refutations have equal certificate sizes between arms. Their witnesses occur later because the expanded function radix changes the mixed-radix order. Lean checked seven independent oracle judgments and replayed ten complete CLI outcomes across the two arms. Every completed result agreed with the oracle. The three-point control remained open in both arms. Each timing is one run and includes both search polarities. [Raw results](../results/mathlib-set-counterexample-swap-v4.36.0.jsonl)

**Disposition.** Retain the swap variant. The next Phase 4 experiment should try a bounded three-point fallback after the two-point search. Compare whether a palette of three-cycles and simple noninjective maps recovers the three-point control and fresh failures without displacing the earlier two-point witnesses. Measure extra screening effort and replay size on true goals and open controls.

**Verification.** The full Lake build passed. A trust-level-zero check independently exercised both new tactic witnesses and confirmed that the swap tactic leaves the three-point control open. All four README CLI examples passed.

## Phase 4 · Spend the remaining set-model budget on three points

**Hypothesis.** A three-point fallback can refute an iteration law valid on two points and find a delayed collision that needs a third point. Keep the variant if it verifies both witnesses, preserves an existing two-point witness and a true control, and leaves the larger-carrier control open.

**Mechanism.** Run the unchanged two-point swap assignment order first. If it finishes without a proof, use remaining capacity from the same 256 assignments and eight replay attempts. Three-point sets use three membership bits. The bounded palette contains both three-cycles, two chains with a fixed endpoint, identity, and the three constant maps. Evaluation propagates bits through the chosen table. A proposed witness is rendered as a closed function on `Nat` and as predicates supported on the chosen points. Lean reconstructs a contradiction using the original quantified goal, and the CLI independently replays the certificate. The fallback requires a function binder, and large two-point searches can spend the full budget before it runs. [Implementation](../Helianthus/Search/SetCounterexample.lean)

**Protocol and findings.** Compared the swap palette with the staged three-point solver on five scoped Mathlib goals. Both used the same CLI portfolio, heartbeat and model budgets, and 180-second per-process timeout. Each row is one full CLI run, including both polarities. The pinned Mathlib checkout and its compiled dependencies came from a local workspace cache.

| Case | Two points | Staged three points | Assignments to refutation |
| --- | --- | --- | ---: |
| Image-square idempotence | Disproved, 6.92 s | Disproved, 6.20 s | 8 in both |
| Third image equals first image | Inconclusive, 12.71 s | Disproved, 11.25 s | 25 |
| Delayed collision inclusion | Inconclusive, 8.85 s | Disproved, 6.87 s | 147 |
| Eighth image equals second image | Inconclusive, 10.67 s | Inconclusive, 10.78 s | |
| Image-square union distribution | Proved, 6.05 s | Proved, 6.03 s | |

On the delayed collision, the chain `0 ↦ 1 ↦ 2 ↦ 2` maps the singleton sets `{1}` and `{0}` to distinct values after one image and to `{2}` after two. This yields a counterexample even though the original sets are disjoint. The staged solver generated certificates of 343,758 and 698,250 bytes for the cycle and delayed collision respectively. The prior two-point witness retained its assignment number and 121,967-byte certificate. For the open four-point control the assignment space grew from 16 to 80. For the true union control the bound grew from 64 to 256. The wall-clock measurements include import, other tactics, and verification, and should be interpreted as observed run times. Exhaustive calculation checked the pointwise eighth-versus-second law for all 27 three-point maps. Lean independently checked the four-cycle counterexample over `Nat`, the other four oracle labels, and all six complete portfolio results. [Raw results](../results/mathlib-set-counterexample-three-v4.36.0.jsonl)

**Disposition.** Retain the staged variant as opt-in. Move the stable model and stage scheduler into Phase 5. Prove how finite membership evaluations correspond to the realized Lean sets, and characterize coverage under palette restrictions and joint limits. The growing certificates motivate a separate replay experiment after the analysis.

**Verification.** The full Lake build and all four README CLI examples passed. The raw comparison contains all ten scheduled runs and no incorrect completed verdict.

## Phase 5 · Soundness and coverage of staged set counterexamples

**Frozen scope.** Analyzed the two- and three-point solvers on Lean 4.36.0. The tactic has SHA-256 `5fd32a12f2c020770ea4f8f52152134a14009407a09576d8fb92ca852c687176` and the CLI has SHA-256 `9bbcdbd0440bdfec51e32d0efb7b85187c3ffec557121590ce7489baa8c451d3`. [Reference theory](../Helianthus/Theory/SetCounterexample.lean) · [Frozen tactic](../Helianthus/Search/SetCounterexample.lean)

**Soundness.** Realize a finite set as the predicate on naturals that holds exactly at members of the finite carrier whose membership bits are set. Each concrete function must agree with its table on carrier elements. Lean proves, by induction over variables, union, intersection, and image, that interpreting an expression over these ordinary predicates gives exactly the realized set of its finite evaluation. In the image case the source witness belongs to the carrier by induction, so agreement outside the carrier is immaterial. Lean's bitwise lemmas give the union and intersection operations. The reference checks the optimized two-point image cases and the three-point image update for every mask, table, and queried point. Lean also proves that a membership difference yields an inequality or a violated inclusion, using the orientation appropriate to the original goal. The implementation still checks each concrete instantiation against the imported Mathlib proposition and the CLI independently replays the exported certificate. The reference theory formalizes the semantic model and the abstract schedule. It assumes correct decoding and abstracts over Lean tactic execution and certificate replay.

**Search coverage.** On the supported syntax, the two-point swap stage enumerates all four self-maps and all four subsets per binder in its mixed-radix order. The three-point stage uses all eight subsets and its eight selected function tables, and it is enabled only when a function binder is present. Lean proves that spending the remainder after the first stage selects the prefix of the concatenated candidate lists. Screening that prefix and taking the first eight predicted failures gives the candidates eligible for replay. The abstract search succeeds exactly when a candidate in that list succeeds at replay. The executable also requires enough Lean resources, recognizability of the quantified syntax, successful replay for the selected differing point, and successful CLI verification. In the swap variant, four binders already have `4^4 = 256` two-point assignments, so this can consume the full budget and prevent the three-point stage. With one function and two set binders, only 192 of the possible 512 three-point assignments fit after the 64 two-point assignments. Lean checks that all maps on `Fin 3` satisfy the pointwise eighth-versus-second law. A four-cycle over Nat refutes the corresponding image statement in the benchmark. Neither increasing replay attempts nor trying all 27 three-point tables can recover that control at size three.

**Termination and cost.** Each polarity screens at most 256 complete assignments and starts at most eight witness replay attempts. The decoder caps expression depth at 16 and the tactic admits at most six leading binders. With `B` binders, `E` decoded expression nodes, and `V` visited assignments, finite screening takes `O(V (B + E))` time for the fixed carriers and `O(B + E)` working storage, apart from Lean runtime and replay state. The table loop visits at most three bits per image node. Replay cost depends on simplification, Lean proof size, and verification. Phase 4 observed three-point refutation certificates of 344 KB and 698 KB under the current replay tactic.

**Verification and disposition.** The full Lake build passed and Lean checked the theory file at trust level zero with warnings treated as errors. The ten public theorems use at most `propext` and `Quot.sound`. The frozen tactic and CLI retained their digests. The staged solver is **ready for integration testing**. First compare explicit proof construction from the finite membership derivation with the current simplifier replay while holding model selection fixed. Measure certificate bytes, verification time, and any loss of successful replays. The comparison can determine whether the 698 KB delayed-collision certificate reflects avoidable replay work.

## Integration experiment · Build set membership proofs from finite supports

**Hypothesis.** Direct reconstruction from the selected witness can reduce verification and certificate cost on nested images. It should preserve the concrete assignments and close every counterexample that the current simplifier replay closes in the comparison.

**Mechanism.** Construct a support proof for each generated set predicate from the empty list or singleton lists. Compose support proofs using append for union, filtering by the other support for intersection, and mapping for image. Closed Boolean list membership supplies the hit and miss. For equality, project the original equality at the distinguishing element and transport the hit across it. For inclusion, apply the original inclusion to that element and the hit. In either case the miss gives a contradiction. Lean checks the constructed expression, using definitional equality to connect the support proofs to the instantiated Mathlib operations. The CLI independently replays the exported theorem and audits its axioms. [Implementation](../Helianthus/Search/SetCounterexample.lean)

**Protocol.** Compare `set-refute-three` and `set-refute-direct` with identical palettes, budgets, imports, and ordinary portfolio. Track assignment index, carrier, distinguishing element, and concrete arguments to check that both select the same witnesses. The five refutation targets exercise union, reversed inclusion, a three-cycle, delayed collision, and a fresh equality whose distinguishing element belongs to the right side. Retain the true iterated-image union and the open four-point control. Measure certificate bytes, time in the kernel declaration check, and elapsed independent verification including import startup. [Benchmark harness](../benchmarks/mathlib_disjunctions.py)

| Refuted claim | Simplifier certificate | Direct certificate | Kernel declaration check |
| --- | ---: | ---: | ---: |
| Image of union, wrong connective | 132,623 B | 62,275 B | 3.48 → 2.99 ms |
| Reversed image-intersection inclusion | 108,526 B | 69,646 B | 2.77 → 2.81 ms |
| Third image equals first image | 343,758 B | 152,467 B | 7.52 → 4.07 ms |
| Delayed collision inclusion | 698,250 B | 315,795 B | 16.34 → 8.46 ms |
| Image-square intersection equality | 106,718 B | 61,656 B | 2.55 → 2.47 ms |

The two arms selected identical witnesses on all five false cases. Direct construction cut certificate size by 36–56%. The two three-point checks took roughly half as long inside the kernel. The smaller reversed-inclusion check took slightly longer. End-to-end independent verification was about 1.4–1.5 s in both arms, including the time to start Lean and load imports. Both arms proved the true control and left the four-point control inconclusive. These are paired single-run measurements. [Raw results](../results/mathlib-set-counterexample-direct-replay-v4.36.0.jsonl)

**Disposition.** Keep direct replay as the opt-in `set-counterexample-direct` solver. Next compare the existing default portfolio with a shape-gated attempt at this refuter on the negation. Use independently sourced false set identities and measure whether the extra verified refutations justify the cost on true and open goals. Keep the existing partial-proof path in the comparison.

**Verification.** The full Lake build and all four README CLI examples passed. Lean checked seven independent oracle labels and replayed all 12 complete CLI results. A separate trust-level-zero Lean check exercised the five direct refutations with warnings treated as errors.

## Integration follow-up · Gate direct set refutation in the full portfolio

**Hypothesis.** A shape-gated attempt inside the ordinary negation worker can recover independently motivated counterexamples with little overhead outside the supported fragment. Keep it if it adds verified refutations without losing ordinary or partial results. Check false targets outside the grammar and beyond the carrier, in addition to true controls.

**Mechanism.** The opt-in `--set-refutation` adds the direct refuter after witness sampling and before other tactics in the usual negation worker when the user supplies imports. It checks for the Mathlib set API and a negated comparison on `Set Nat`. The existing decoder then checks binders and operations before enumerating finite assignments. The statement worker uses the usual portfolio and imports, and no dedicated set-search process starts. The shared tactic budget applies to the same worker. Failed or unsupported attempts leave ordinary and conditional search available. [Scheduler](../atp.py) · [Tactic](../Helianthus/Search/SetCounterexample.lean)

**Protocol and sources.** Compare the default CLI with the opt-in gate in the pinned Mathlib environment, under the same search and verification bounds. Adapt the unconditional direct-image intersection and difference equalities from the University of Copenhagen course notes. Add a mutation of Mathlib's composition law that drops the inner image. The controls include the image-intersection equality with the injectivity premise, iterated image distribution over union, the false four-point law, and the ordinary Nat square equality with no additional imports. The source exercises motivate the targets, and separate Lean oracle proofs establish their labels. [Copenhagen course notes](https://web.math.ku.dk/~musat/MM517_Fall08/MM517_Fall08_1.pdf#page=9) · [Mathlib image composition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Image.lean#L227) · [Harness](../benchmarks/mathlib_disjunctions.py)

| Goal | Default portfolio | With the gate |
| --- | --- | --- |
| Unconditional image of intersection | Inconclusive, 9.05 s | Disproved, 6.78 s |
| Image composition with the inner map dropped | Inconclusive, 8.61 s | Disproved, 6.61 s |
| Unconditional image of difference | Inconclusive, 8.72 s | Inconclusive, 8.69 s |
| Image intersection under injectivity | Proved, 6.61 s | Proved, 6.64 s |
| Iterated image distributes over union | Proved, 6.69 s | Proved, 6.85 s |
| Eighth image equals second, four-point control | Inconclusive, 12.35 s | Inconclusive, 12.25 s |
| Nat square expansion | Proved, 5.05 s | Proved, 5.06 s |

The gate converted two inconclusive outcomes into verified refutations and kept all three true proofs. On each recovered case the CLI ran three measured workers, compared with five for the baseline, because the refutation removed the need for conditional recovery. On the remaining cases the worker counts agree. Set difference remains outside the decoder's grammar. The workload sampled one run per arm, so small timing differences primarily describe these runs. [Raw results](../results/mathlib-gated-set-refutation-v4.36.0.jsonl)

A supplemental control wrapped the four-point law in a disjunction with `False` to exercise verified conditional recovery. Both arms left the full goal open, produced the same two sufficient conditions, and used seven measured workers. Total times were 22.38 s for baseline and 22.44 s with the gate. The conditions simplify away the redundant disjunct and leave the underlying law and its negation as the remaining obligations. [Partial recovery control](../results/mathlib-gated-set-refutation-partial-v4.36.0.jsonl)

**Verification and disposition.** The full Lake build and all four README CLI examples passed. Across the main and supplemental comparisons, Lean checked all eight oracle labels and independently replayed eight full outcomes and four conditional certificates. The two new refutations used two-point models and produced certificates of 74,788 and 43,059 bytes. Keep the refuter available through `--set-refutation`. Park default promotion until an independently sourced mix of set transformations and non-set imports shows a recurring benefit under the same budget. A separate discovery thread can investigate discharging obligations from verified conditional results, starting with modular arithmetic where residue reasoning may close an obligation that generic search leaves open.

## Phase 3 · Discharge verified conditional obligations by residue enumeration

**Gap and hypothesis.** Conditional recovery can isolate small modular-arithmetic obligations that the primary tactics and its own simplification leave open. For a unary Nat polynomial, evaluation modulo a positive literal depends only on the input's residue. The proposed solver transports a complete finite check back to the universal obligation. Compare the same CLI with the flag off and on, holding the primary tactics at reflexivity. Keep this prototype if it completes the README case and a fresh polynomial case, and preserves the baseline verified conditions on false or unsupported obligations. Park it if it can only solve the motivating example.

**Mechanism.** After both partial searches have run, an opt-in pass can rerun the producer of a verified conditional candidate whose printed condition mentions universal quantification and remainder. On the reopened goals it constructs a proof that replacing the input by its residue preserves the polynomial's remainder. It uses addition, multiplication and literal-power congruence, then applies a Lean-checked finite table over `Fin m`. The tactic supports equality or disequality against a literal, conjunctions, moduli 1–16, exponent at most eight, and bounded expression depth. The worker uses the existing partial-candidate heartbeat bound. A proof upgrade requires a complete certificate that independently replays against the original proposition. A failed upgrade preserves the previous verified conditional result. [Residue tactic](../Helianthus/Search/ResidueObligation.lean) · [Partial recovery](../Helianthus/Search/Partial.lean) · [Comparison harness](../benchmarks/residue_obligations.py)

| Pilot case | Baseline | With residue discharge |
| --- | --- | --- |
| README square residues modulo 3 and 4 | Conditional, 9.24 s | Proved, 11.83 s |
| Fresh parity equality and cube disequality modulo 7 | Conditional, 9.22 s | Proved, 11.79 s |
| False square-residue claim | Conditional, 9.29 s | Same conditions, 11.55 s |
| True square-residue claim modulo 17 | Conditional, 9.03 s | Same conditions, 11.31 s |

The full certificates were 126,668 bytes for the README example and 164,275 bytes for the polynomial case. The added search worker took 1.22–1.32 s, and elapsed totals include Lean startup and verification. The baseline primary tactic was deliberately limited to reflexivity and witness sampling was capped at zero in both arms. A separate Lean check refuted the false control at input 1 and proved the modulus-17 obligation by inspecting all 17 residues. An initial run exposed a missing import for the congruence lemmas during independent replay. The final runs use the lemma module in both verification and saved replay. [Raw comparison](../results/residue-obligations-phase3-final.jsonl)

**Disposition.** Retain the opt-in prototype. Next test existential residue discharge in Phase 4. A verified condition such as `∃ n : Nat, n*n % 3 = 1` can be satisfied by a concrete residue, then composed with the verified conditional refutation. Use false universal claims that the primary sampler misses, alongside a true claim whose existential condition has no witness and a case above the modulus cap.

**Verification.** The full Lake build, all four README CLI examples, and the targeted regression that reruns the upgraded certificate's saved replay command passed.

## Phase 4 · Discharge existential residue conditions

**Hypothesis and protocol.** A unary Nat residue condition can certify a complete refutation when a concrete residue satisfies the existential premise. Keep the extension if the two fresh false claims become verified refutations and both open controls preserve their previous conditions. Compare the flag off and on with primary reflexivity, sampling at zero, equal heartbeat and process budgets, and independent replay. Include the false Phase 3 control and two new claims addressing equality and disequality. The no-witness control has a modulo-4 existential premise and a true modulus-17 obligation on its statement side. The false above-cap control has a real witness, but its modulus is outside the configured range.

**Mechanism.** Reuse the modular expression recognizer and bounds. Examine the concrete naturals `0, …, m-1` in order. For the first satisfying input, Lean constructs `Exists.intro` with a proof of the original instantiated predicate. The partial-search producer incorporates it into the original refutation, and the CLI verifies the complete negation. If all tests fail or the condition is unsupported, the original verified conditional certificates remain available. The existing universal route still uses modular congruence to transport a finite table back to every Nat input. [Implementation](../Helianthus/Search/ResidueObligation.lean) · [Benchmark harness](../benchmarks/residue_obligations.py)

| Case | Flag off | Flag on | First satisfying residue |
| --- | --- | --- | ---: |
| Square residue modulo 3 | Conditional | Disproved | 1 |
| Square residue 3 modulo 11 | Conditional | Disproved | 5 |
| Polynomial disequality modulo 5 | Conditional | Disproved | 1 |
| No square congruent to 3 modulo 4 | Conditional | Same conditions | |
| False square claim modulo 17 | Conditional | Same conditions | |

The three complete refutations were 46,808, 62,468, and 54,552 bytes. Lean checked the concrete witnesses separately and proved that the no-witness existential is false. Both controls retained the previous verified conditions for both polarities. In these single paired runs, the enabled arm spent about five additional seconds on each case. The prototype can rerun the conditional producer in both polarities, including an unsuccessful attempt to prove a false universal condition. [Regression and no-witness runs](../results/residue-existentials-phase4-final.jsonl) · [Fresh and above-cap runs](../results/residue-existentials-ranked-controls-phase4.jsonl)

In the exploratory forms, simplification sometimes ranked a negated universal ahead of an explicit existential. Adding a small true conjunct could also produce a shorter existential with no witness that ranked ahead of the useful condition. The final fresh cases include a larger true parity conjunct to exercise existential replay without changing the falsifying inputs. These controlled variants establish the replay mechanism and expose a distinct candidate selection problem. [First exploratory forms](../results/residue-existentials-phase4.jsonl) · [Shorter companion controls](../results/residue-existentials-phase4-final.jsonl)

**Disposition.** Keep existential discharge in the opt-in flag. Next compare the current selection against a bounded attempt to discharge an alternative verified condition when the highest-ranked candidate fails. Return to the exploratory forms and construct matched cases to distinguish ranking misses from unsupported arithmetic syntax. Measure recovered verdicts and extra worker time under the same per-candidate heartbeat limit.

**Verification.** The full Lake build, all four README commands, and the targeted saved-proof replay tests for universal discharge and existential refutation passed.

## Phase 4 · Try one alternative verified residue condition

**Hypothesis and protocol.** The shortest verified condition can be harder to discharge than a lower-ranked condition. Test whether one backup attempt recovers the two prior ranking misses and a fresh cube-residue case. Keep the universal README proof, the no-witness control, and the modulus-17 control. Both arms use reflexivity as the primary solver, a primary Nat sampler bound of zero, and the same existing 25,000-heartbeat cap per partial candidate. The baseline is single-condition discharge. Retain the alternative if it recovers a reproducible missed verdict while leaving existing complete outcomes and the verified fallback conditions available. [Benchmark harness](../benchmarks/residue_obligations.py)

**Mechanism.** The opt-in `--residue-alternative` reuses the candidates produced by the normal partial worker. It keeps the best candidate and identifies the first lower-ranked candidate with a distinct printed condition mentioning a quantified remainder. Only if the first attempt fails does the CLI spend a replay on that alternative. If verification succeeds, it reruns that candidate's producer with residue discharge. Every complete proof or refutation independently replays against the original target. If neither candidate closes, the CLI retains its original highest-ranked verified condition. The additional work is bounded by one alternative verification and one discharge worker per polarity. Eligibility uses a syntactic filter, and a lower-ranked condition can still be unsupported or impossible. [CLI implementation](../atp.py)

| Case | Single-condition discharge | With one alternative per polarity |
| --- | --- | --- |
| Ranked negated universal, square modulo 11 | Inconclusive, 13.58 s | Disproved, 20.85 s |
| Ranked empty existential, polynomial modulo 5 | Inconclusive, 13.73 s | Disproved, 21.33 s |
| Fresh cube residue modulo 7 | Inconclusive, 13.89 s | Disproved, 21.26 s |
| README square obligations | Proved, 14.11 s | Proved, 17.92 s |
| No-witness control | Conditional, 13.86 s | Same conditions, 21.14 s |
| Modulus-17 control | Conditional, 14.12 s | Same conditions, 21.82 s |

The backup supplied three independently replayed disproofs. In all three, the left-conjunct refutation supplied a verified existential whose witness was within range. Both open controls retained identical conditions for both polarities. The single paired runs put the backup's added wall time between 3.81 and 7.70 s. Even on the README proof, the negation can spend a backup attempt while the statement is already verified. [Raw comparison](../results/residue-alternative-phase4.jsonl)

**Disposition.** Keep one backup available only by request. The semantic mechanism has demonstrated transfer and the main scheduling cost is clear. Move universal and existential residue discharge into Phase 5. Formalize why the bounded residue scan is complete for a recognized obligation, when conjunctions and ranked candidate prefixes can still leave a target open, and what the replay costs include. Use that analysis to identify when a cheap candidate feasibility check could avoid the second worker.

**Verification.** The full Lake build, the four README CLI commands, and three targeted saved-certificate replay tests passed, covering universal discharge, existential discharge, and an upgrade through the alternative condition.

## Phase 5 · Coverage and feasibility of conditional residue discharge

**Frozen scope.** Analyzed the Lean residue module at SHA-256 `7c3b661b58bc391bd50fb10fc7433e9f9429ab2285716060cf6803fc56a7b979`, partial recovery at `19606d64110cb781c87489ba3655783318bbb21f28e32f8191b753147fe55d2a`, and the CLI at `a1c6ccfafaa1722a2fde066e59eac6473cc7535f5138013e3c9a13e1e6612e7f`. The theory is a separate reference model of the grammar and candidate selection. [Lean theory](../Helianthus/Theory/ResidueObligation.lean) · [Arithmetic tactic](../Helianthus/Search/ResidueObligation.lean)

**Semantic coverage.** Lean proves by induction over literals, the input, addition, multiplication, and powers that replacing a Nat input by its remainder preserves the polynomial remainder. A second induction proves that reducing intermediate values modulo the same modulus yields the same result. For any positive `m`, a universal test on the remainder is equivalent to the test holding at every `r : Fin m`. An existential test is equivalent to finding one such `r`. One direction uses `x % m`; the other uses the natural number represented by a residue. Lean checks that the Boolean table's `all` and `any` compute these two answers. Equality and disequality against a literal are specializations of those theorems.

**Executable boundary.** The prototype recognizes closed unary Nat residue comparisons, under a universal or existential binder, or a bounded conjunction of those claims. It restricts moduli to 1–16, literal exponents to at most eight, polynomial depth to 12, and conjunction recursion fuel to eight. A complete upgrade needs every remaining conjunct for the chosen condition. It then needs Lean to finish construction within the tactic budget and an independent replay to verify the original target. Chosen conditions can be incomplete, unsupported, or impossible, and the helpful condition may lie beyond the two candidates visited by the opt-in backup. Lean checks a control where the first two entries fail and a third succeeds. The reference theorem assumes the condition was correctly decoded. It does not certify the metaprogram or its printed-condition routing.

**Replay and feasibility.** For an eligible comparison, reduce intermediates during a table pass. A false row can rule out a universally quantified premise, and an all-false table can rule out an existential premise. Either result allows skipping replay for that particular sufficient condition. An unsupported shape or interrupted check gives no such evidence. For a conjunction, a false supported leaf is enough to reject the candidate even when another leaf is unsupported. If every checked leaf passes, unsupported leaves can still prevent a complete discharge. Lean proves that filtering candidates preserves the existence of a successful replay whenever every closing candidate passes the filter. This guarantee concerns the supplied candidate list. Filtering before the backup limit can change which candidate gets an attempt.

**Cost.** With `m` residue classes, `E` polynomial nodes, and maximum literal exponent `k`, a table pass using intermediate reduction takes `O(m E (1 + log(k+1)))` bounded-integer operations with binary exponentiation. Sequential evaluation needs stack space proportional to expression depth. The executable builds Lean congruence and decision proofs and, on the existential path, can check up to `m` concrete propositions. Its proof size and verification cost also depend on the conditional producer and Lean reduction. The earlier experiment measured a 3.81–7.70 s backup increase, including optional verification, worker startup and reconstruction. A model-level screen inside the existing partial worker would target these costs on empty-existential and out-of-range controls. The screen's practical yield remains an experimental question.

**Verification and disposition.** The full Lake build passed, and Lean checked the new theory at trust level zero with warnings treated as errors. The eight public theorems use at most `propext` and `Quot.sound`. The tactic and scheduler matched their frozen digests. Status is **ready for integration testing**. Compare the current opt-in backup against a bounded three-way check inside the partial worker that distinguishes feasible, impossible, and unknown conditions. Keep unknown candidates eligible for ordinary replay. Measure complete outcomes, retained conditions, and avoided verifier and search workers on the no-witness and modulus-cap controls and on fresh alternatives before deciding whether to enable the screen.

## Integration experiment · Screen impossible residue conditions before replay

**Hypothesis and protocol.** A bounded check inside the existing partial worker can rule out impossible residue conditions and avoid extra verification and search processes. Compare the backup policy with and without this check on the README proof, both ranking regressions, a fresh cube-residue refutation, a no-witness control, and a modulus-cap control. Use the same reflexivity-limited primary search, zero sampling, heartbeat budgets, and certificate replay policy. Count search and independent verification workers and compare retained conditions as well as complete outcomes.

**Mechanism.** Classify each generated condition in the partial worker as feasible, impossible, or unknown. Confirm that congruence matches the remainder expression before testing ground residues in the original predicate. A false universal row or a complete false existential table rules out the premise. A conjunction is impossible if a checked conjunct is impossible. Unsupported expressions, unresolved reduction, and resource interruptions produce unknown. Classification is limited to 1,000 heartbeats from the candidate's remaining budget and restores Lean state. Python preserves and verifies the original selected fallback. It skips discharge for a screened-out incumbent and filters impossible alternatives before spending the one-backup attempt. Feasible and unknown conditions still go through the usual replay checks. [Classifier](../Helianthus/Search/ResidueObligation.lean) · [Scheduler](../atp.py) · [Harness](../benchmarks/residue_obligations.py)

| Case | Backup alone | Screened backup | Search workers | Verification workers |
| --- | --- | --- | --- | --- |
| README square residues | Proved, 17.79 s | Proved, 15.31 s | 8 → 7 | 6 → 5 |
| No-witness existential | Inconclusive, 21.44 s | Same conditions, 18.78 s | 9 → 8 | 8 → 7 |
| Modulus above cap | Inconclusive, 21.89 s | Same conditions, 21.63 s | 9 → 9 | 8 → 8 |
| Ranked negated universal | Disproved, 21.01 s | Disproved, 18.41 s | 9 → 8 | 8 → 7 |
| Ranked empty existential | Disproved, 21.18 s | Disproved, 12.54 s | 9 → 6 | 8 → 4 |
| Fresh cube residue modulo 9 | Disproved, 21.32 s | Disproved, 16.28 s | 9 → 7 | 8 → 6 |

The screen preserved all four complete outcomes and both pairs of conditional results. Across the six single-run pairs it saved eight search workers and nine verification workers. The modulus-17 condition stayed eligible as unknown, so the screening changed which backup was selected without reducing the number of workers on that case. The strongest reduction came from the false polynomial equality: the screen found a failing universal row and rejected the empty existential before selecting the feasible lower-ranked condition. The comparison deliberately limits primary search to reflexivity. [Raw results](../results/residue-feasibility-integration.jsonl)

**Disposition.** Keep the screened backup opt-in. Return to broader portfolio integration when an independently sourced arithmetic suite shows that residue conditions recur often enough to justify enabling the extra work by default. Rotate to Phase 3 on finite-map lookup after updates, starting with a comparison between ordinary rewriting and a search that splits only on key equalities relevant to the queried lookup.

**Verification.** The full Lake build and all four README CLI examples passed. Targeted saved-certificate tests passed for a complete alternative refutation and for preserving an impossible-but-verified conditional fallback after screening.

## CLI follow-up · Reuse imported theorems beyond disjunctions

The prior default direct lookup began at the branches of an outer disjunction. The CLI now tries a bounded direct scan after ordinary tactics also on standalone goals. The scan keeps the presented proposition available for matching, introduces binders, and can assemble proofs using conjunction, disjunction, and equivalence introductions. For an open conjunction the partial pass can retain a solved conjunct and export a checked implication from the remaining obligation. Direct scan remains isolated from the ordinary search worker. The separate general library-search fallback retains its disjunction gate.

The CLI exposes `--no-library-lookup` to disable explicit lookup stages and the library-assisted partial tactic. Ordinary tactics can still use imported rules and lemmas. This switch is appropriate for testing what those tactics can establish without the explicit matching pass. [Lean search](../Helianthus/Search/Playground.lean) · [CLI](../atp.py)

**Verification.** The three Mathlib inputs `Irrational (Real.sqrt 2) ∨ False`, `Irrational (Real.sqrt 2)`, and `Irrational (Real.sqrt 2) ∧ (1 = 1)` all produced independently replayed proofs through `library-direct`. The standalone claim stayed inconclusive with explicit lookup disabled. The full build and five targeted regression tests passed, covering the four README examples, standalone and connective lookup, a verified remaining conjunct, lookup opt-out, and the earlier disjunction and isolation behavior.

## Phase 3 · Apply an imported theorem and solve its premises

**Gap and hypothesis.** Exact lookup discards applications that leave goals open. A useful imported theorem can replace a difficult goal with one or two premises supported by cheap tactics. The motivating examples are `Irrational (Real.sqrt 3)` and `Irrational (Real.sqrt 6)`. Retain a bounded prototype if it finds a bridge without supplied theorem names, verifies the prime and composite non-square cases, and preserves the existing `√2` proof and false `√4` label.

**Mechanism.** Scan the imported theorem declarations in the existing deterministic order. Compare a rigid head and shallow conclusion shape. A matching side of an equivalence supplies a direction for backward application. Try at most 64 matching declarations and 500,000 visits in the isolated lookup worker. Each attempt can leave at most two premises. The solver tries assumption, reflexivity, decision proof construction for a closed premise, and Omega. Failed branches roll back, and any completed proof must pass the existing axiom check and independent replay. The solver does one theorem-application step before premise solving. It remains opt-in. [Implementation](../Helianthus/Search/Playground.lean)

| Goal | Default portfolio | With premise solving |
| --- | --- | --- |
| Existing square-root-of-two disjunction | Proved, 13.62 s | Proved, 15.61 s |
| Irrational square root of 3 | Inconclusive, 17.94 s | Proved, 19.24 s |
| Irrational square root of 6 | Inconclusive, 17.91 s | Proved, 18.93 s |
| Irrational square root of 4 | Inconclusive, 18.05 s | Disproved, 19.31 s |

Both new proofs selected `irrational_sqrt_intCast_iff_of_nonneg`, which asks for nonnegativity and the absence of an integer square. Each certificate was 9,383 bytes. The refutation selected `Bool.of_decide_false` and closed the resulting computation. Lean checked the labels separately and replayed the five complete portfolio outcomes. Times are single full-CLI runs. The new stage added one worker on the known-proof control's negation and took longer on all four cases. [Raw results](../results/mathlib-library-premises-phase3.jsonl)

An independent Lean control closed all three concrete square-root goals with `decide +kernel` using the same import. The square-root results therefore establish that the prototype can retrieve and apply bridges, while a strengthened computation tactic also covers this closed fragment. The core regression uses a symbolic inequality premise to exercise the Omega route. Next compare the bridge search with kernel decision on a held-out suite, including locally assumed and symbolic arithmetic premises. Measure useful applications and the cost of scanning on open goals before considering default integration.

**Verification.** The full Lake build passed. All four README CLI examples passed, along with the symbolic-premise replay regression and the earlier disjunction lookup regression.

## Phase 4 · Compare library bridges with kernel computation on symbolic goals

**Hypothesis and protocol.** The previous ground square-root successes may be explainable by kernel computation. Test whether one-step theorem application also closes premises that depend on symbolic data or local hypotheses. Compare the production portfolio, the same portfolio with a kernel decision attempt after ordinary tactics, and the portfolio with the existing premise worker after direct lookup. Keep the statement and negation runs, conditional recovery, resource limits, and independent certificate replay in each arm. Count search workers and measure wall time on open goals. The kernel decision arm restores the original proposition before calling `decide +kernel`, so candidate unfolding by the ordinary search wrapper does not hide a Mathlib decidability instance. The experiment leaves the production solver configuration unchanged.

**Cases.** The held-out goals use symbolic integer square roots with an indirect sign bound and a local non-square premise, transcendence as a local premise, and set image equality under restricted injectivity. A false square-root variant drops the sign condition. The earlier ground square-root-of-six proof and the four-point set-image control provide anchors. Lean checks a separate oracle proof or refutation for every case. [Harness and oracle scripts](../benchmarks/mathlib_disjunctions.py)

| Goal | Production | With kernel decision | With premise search |
| --- | --- | --- | --- |
| Ground square root of six | Inconclusive, 18.30 s | Proved, 11.27 s | Proved, 18.99 s |
| Symbolic square root with sign bound | Inconclusive, 32.39 s | Inconclusive, 31.57 s | Proved, 30.95 s |
| Symbolic transcendence | Inconclusive, 15.68 s | Inconclusive, 15.84 s | Proved, 18.88 s |
| False square-root implication without sign | Inconclusive, 33.36 s | Inconclusive, 33.28 s | Inconclusive, 39.77 s |
| Set image under restricted injectivity | Proved, 8.07 s | Proved, 8.37 s | Proved, 10.34 s |
| False four-point set image law | Inconclusive, 14.39 s | Inconclusive, 14.55 s | Inconclusive, 18.09 s |

The premise arm retrieved `irrational_sqrt_intCast_iff_of_nonneg` and used Omega to derive the sign from the bound, then discharged the remaining premise by assumption. It also applied `Transcendental.irrational` to a local hypothesis. Grind proved the set-image equality in all arms. Run alone on that equality, premise search exhausted its 64-candidate cap, although `Set.image_inter_on` closes the goal using the local injectivity hypothesis. The two false controls gained no verified conditions and each ran two extra Lean workers with premise search, adding 6.41 s and 3.70 s over production in these runs. The sole verified conditional in the comparison came from production on the ground square-root goal and restated irrationality in terms of rational witnesses.

All 18 runs finished with verdicts consistent with their checked labels. All seven complete proofs passed independent certificate replay. The wall times are single measurements per arm and include preparation, both search directions, and replay or partial recovery as applicable. The cases are too few to estimate typical overhead or coverage. [Reproduction command](../benchmarks/README.md) · [Raw results](../results/mathlib-library-premises-symbolic-v4.36.0.jsonl)

**Next experiment.** Test a deterministic shortlist for equality conclusions that uses the operand structure and prioritizes candidates with premises matching local hypotheses. Compare it with the current scan at the same candidate cap, using fresh equalities outside Grind's coverage and open controls. The set-image example diagnoses a retrieval miss but cannot establish a portfolio gain because Grind already solves it.

## Phase 4 · Rank equality lemmas by their operands

**Hypothesis.** Generic equality conclusions crowd out applicable imported lemmas when the worker attempts its first 64 matches in declaration order. Rank candidates by matching constant heads along the two operand trees. Use the presence of a theorem binder whose type resembles a local hypothesis to break structural-score ties, followed by the same declaration order as the baseline.

The ranked worker scans the same bounded prefix of imported declarations and retains up to 64 candidates. Each operand comparison traverses at most three levels of constant-headed application. The local-hypothesis signal is a syntactic approximation and supplies neither a unifier nor a proof. Both arms use the same theorem application, premise solvers, heartbeat ceiling, and independent certificate replay. The ranking applies to equality goals only. The benchmark selects it by replacing the tactic in the existing isolated worker. The CLI still uses the original tactic. [Lean implementation](../Helianthus/Search/Playground.lean)

The earlier restricted-injectivity example is a retrieval diagnostic. Fresh true probes cover images of differences, images of preimages with a range hypothesis, and real square roots of products and quotients. The quotient probe needs a strict inequality converted to a non-strict one. Controls include the false unrestricted product rule and the false four-point image equality. Compare isolated ranked and original premise search with Grind, then check whether gains survive the full portfolio. [Cases and oracle proofs](../benchmarks/mathlib_disjunctions.py)

| Forward goal | Original premise solver | Ranked premise solver | Grind |
| --- | --- | --- | --- |
| Image of intersection under restricted injectivity | Open | Proved via `Set.image_inter_on` | Proved |
| Image of difference under injectivity | Open | Proved via `Set.image_diff` | Proved |
| Image of preimage under a range condition | Proved | Proved via `Set.image_preimage_eq_of_subset` | Proved |
| Real square root of a product under nonnegativity | Open | Proved via `Real.sqrt_mul` | Open |
| Real square root of a quotient under strict positivity | Open | Open | Open |
| Unrestricted real square root of a product | Open | Open | Open |
| Four-point false set image law | Open | Open | Open |

The ranking raised isolated coverage from one to four of the five true goals. Grind proved three of the five. The product identity was the fresh win beyond Grind. The quotient oracle uses `hy.le` to turn strict positivity into the nonnegativity premise of `Real.sqrt_div'`. The premise solver's portfolio has no dedicated real order conversion. This run alone does not establish whether that theorem reached the attempt stage. All eight isolated successes passed certificate replay. Every candidate ordering ran once per case. On the two false controls, ranking added 4.90 million and 2.76 million raw heartbeats respectively compared with declaration order, with no proof gains. These counts are Lean's raw counter units, before division by 1,000 for the budget. [Isolated results](../results/mathlib-ranked-premises-isolated.jsonl)

| Full CLI goal | Default | Original premise solver | Ranked premise solver |
| --- | --- | --- | --- |
| Real square root of a product under nonnegativity | Aesop proved, 11.25 s | Aesop proved, 14.51 s | Aesop proved, 14.42 s |
| Unrestricted real square root of a product | Inconclusive, 15.97 s | Inconclusive, 21.39 s | Inconclusive, 24.16 s |
| Four-point false set image law | Inconclusive, 14.88 s | Inconclusive, 18.01 s | Inconclusive, 19.31 s |

Aesop settled the positive product case in all three arms. Mathlib marks `Real.sqrt_mul` as a simp lemma. Both premise arms ran only on its unproved negation. On each false control both premise arms added two Lean workers over the default, one per polarity, with no verified conditions. Ranking added a further 2.77 s and 1.30 s respectively over the original premise solver without spawning additional workers. The wall times are single full-CLI runs. All three complete outcomes passed independent certificate replay. [Portfolio results](../results/mathlib-ranked-premises-portfolio.jsonl)

**Disposition.** Keep operand ranking as an experimental benchmark arm. It fixed the retrieval diagnostic and gained isolated coverage, with higher scan costs and no new full-portfolio proof on the cases measured. For the third Phase 4 experiment, hold retrieval fixed and test one-step discharge of instantiated premises from local order hypotheses. Begin with strict-to-nonstrict conversion and test on fresh goals with untagged bridge lemmas that remain open under the full default portfolio. Keep missing-hypothesis controls and measure whether the new discharger can help without another scan.

**Verification.** The full Lake build, the README CLI examples, and the symbolic premise replay regression passed.

## Phase 4 · Weaken local strict inequalities during premise solving

**Hypothesis and protocol.** An applicable theorem may leave a weak inequality that already follows from a strict local hypothesis. Keep the preceding experiment's equality ranking, 64-candidate cap, and worker budgets fixed. After assumption and reflexivity, check whether the instantiated premise has head `LE.le`. Try Mathlib's `le_of_lt` on up to 16 local hypotheses with head `LT.lt`, and require that the proof type is definitionally equal to the premise. A failed check rolls back before the next hypothesis. Computation and Omega remain available. The extra step uses the active goal's context and performs no additional declaration scan. It is enabled only in the benchmark variant. [Implementation](../Helianthus/Search/Playground.lean)

The cases include the earlier strictly positive square-root quotient, two fresh square-root consequences with untagged bridges, and real-power multiplication and division laws with untagged bridges. Power division tests two distinct weak premises. The missing-sign control drops the hypothesis from the square-root-zero goal and is false at one. Each case has a separately checked oracle. [Cases](../benchmarks/mathlib_disjunctions.py)

| Forward goal | Ranked premises | With order weakening |
| --- | --- | --- |
| Earlier square-root quotient from strict positivity | Open, 9.07M | Proved via `Real.sqrt_div'`, 8.58M |
| Square root of a negative real is zero | Open, 9.08M | Proved via `Real.sqrt_eq_zero'`, 8.72M |
| Square root is zero with no sign hypothesis | Open, 4.75M | Open, 4.75M |
| Square-root Bernoulli inequality | Open, 0.56M | Open, 0.56M |
| Real powers with a multiplied exponent | Resource limit, 50.00M | Proved via `Real.rpow_mul`, 6.41M |
| Real power of a quotient | Resource limit, 50.00M | Proved via `Real.div_rpow`, 12.49M |

The columns report raw tactic heartbeats in millions, including lookup and premise solving. The same ranked retrieval proved four of five true goals with the order rule and none without it. The four new certificates passed independent replay. On the missing-sign control, neither isolated worker proved the false statement. The Bernoulli inequality remained open. Its conclusion is an inequality, so the tactic uses the unranked retrieval path on that case. This comparison does not show whether the Bernoulli bridge reached premise solving. [Isolated results](../results/mathlib-local-order-isolated.jsonl)

| Full CLI goal | Default | Ranked premises | With order weakening |
| --- | --- | --- | --- |
| Real powers with a multiplied exponent | Inconclusive, 16.58 s | Inconclusive, 30.28 s | Proved, 22.25 s |
| Real power of a quotient | Inconclusive, 16.69 s | Inconclusive, 31.19 s | Proved, 23.66 s |
| Unrestricted square-root product identity | Inconclusive, 15.99 s | Inconclusive, 23.60 s | Inconclusive, 23.77 s |
| Square root is zero with no sign hypothesis | Disproved, 10.86 s | Disproved, 15.34 s | Disproved, 15.32 s |

All five complete CLI outcomes passed independent replay. On the false controls, the local rule caused no change in worker count or verified results versus ranked premises. The extra ranked stage itself still cost time relative to the default. Both real-power wins avoided the ranked baseline's positive-side heartbeat limit and the subsequent partial-recovery workers. Each measurement is one run per configuration on a small set of hand-selected goals. It establishes a capability gain on those goals without estimating general coverage or runtime. [Portfolio results](../results/mathlib-local-order-portfolio.jsonl)

**Phase 4 disposition.** Advance the experimental one-step library premise solver to Phase 5. The three experiments separate the value of applying imported theorems on symbolic goals, the cost and benefit of equality ranking, and the benefit of weakening local order assumptions. Freeze the ranked order variant for analysis. Characterize kernel soundness, the fragment it can cover under explicit retrieval and discharge assumptions, and where the declaration, candidate, premise, and heartbeat caps limit coverage. Keep the experimental ranking and order rule out of the default portfolio pending a separate integration round.

**Verification.** The full Lake build, README CLI examples, and symbolic premise replay regression passed.

## Phase 5 · One-step library premise search

**Frozen variant.** Analyze `atp_library_premises_ranked_order` as evaluated in the previous round, with Lean and Mathlib v4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The SHA-256 of the search source is `5de1400851d7d01fa41413aabe544410cebb8a66cee282a1a67bd7483c2fcfa5`. The CLI scheduling and comparison harness hashes are `1e356f662ace9d16ec721fbd90794dd6fe336fef23190b1a69d747eb0241ae8e` and `d9dd0c135d90d4be475711cb1190460499a1644e30ed3079463f4674bdc9b65f`. The analysis adds a theory module to the build. [Search source](../Helianthus/Search/Playground.lean) · [CLI](../atp.py) · [Harness](../benchmarks/mathlib_disjunctions.py)

**Soundness.** A bridge supplies an implication from its instantiated subgoals to the goal. An equivalence can supply the implication via either projection. Lean proves that sound terminal discharges compose with that implication. The strict-order rule constructs an application of Mathlib's `le_of_lt` and checks that the resulting weak relation has the requested type by definitional equality. The model proves the corresponding relation law under the weakening implication and matching endpoints. No claim about validity depends on the shortlist score. The tactic rolls back unsuccessful branches, rejects unfinished proof terms and checks the bridge's axiom dependencies. The CLI then independently replays the complete expression at trust level zero against the original proposition for the polarity being searched. Replay checks the entire certificate's axiom dependencies against the allowlist, including the discharger and any imported rules it uses. The formal model treats application and discharge as checked operations and does not formalize Lean's elaborator or verifier. [Lean theory](../Helianthus/Theory/LibraryPremises.lean) · [Certificate checker](../Helianthus/Benchmark/Check.lean) · [Replay invocation](../benchmarks/protected.py)

**Coverage and termination.** Fix a goal, a finite ordered list of admitted bridges after filtering and ranking, a selected instantiation and direction per applicable bridge, and the terminal verdicts in the resulting local contexts. Without resource interruptions, the model succeeds exactly when a bridge in the attempt prefix has at most two residual goals and each passes the terminal check. To transfer this sufficient condition to the tactic, the bridge must be imported, reached within the declaration visit cap, accepted by the syntactic filter, retained by ranking, attempted with the requisite direction and instantiation, and accepted by certificate replay. It must close in the implemented premise order. In particular, the model treats any effects of earlier discharges on later metavariables as part of the fixed verdicts. For order weakening, a usable strict hypothesis must occur within the first 16 strict-shaped hypotheses, with a synthesizable instance and a definitionally equal weak proposition. Lean checks boundary examples in which an otherwise usable proof is missed by the 64-declaration window, the two-premise cap, or the 16-hypothesis window. A width-limited one-step search also has no recursive library-application guarantee when a premise needs a second theorem. Assumption, reflexivity, closed decision and Omega can cover additional cases within their own domains. The structural scans are finite, and worker heartbeat, memory and wall-clock limits bound actual runs even when a primitive tactic is expensive. A ranked scan can exhaust its worker budget while building the shortlist, before attempting any bridge. [Lean theory](../Helianthus/Theory/LibraryPremises.lean) · [Search source](../Helianthus/Search/Playground.lean)

**Work and memory.** Let `V` be declarations visited, `U` imported modules traversed, `A ≤ V` admitted declarations, `K = 64` shortlist slots, and `H` local hypotheses. The rank calculation includes operand syntax and testing eligible binders against locals. Charge these expression costs separately. In the worst case, maintaining the sorted array costs `O(AK)` slot operations, even when no bridge works. Streaming adds `O(U + V)` traversal overhead, with at most 500,000 declaration visits. The unranked path can stop earlier. There are at most `2K` directional attempts and `4K` terminal premise calls. A weak-order call scans up to `H` local entries and tries at most 16 strict proofs. This gives `O(KH)` local traversal and at most 4,096 weakening constructions in the bounded attempt phase. Typeclass synthesis, definitional equality, application, Omega, axiom audit and replay have their own costs. These counters alone do not bound those operations in constant time. The shortlist retains `O(K)` references into immutable declarations and the ranker retains up to `O(H)` local type references. Those bounds exclude the imported environment, transient expressions, tactic state and certificates.

In the Phase 4 order ablation, the two positive real-power searches fell from the isolated 50-million raw-heartbeat ceiling to 6.41 and 12.49 million raw heartbeats when order weakening supplied the required premises. The two false controls in the CLI paid about 4.5 and 7.8 seconds over the default with the full ranked stage enabled, with nearly the same cost when weakening was disabled. This points to retrieval and worker startup as separate integration costs. The hand-selected cases and single timings support no average-case estimate. [Phase 4 order experiment](#phase-4--weaken-local-strict-inequalities-during-premise-solving)

**Disposition.** The benchmark variant is ready for a separate opt-in integration round. Park automatic scheduling until a broader, independently sourced suite measures coverage and cost on open goals, including whether a failed bridge leaves useful verified conditions. Rotate to Phase 3 on finite-map lookup after updates. Compare standard Lean rewriting with a bounded search that splits only on key equalities relevant to a particular query, starting with symbolic updates whose keys can alias.

**Verification.** The full Lake build passed. The new theory module also checked at trust level zero with warnings treated as errors. The evaluated tactic, CLI and harness hashes match the frozen version.

## Phase 3 · Query-directed lookup after finite-map updates

**Gap and hypothesis.** In a chain of symbolic writes and erases, unknown aliasing leaves ordinary rewriting with nested conditionals. A lookup needs only tests of whether an update key equals its query, rather than an enumeration of equalities among all keys. Start with Lean's standard `Std.HashMap` lookup laws and compare with ordinary and contextual `simp only` using those same laws, plus Grind. Keep the approach for further study if it closes fresh symbolic identities that rewriting leaves open within the same budget. If it provides no extra coverage or its branching cost grows without a useful advantage, park it. [Implementation](../Helianthus/Search/FiniteMap.lean)

The prototype rewrites lookups after insertion and erasure into key tests. It selects the outer test on the left or right of the remaining lookup equality and splits both expressions together. Each branch simplifies with its new local fact. Hit branches can discard shadowed updates. Residual leaves try reflexivity or substitution followed by contradiction. A single 64-split budget covers the entire tree. Results replay in Lean against the original statement. The first benchmark uses `HashMap Nat Nat`, with a symbolic base map, keys, and values. It also includes false controls where keys may alias and a true goal with a residual arithmetic obligation. [Benchmark and oracle proofs](../benchmarks/finite_map_lookup.py)

| Forward goal | Rewrite | Contextual rewrite | Grind | Query splits |
| --- | --- | --- | --- | --- |
| Latest write shadows the earlier write | Open | Proved | Proved | Proved, 1 |
| Erase and insert at distinct keys commute at the query | Open | Open | Proved | Proved, 2 |
| Reversed same-value writes, 2 keys | Open | Open | Proved | Proved, 1 |
| Reversed same-value writes, 4 keys | Open | Open | Heartbeat limit | Proved, 3 |
| Reversed same-value writes, 8 keys | Open | Open | 30-second timeout | Proved, 7 |
| Lookup of a value computed with addition | Open | Open | Proved | Open |
| Erase and insert with possible aliasing | Open | Open | Open | Open |
| Distinct-value writes with possible aliasing | Open | Open | Open | Open |

Query splitting verified five of six true goals. Grind verified four, including the computed-value control that query splitting missed. Plain and contextual rewriting verified zero and one respectively. All ten complete forward proofs passed independent replay. Separately checked witnesses refute both aliasing controls. On the three shared successes, query splitting used 8.6%, 7.4%, and 2.0% of Grind's tactic heartbeats respectively. Contextual rewriting was cheaper for overwrite and generated a 168 KB certificate compared with 387 KB for splitting. The four- and eight-key reversal proofs used 0.67 and 2.03 million raw heartbeats and produced certificates of 1.19 MB and 3.46 MB. The reversed chains are one generated family, so their scaling does not establish behavior on arbitrary mixed updates. [Raw results](../results/finite-map-lookup-phase3.jsonl)

**Disposition.** Advance the prototype to a bounded Phase 4 round. First test whether factoring branches that yield the same lookup value reduces proof size and replay work. Use fresh chains with interleaved inserts and erases, plus distinct-value controls, to check that any reductions survive beyond the same-value reversal family. Retain contextual rewriting and Grind as baselines.

**Verification.** The full Lake build and all 32 search runs completed. The independent checker replayed all eight oracles and all ten complete search proofs. A direct trust-level-zero check with warnings treated as errors also passed for the two symbolic probes.

## Phase 4 · Group finite-map updates that return the same value

**Hypothesis and protocol.** After rewriting a lookup, consecutive tests that return the same result can be treated as one disjunction. This can avoid separate proofs of the same hit branch. A Lean theorem rewrites two adjacent equal-result tests into a guarded hit and a common miss. The grouped tactic then uses Lean's ordered disjunction rewrites to align equivalent orders before splitting. An erase contributes `none` as its hit value. Grouping preserves the relative order of tests with different results. Compare the grouped tactic with the original splitter, ordinary and contextual rewriting, and Grind using the same process, heartbeat, and split budgets as Phase 3. Record split counts, raw tactic heartbeats, certificate size, and independent kernel replay cost. [Implementation](../Helianthus/Search/FiniteMap.lean)

The experiment includes a reversal anchor, fresh mixed chains with two and three reordered runs, and two fresh shadowing cases. The distinct-value shadowing case contains an earlier write of a different value at the repeated key. False controls reorder across a result boundary or reverse writes of different values with potential aliases. Independent proofs establish the labels before scoring. [Harness](../benchmarks/finite_map_lookup.py)

| Forward goal | Query splits | Grouped splits | Certificate bytes, original → grouped | Kernel declaration check, original → grouped |
| --- | --- | --- | --- | --- |
| Reversed writes, 4 keys | Proved, 3 | Proved, 0 | 1,191,092 → 698,223 | 26.4 → 15.1 ms |
| Mixed insert and erase runs | Proved, 3 | Proved, 0 | 1,128,365 → 596,898 | 25.2 → 14.1 ms |
| Mixed runs with two written values | Proved, 5 | Proved, 0 | 1,991,715 → 961,401 | 47.6 → 21.2 ms |
| Shadowed write of the same value | Proved, 2 | Open | — | — |
| Shadowed write of a distinct value | Proved, 2 | Open | — | — |
| Cross-run reorder with possible aliasing | Open | Open | — | — |
| Distinct-value reorder with possible aliasing | Open | Open | — | — |

On the two fresh reordered mixed chains, grouping cut certificate bytes by 47% and 52%. It used about 55% and 43% of the original tactic heartbeats respectively. The displayed replay times measure only the declaration check, once per certificate. Ordinary and contextual rewriting and Grind left all seven forward goals open under the shared limits. All eight successful searches and all seven label proofs passed independent replay. [Raw results](../results/finite-map-grouped-phase4.jsonl)

Grouping lost two original successes. In the same-value shadowing case, a branch acquired `¬(a = q ∨ c = q)`, then split on an older occurrence of `a = q`. After substitution the context contained `¬(q = q ∨ c = q)`, which the leaf tactic did not recognize as contradictory. The grouped miss implies both atomic misses, but the tactic currently keeps only the combined proposition. Grouping remains experimental.

**Next experiment.** Propagate atomic misses from a negated disjunction using Lean proofs. Compare with grouping alone and the original splitter on these regressions and fresh shadowed chains with aliasing. Measure whether the propagation restores coverage and how much it costs on open goals.

**Verification.** The full Lake build and all 35 comparison runs completed. A focused rerun after limiting disjunctive guards to the grouped tactic reproduced the mixed-run success and the shadowing regression.

## Phase 4 · Propagate individual misses from grouped map lookups

**Hypothesis and protocol.** A miss on a grouped test `p ∨ q` supplies checked proofs of both `¬p` and `¬q`. Recursively project the negated disjunction into its leaf inequalities and add them only in the miss branch. The regular lookup simplifier can then remove an older update at a key already ruled out. Keep the original splitter and grouping without propagation as comparison arms with the same 64-split, 200,000-heartbeat and 30-second limits. The propagation arm changes only the miss-branch context. [Implementation](../Helianthus/Search/FiniteMap.lean)

Recheck the two shadowing regressions and a zero-split grouping success. Test fresh chains with a shadowed erase and a four-key group above a shadowed write. Retain a true computed-value goal with a residual arithmetic obligation and two false alias controls. One false control differs only when the newer group misses, so it exercises propagation before the search reaches an unproved equality. [Benchmark and oracles](../benchmarks/finite_map_lookup.py)

| Forward goal | Query splits | Grouped splits | With miss propagation | Certificate bytes, original → propagation |
| --- | --- | --- | --- | --- |
| Mixed runs with two written values | Proved, 5 | Proved, 0 | Proved, 0 | 1,991,715 → 961,401 |
| Shadowed write of the same value | Proved, 2 | Open | Proved, 1 | 865,122 → 685,025 |
| Shadowed write of a distinct value | Proved, 2 | Open | Proved, 1 | 865,459 → 685,352 |
| Fresh shadowed erase | Proved, 3 | Open | Proved, 1 | 1,275,831 → 933,856 |
| Fresh shadowed write under a four-key group | Proved, 4 | Open | Proved, 1 | 1,744,238 → 1,267,949 |
| Computed value when the group misses | Open | Open | Open | — |
| Unshadowed write when the group misses | Open | Open | Open | — |
| Cross-run aliasing | Open | Open | Open | — |

Propagation restored both regressions and proved both fresh shadowing cases. The fresh certificates were 27% smaller than the original splitter's, and their independent kernel declaration checks fell from 30.7 to 24.6 ms and from 40.0 to 30.6 ms in single runs. The zero-split anchor retained its certificate size and tactic heartbeat count. On the three open controls, propagation added about 37,500, 3,500, and zero raw tactic heartbeats over grouping alone. These cases establish a benefit within symbolic lookup chains, with arithmetic in stored values still a limitation. [Raw results](../results/finite-map-propagation-phase4.jsonl)

**Disposition.** Advance grouped splitting with miss propagation to Phase 5. The grouping experiment reduced certificates on reordered mixed chains. The propagation experiment repaired the observed coverage loss and reduced split count on fresh cases. Analyze the lookup semantics, the validity of the grouping and miss rules, and the fragment where search is complete under an adequate split budget. Include replay-size tradeoffs and distinguish structurally bounded proof search from bounds on arbitrary simplifier work. The evaluated tactic's SHA-256 is `b9841ae39a355d663ee7fd246aa3caba5bd58150bbb52625140a25604f31c8e4`. It remains outside the CLI portfolio.

**Verification.** The full Lake build passed. The harness completed 24 searches, replayed 11 successful search certificates and independently verified all eight case oracles.

## Phase 5 · Grouped finite-map lookup and miss propagation

**Frozen variant.** Analyze `finite_map_lookup_propagate 64` on Lean v4.36.0. The tactic SHA-256 is `b9841ae39a355d663ee7fd246aa3caba5bd58150bbb52625140a25604f31c8e4`. The benchmark harness SHA-256 is `a29f300dce27bf3687fce77ecf93b76f746346798f46cda837fddffdc02433a2`. This phase adds a reference theory module. [Tactic](../Helianthus/Search/FiniteMap.lean) · [Comparison harness](../benchmarks/finite_map_lookup.py)

**Lookup semantics and soundness.** An update is a key and an optional result, with `none` denoting erase. A newest-first chain returns the first matching update and otherwise reads the base map. Lean proves that this interpretation is exactly `Std.HashMap` lookup after applying the chain under the library's equality and hashing assumptions. A contiguous run with an identical result can be represented by one any-match test. Lean proves that any permutation inside this run preserves the lookup, that a failed run rules out every key in it, and that any older update at a ruled-out key can be skipped. These rules also apply when the common result is `none`. A reorder across different results has no such guarantee. The tactic builds proofs using the imported lookup lemmas, case analysis, simplifier rewrites, and explicit disjunction projections. The benchmark independently replays the resulting Lean expression against the original statement and checks its axiom dependencies. The theory formalizes the lookup denotation and local rules, with no model of Lean's simplifier or term serialization. [Lean theory](../Helianthus/Theory/FiniteMap.lean) · [Certificate checker](../Helianthus/Benchmark/Check.lean)

**Bounded coverage.** The reference procedure exhaustively splits on a finite set of distinct key symbols at a fixed query. It assumes the two base lookup results and stored results can be compared at the leaves. Lean proves that it accepts exactly when the two modeled chains agree under all Boolean assignments to the query tests. Any concrete key instantiation induces such an assignment, including when distinct symbols denote the same key. The theory proves this transfer to actual map lookups. An arbitrary Boolean assignment can violate relationships among the concrete keys. Lean checks an example where a pair of abstract tests may disagree even though their concrete tests coincide. Exhaustive acceptance is sufficient for concrete equality. Exhaustive rejection alone does not refute a concrete goal. Assumptions that restrict aliasing require ruling out the infeasible branches.

For the experimental tactic, coverage is conditional on each branch exposing a recognized outer guard or reaching a leaf discharged by the existing simplifier, reflexivity or contradiction. The chosen group can rule out many old writes in a single miss branch. A hit on a disjunction cannot in general identify which key hit. Terminal arithmetic, different opaque base lookups and equalities requiring unrecognized rewriting remain outside the guarantee. The reference split theorem does not establish that the tactic chooses the same schedule or solves all identities in its input syntax.

**Termination and cost.** The full reference tree has exactly `2^n - 1` internal splits for `n` query bits, proved in Lean. An exhaustive tree on six bits uses 63 splits, and one on seven uses 127. Evaluating the two reference chains at each leaf costs at most one test per update plus the final result comparison. The tactic shares one counter across both children and visits at most `2B + 1` branch states under a budget of `B` splits, if each simplifier and leaf invocation terminates. Heartbeat, memory and wall-clock limits bound the worker separately. Search follows a depth-first schedule with at most `B` split frames and no global table of explored states. The live proof state can retain solved siblings and local facts and is not bounded by depth alone.

For a failed group with `k` leaf tests, propagation traverses the disjunction once and produces `k` local proofs. A serialized expression can repeat projection prefixes. For example, independently printing every path down a skewed disjunction tree can take quadratic total path length. The split bound alone therefore gives no useful linear bound on certificate bytes or replay time. Both depend on simplifier proof terms, lookup expressions and how the exporter represents shared subterms. The previous experiments showed reductions on reordered runs and shadowing, with larger certificates still possible as chains grow. Single-run check times document those examples without an average-case guarantee. [Grouping experiment](#phase-4--group-finite-map-updates-that-return-the-same-value) · [Propagation experiment](#phase-4--propagate-individual-misses-from-grouped-map-lookups)

**Disposition.** Ready for a separate opt-in integration round. Park default scheduling until independently sourced map goals establish that the gain transfers beyond the constructed chains, with acceptable search and replay costs on open goals. Rotate to Phase 3 on constructing witnesses for minima of finite candidate collections. Start with symbolic nonempty lists and compare carrying a checked witness through a scan with simplification and general search on membership and optimality obligations.

**Verification.** The full Lake build passed. The theory also checked at trust level zero with warnings treated as errors. The frozen tactic and harness hashes match the Phase 4 versions.
