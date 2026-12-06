# Research Project: Discovery of Efficient Deterministic Automated Theorem-Proving Algorithms

## Primary objective

Conduct original computer science research into the discovery of substantially more effective automated theorem-proving algorithms.

Modern neural theorem provers and large language models have demonstrated impressive mathematical reasoning capabilities, but their inference costs are substantial. Investigate whether these capabilities can be reproduced, approximated, or surpassed using computationally efficient, deterministic algorithms.

Do not assume that existing theorem-proving paradigms are optimal. You are encouraged to investigate fundamentally different approaches.

Any major results should be also be recorded in README.md, so that users inspecting this research project can immediately see what the research has yielded the first time they open the project.

Keep the README command examples runnable as the CLI changes. After `lake build`, run `python3 -m unittest benchmarks.test_playground.PlaygroundTest.test_readme_cli_examples` when changing the CLI, its example solvers, or the examples themselves.

## Requirements

The resulting algorithms should ideally:

- Execute deterministically, including deterministic tie-breaking and search scheduling.
- Require no large language model inference during proof search.
- Produce formally verifiable mathematical proofs.
- Improve upon established theorem-proving baselines.
- Generalize to unseen mathematical problems.
- Minimize runtime and memory consumption.
- Preserve theoretical completeness where possible, or explicitly document any completeness limitations.

Small learned models may be investigated as intermediate solutions, but prioritize conventional symbolic and algorithmic approaches.

The research process itself may use randomized, evolutionary, neural, or other computational techniques.

## Phase 1: Literature review

Investigate existing research in:

- Automated theorem proving and first-order resolution.
- Superposition and equational reasoning.
- SAT and SMT solving.
- Guided proof-tree search.
- Premise selection.
- Term rewriting and equality saturation.
- Automated lemma discovery.
- Inductive theorem proving.
- Proof complexity.
- Neural theorem proving.
- Machine-learned search heuristics.
- Algorithm synthesis and evolutionary programming.
- Derandomization and knowledge distillation.

Identify unresolved problems, bottlenecks, promising research opportunities, and potentially useful connections between different fields.

Do not claim novelty without reviewing relevant prior work.

## Phase 2: Experimental infrastructure

Establish a reproducible theorem-proving environment using Lean 4 and appropriate existing provers.

Create baseline measurements using Aesop and other relevant proof-search methods.

Develop an automated benchmarking framework with separate development, validation, and protected test datasets.

Measure proof success rates, runtime, memory usage, explored proof states, proof length, and generalization across mathematical domains.

Ensure that benchmark results cannot be manipulated by changing theorem statements, introducing unauthorized axioms, accessing existing target proofs, modifying evaluation logic, or exploiting verification weaknesses.

## Phase 3: Algorithm discovery

Investigate and implement novel algorithms addressing one or more of the following:

1. Deterministic proof-state evaluation.
2. Efficient mathematical premise selection.
3. Structural recognition of appropriate proof strategies.
4. Automated discovery of useful auxiliary lemmas.
5. Recognition and merging of equivalent proof states.
6. Learning from failed proof-search attempts.
7. Sound pruning and search-space reduction.
8. Adaptive allocation of computational resources.
9. Extraction of mathematical heuristics from neural theorem provers.
10. Alternative proof representations and mathematical abstractions.
11. Hybridization of specialized mathematical decision procedures.
12. Fundamentally new proof-search paradigms.

Do not restrict research to incremental modifications of existing algorithms.

## Phase 4: Iterative experimentation

Repeatedly:

1. Analyze the performance and failure modes of existing algorithms.
2. Formulate specific, testable hypotheses.
3. Implement candidate improvements.
4. Execute controlled experiments.
5. Compare against established baselines.
6. Investigate unexpected results.
7. Retain promising algorithms and document unsuccessful approaches.
8. Combine or substantially redesign promising methods.

Maintain multiple competing research directions rather than prematurely committing to one approach.

Distinguish algorithmic improvements from implementation optimizations and benchmark-specific tuning.

## Phase 5: Theoretical analysis

For promising algorithms, investigate:

- Soundness.
- Completeness.
- Termination properties.
- Worst-case computational complexity.
- Relevant average-case or empirical complexity.
- Memory requirements.
- Conditions under which the algorithm is particularly effective.
- Mathematical domains in which the algorithm fails.

Provide formal proofs of theoretical claims where feasible. Do not infer universal guarantees from empirical success alone.

## Reporting

Maintain a detailed research log containing:

- Hypotheses and motivations.
- Literature references.
- Algorithm descriptions and pseudocode.
- Source code and reproducible experiments.
- Benchmark results.
- Ablation studies.
- Failed experiments and explanations.
- Limitations and unresolved questions.
- Proposed future research directions.

Only claim a breakthrough if the evidence supports it.

Conclude by identifying the most promising discovered algorithms, explaining their behavior, documenting their limitations, and comparing them rigorously against established approaches.

## Research principles

Prioritize genuine mathematical and algorithmic innovation over superficial benchmark improvements.

Do not merely generate speculative algorithms: implement and test them whenever feasible.

You may use expensive AI computation to discover algorithms, but prioritize algorithms that are inexpensive to execute independently afterward.

The ultimate goal is to discover better ways of discovering mathematical proofs.

Addendum: Clarification on goals

For clarification, the ideal goal is to discover better ways of discovering mathematical proofs so that we can construct an overall better general-purpose ATP, which consists of multiple individual search algorithms that are ideally constructed to be more effective and efficient than existing methods, hopefully more cost efficient than using an AI agent for mathematical reasoning. Ideally, this ATP should be able to handle a wide variety of problems, ranging from basic to advanced problems and ranging from common to niche problems in mathematics. Ideally, this ATP should also be able return useful partial results to certain problems it cannot fully solve (whether it's because the configurations limit its search or because the problem itself is simply too difficult). This may mean that the ATP may become larger and more complex over time (this is expected: proof search has always been complex), though this is not an excuse for sloppy code: optimization is still desired. This is an ambitious goal that can be reached incrementally, but it also means that you should balance between disocvering new and better algorithms and continuously refining existing ones you've already implemented.

Addendum: Cycling through phases

| Stage | Decision |
| --- | --- |
| **Phase 3 · Open a research thread** | Name the capability gap, the proposed mechanism, and the baseline. Write down what evidence would justify keeping the method and what result would make us move on. |
| **Phase 4 · Run a bounded round** | Start with a default of three experiments that test distinct hypotheses. Validate on fresh cases, keep false and still-open controls, and compare under a shared budget. Review after each experiment and again at the end of the round. |
| **Phase 5 · Analyze the retained method** | Freeze the version being analyzed. State why the generated proofs are sound, what fragment the search covers, and where termination, completeness, or cost claims depend on assumptions. Prove useful claims in Lean where feasible. |
| **Rotate and record** | Give the thread a status such as **ready for integration**, **parked with a return trigger**, or **closed with a negative result**. Start a Phase 3 thread that addresses a different capability gap. Keep the best results and reproducible evidence in the log. |

When Phase 4 has gone long enough: Move a promising method into Phase 5 as soon as the core mechanism is stable, it has shown a meaningful benefit on fresh cases, and the main failure modes are clear enough to analyze. Park or close a thread if two distinct follow-ups fail to produce a meaningful gain, or if the remaining ideas mostly tune the same cases. At the three-experiment review, allow one additional experiment if it can settle a named question that changes the decision. Count experiments by the hypothesis they test, so a single idea doesn’t consume the whole round through incidental debugging.

When to return: Record a concrete trigger when parking a thread. Examples include an independently sourced failure family, a shared benchmark showing the method is a major portfolio bottleneck, or a new theoretical result that suggests a different search rule. Integration should get its own bounded round, with coverage, cost on open goals, and usefulness of verified partial results measured at the ATP level.
