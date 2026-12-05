#!/usr/bin/env python3
"""Emit the fixed, synthetic Phase 3 Horn development cases as JSON."""

import json


def case(case_id, family, atoms, clauses, target):
    context = " →\n  ".join([*clauses, target])
    return {
        "id": case_id,
        "domain": "propositional",
        "family": family,
        "statement": f"∀ ({' '.join(atoms)} : Prop),\n  {context}",
    }


def chain(length):
    atoms = [f"p{i}" for i in range(length + 1)]
    rules = [f"({left} → {right})" for left, right in zip(atoms, atoms[1:])]
    return case(f"horn-chain-{length}", "horn-chains", atoms, [atoms[0], *rules], atoms[-1])


def with_distractors(width):
    atoms = ["p", "q", "r", "s"]
    irrelevant = [f"d{i}" for i in range(width + 1)]
    rules = [f"(d0 → {atom})" for atom in irrelevant[1:]]
    clauses = ["d0", *rules, "p", "(p → q)", "(q → r)", "(r → s)"]
    return case(f"horn-distractors-{width}", "horn-irrelevant-fanout", irrelevant + atoms, clauses, "s")


def diamonds(layers):
    atoms = ["p0"]
    clauses = ["p0"]
    for layer in range(layers):
        left, right = f"l{layer}", f"r{layer}"
        source, result = f"p{layer}", f"p{layer + 1}"
        atoms.extend((left, right, result))
        clauses.extend((f"({source} → {left})", f"({source} → {right})", f"({left} → {right} → {result})"))
    return case(f"horn-diamonds-{layers}", "horn-diamonds", atoms, clauses, f"p{layers}")


def costly_alternative(depth, long_first):
    long_branch = [f"d{i}" for i in range(depth + 1)]
    rules = [f"({left} → {right})" for left, right in zip(long_branch[1:], long_branch)]
    producers = ["(p → target)", "(d0 → target)"]
    if long_first:
        producers.reverse()
    order = "long-first" if long_first else "short-first"
    return case(
        f"horn-alternative-{order}-{depth}", "horn-competing-producers",
        ["p", "target", *long_branch], ["p", *producers, *rules], "target",
    )


def main():
    cases = [
        chain(8), chain(24), with_distractors(16), with_distractors(64), diamonds(6),
        costly_alternative(48, long_first=False), costly_alternative(48, long_first=True),
        case("horn-late-subscription", "horn-late-premise-witness", ["p", "q", "r", "t"],
             ["p", "(p → q → t)", "(r → q)", "(p → p → r)"], "t"),
        case("horn-repeated-premise", "horn-premise-multiplicity", ["p", "q"],
             ["p", "p", "(p → p → q)"], "q"),
        case("horn-seeded-cycle", "horn-cycles", ["p", "q", "r"],
             ["p", "(p → q)", "(q → p)", "(q → r)"], "r"),
        case("horn-unseeded-cycle", "horn-cycles", ["p", "q", "r"],
             ["(p → q)", "(q → p)", "(q → r)"], "r"),
    ]
    print(json.dumps(cases, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
