"""Check the three Horn schedules against an independent finite closure oracle."""

import random
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TACTICS = ("horn_saturate", "horn_tabled", "horn_demand")


def closure(rules):
    known = set()
    while True:
        next_known = known | {
            head for premises, head in rules if all(atom in known for atom in premises)
        }
        if known == next_known:
            return known
        known = next_known


def example(atoms, rules, target, tactic, derivable):
    parameters = " ".join(atoms)
    hypotheses = " ".join(
        f"(h{i} : {' → '.join((*premises, head))})"
        for i, (premises, head) in enumerate(rules)
    )
    header = f"example ({parameters} : Prop) {hypotheses}"
    if derivable:
        return f"{header} : {target} := by\n  {tactic}\n"
    return (
        f"{header} : True := by\n"
        "  fail_if_success\n"
        f"    have : {target} := by\n"
        f"      {tactic}\n"
        "  trivial\n"
    )


class HornScheduleTest(unittest.TestCase):
    def test_agreement_with_finite_horn_closure(self):
        rng = random.Random(20261201)
        examples = []
        outcomes = set()
        for _ in range(128):
            atoms = [f"p{i}" for i in range(rng.randrange(2, 8))]
            rules = [
                (rng.choices(atoms, k=rng.randrange(4)), rng.choice(atoms))
                for _ in range(rng.randrange(1, 18))
            ]
            target = rng.choice(atoms)
            derivable = target in closure(rules)
            outcomes.add(derivable)
            examples.extend(example(atoms, rules, target, tactic, derivable) for tactic in TACTICS)
        self.assertEqual(outcomes, {False, True})

        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "CheckHorn.lean"
            source.write_text(
                "import ATPResearch.Search.Horn\n\n"
                "set_option linter.unusedVariables false\n\n" + "\n".join(examples),
                encoding="utf-8",
            )
            run = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", str(source)],
                cwd=ROOT, capture_output=True, text=True, timeout=60,
            )
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)


if __name__ == "__main__":
    unittest.main()
