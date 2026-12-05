"""Lean regressions for induction generalization and its goal handling."""

import json
import re
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

SOURCE = """import ATPResearch.Search.JointInduction

set_option linter.unusedSimpArgs false

def walk : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => walk n (acc + 1)

example (n a : Nat) : walk n (a + a) = a + a + n := by
  fail_if_success
    induct_all n with
      simp_all (config := { failIfUnchanged := false })
        [walk, Nat.succ_eq_add_one, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  induct_abstract n with
    simp_all (config := { failIfUnchanged := false })
      [walk, Nat.succ_eq_add_one, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

example (n a : Nat) : walk n (a + a) = n + (a + a) := by
  induct_equations n with
    simp_all (config := { failIfUnchanged := false })
      [walk, Nat.succ_eq_add_one, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

example (a b n : Nat) : walk n (a + a) + b = n + (a + a) + b := by
  induct_auto

example (a b n : Nat) : walk n (a + a) + b = n + (a + a) + b := by
  induct_auto_context

def walkForward (a n : Nat) : Nat := walk n a

example (a n : Nat) : walkForward a n = n + a := by
  fail_if_success induct_auto
  induct_auto_wrappers

def tick : Nat → Bool → Nat → Nat
  | 0, _, acc => acc
  | n + 1, flag, acc => tick n (!flag) (1 + acc)

example (n : Nat) (flag : Bool) (acc offset : Nat) :
    tick n flag acc + offset = acc + n + offset := by
  fail_if_success induct_auto_wrappers
  induct_auto_split

def skipBudget : Nat → List Nat → List Nat
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, _ :: xs => skipBudget n xs

example (n : Nat) (xs : List Nat) : skipBudget n xs = xs.drop n := by
  fail_if_success induct_auto_wrappers
  induct_auto_split

example (flag : Bool) : (flag || false) = flag := by
  atp_induction_split_once
    first
    | guard_target = (false || false) = false
      rfl
    | skip
  guard_target = (flag || false) = flag
  cases flag <;> rfl

def squash : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => squash n (min 1 acc)

example (n a : Nat) : squash n (a - a) + 1 = 1 := by
  induct_equations n with
    simp_all (config := { failIfUnchanged := false }) [squash]

example (bound : Nat) (xs : List (Fin bound)) :
    (xs.length + bound = bound + xs.length) ∧ True := by
  constructor
  · induct_all xs with
      simp_all (config := { failIfUnchanged := false }) [Nat.add_comm]
  · trivial

mutual
  def relayA : Nat → Nat
    | 0 => 7
    | n + 1 => relayB n + 1
  def relayB : Nat → Nat
    | 0 => 7
    | n + 1 => relayA n + 1
end

example (n : Nat) : (relayB n = 7 + n) ∧ True := by
  constructor
  · fail_if_success induct_auto_split
    induct_auto_joint
  · trivial

mutual
  def raised : Nat → Nat
    | 0 => 4
    | n + 1 => plain n + 2
  def plain : Nat → Nat
    | 0 => 3
    | n + 1 => raised n
end

example (n : Nat) : n = n := by
  fail_if_success
    have : raised n = n + 4 := by induct_auto_joint
  rfl

example (n : Nat) : raised n = n + 4 := by
  fail_if_success induct_auto_joint_omega
  induct_auto_offsets

example (n : Nat) : plain n = n + 3 := by
  induct_auto_offsets

example (n : Nat) : n = n := by
  fail_if_success
    have : raised n = n + 5 := by induct_auto_offsets
  rfl

mutual
  def grounded : Nat → Nat
    | 0 => 7
    | n + 1 => rising n - (n + n)
  def rising : Nat → Nat
    | 0 => 7
    | n + 1 => grounded n + ((n + 1) + (n + 1))
end

example (n : Nat) : grounded n = 7 := by
  fail_if_success induct_auto_offsets
  induct_auto_affine

example (n : Nat) : rising n = n + n + 7 := by
  induct_auto_affine_two

example (n : Nat) : raised n = 4 + n := by
  induct_auto_mixed

mutual
  def signal : Nat → Nat
    | 0 => 0
    | n + 1 => silence n + (if n + 1 = 3 then 1 else 0)
  def silence : Nat → Nat
    | 0 => 0
    | n + 1 => signal n - (if n = 3 then 1 else 0)
end

example (n : Nat) : signal n = (if n = 3 then 1 else 0) := by
  fail_if_success induct_auto_offsets
  induct_auto_mixed

example (n : Nat) : relayA n = n + 7 := by
  induct_auto_exact_reuse

example (n : Nat) : plain n = 3 + n := by
  induct_auto_exact_reuse

example (n : Nat) : (relayA n = 7 + n) ∧ True := by
  constructor
  · induct_auto_probe
  · trivial

mutual
  def identityLeft : Nat → Nat
    | 0 => 0
    | n + 1 => identityRight n + 1
  def identityRight : Nat → Nat
    | 0 => 0
    | n + 1 => identityLeft n + 1
end

example (n : Nat) : identityLeft n = n := by induct_auto_probe

example (n : Nat) : (relayA n = 7 + n) ∧ True := by
  constructor
  · induct_auto_symbolic
  · trivial

example (n : Nat) : identityLeft n = n := by induct_auto_symbolic

example (n : Nat) : raised n = n + 4 := by induct_auto_symbolic
"""

NORMALIZATION_SOURCE = """import ATPResearch.Search.JointInduction
import ATPResearch.Benchmark.JointNormalizationCases

open ATPResearch.JointNormalizationCases
open Lean Elab Tactic

local elab "test_affine" : tactic => withMainContext do
  let predecessor ← Lean.Meta.getFVarFromUserName `n
  unless ← ATPResearch.AffineNormalization.prove (← getMainGoal) predecessor.fvarId! do
    throwError "affine normalization declined the goal"

example (n : Nat) : (3 * n + 4) - (n + n) = n + 4 := by test_affine

example (n : Nat) : (n - 3) + 3 - (3 - n) = n := by
  fail_if_success test_affine
  omega

example (n : Nat) : n + 1 ≠ n := by
  intro h
  fail_if_success test_affine
  omega

example (n : Nat) : (guardedA n = n + 3) ∧ True := by
  constructor
  · induct_auto_normalize
  · trivial

example (n : Nat) : crossingA n = n + 1 := by induct_auto_normalize
"""

SUCCESSOR_SOURCE = """import ATPResearch.Search.JointInduction
import ATPResearch.Benchmark.JointSuccessorCases

open ATPResearch.JointSuccessorCases
set_option linter.unusedSimpArgs false

example (n : Nat) : (directA n = n + n + 1) ∧ True := by
  constructor
  · induct_auto_narrow
  · trivial

example (n : Nat) : ringA n = 5 + n + (n + n) := by induct_auto_narrow

example (n : Nat) : wrappedA n = n + n + n + 4 := by induct_auto_narrow

example (n : Nat) : (crossingA n = n + n + 2) ∧ True := by
  constructor
  · induct_auto_narrow
  · trivial

example (n : Nat) : plain n = n + n := by induct_auto_narrow
"""

SCHEDULE_SOURCE = """import ATPResearch.Search.JointInduction
import ATPResearch.Benchmark.JointScheduleCases

open ATPResearch.JointScheduleCases
set_option linter.unusedSimpArgs false

example (n : Nat) : cycleA n = n + n + (n + n) + 3 := by induct_auto_joint_first

example (n : Nat) : (maskedA n = n + 1) ∧ True := by
  constructor
  · induct_auto_joint_first
  · trivial

example (n : Nat) : maskedA n = n + 1 := by induct_auto_narrow
example (n : Nat) : oneWay n = walk n := by induct_auto_joint_first
example (n : Nat) : forwarding n = n + n + n := by induct_auto_joint_first
"""

CANCELLATION_SOURCE = """import ATPResearch.Search.JointInduction
import ATPResearch.Benchmark.JointCancellationCases
import ATPResearch.Benchmark.JointScheduleCases

open ATPResearch.JointCancellationCases
set_option linter.unusedSimpArgs false

example (n : Nat) : (erasedA n = n + n + 4) ∧ True := by
  constructor
  · induct_auto_cancel
  · trivial

example (n : Nat) : partialA n = 5 + n + (n + n) := by induct_auto_cancel

example (n : Nat) : (restoreA n = n + n + 4) ∧ True := by
  constructor
  · induct_auto_cancel
  · trivial

example (n : Nat) : crossingA n = 2 + n + (n + n) := by induct_auto_cancel

example (n : Nat) : ATPResearch.JointScheduleCases.cancelledA n = n + n + 2 := by
  induct_auto_cancel
"""

ROOT_PROOF_SOURCE = """import ATPResearch.Search.JointInduction
import ATPResearch.Benchmark.JointRootCases
import ATPResearch.Benchmark.JointScheduleCases

open ATPResearch.JointRootCases
set_option linter.unusedSimpArgs false

example (n : Nat) : (carryA n = 3 + (n + n) + 2 * n) ∧ True := by
  constructor
  · induct_auto_root
  · trivial

example (n : Nat) : (branchA n = 5 * n + 6) ∧ True := by
  constructor
  · induct_auto_root
  · trivial

example (n : Nat) : fallbackA n = 7 * n + 2 := by induct_auto_root

example (n : Nat) : ATPResearch.JointScheduleCases.cancelledA n = n + n + 2 := by
  induct_auto_root
"""

HELPER_SOURCE = """import ATPResearch.Search.JointInduction
import ATPResearch.Benchmark.JointHelperCases
import ATPResearch.Benchmark.JointRootCases
import ATPResearch.Benchmark.JointCancellationCases

open ATPResearch.JointHelperCases
set_option linter.unusedSimpArgs false

example (n : Nat) : (ATPResearch.JointRootCases.fallbackA n = 7 * n + 2) ∧ True := by
  constructor
  · induct_auto_root_unfold
  · trivial

example (n : Nat) : ATPResearch.JointCancellationCases.restoreA n = n + n + 4 := by
  induct_auto_root_unfold

example (n : Nat) : chainA n = 6 * n + 8 := by induct_auto_root_unfold
example (n : Nat) : repeatA n = 4 * n + 4 := by induct_auto_root_unfold
example (n : Nat) : conditionalA n = 5 * n + 3 := by induct_auto_root_unfold
"""

SHARED_HELPER_SOURCE = """
mutual
  def sharedA : Nat → Nat
    | 0 => 4
    | n + 1 => sharedA n + (bump n + bump n - (n + n)) + (sharedB n - sharedB n)
  def sharedB : Nat → Nat
    | 0 => 1
    | n + 1 => sharedA n + 1
end

example (n : Nat) : sharedA n = 4 * n + 4 := by induct_auto_root_rewrite
"""

CONVERSION_SOURCE = """import ATPResearch.Search.JointInduction
import ATPResearch.Benchmark.JointHelperCases
import ATPResearch.Benchmark.JointConversionCases

open ATPResearch.JointHelperCases ATPResearch.JointConversionCases
set_option linter.unusedSimpArgs false

example (n : Nat) : (strideA n = 4 * n + 2) ∧ True := by
  constructor
  · induct_auto_root_composed
  · trivial

example (n : Nat) : mixedA n = n + (2 * n + 4) := by induct_auto_root_composed
example (n : Nat) : scaleA n = 5 * n + 8 := by induct_auto_root_composed
example (n : Nat) : clipA n = 3 * n + 2 := by induct_auto_root_composed
example (n : Nat) : repeatA n = 4 * n + 4 := by induct_auto_root_composed
"""


EARLY_ROOT_SOURCE = """import ATPResearch.Search.JointInduction
import ATPResearch.Benchmark.MutualNatValidationCases
import ATPResearch.Benchmark.JointRootCases

open ATPResearch.MutualNatValidationCases ATPResearch.JointRootCases
set_option linter.unusedSimpArgs false

example (n : Nat) : (doubleReassociated n = n + n) ∧ True := by
  constructor
  · induct_auto_root_early
  · trivial

example (n : Nat) : branchA n = 5 * n + 6 := by induct_auto_root_early

def addSevenByCase (n value : Nat) : Nat := if n = 0 then value + 7 else 7 + value

@[simp] theorem addSevenByCase_eq (n value : Nat) : addSevenByCase n value = value + 7 := by
  simp [addSevenByCase, Nat.add_comm]

mutual
  def stepByCase : Nat → Nat
    | 0 => 2
    | n + 1 => addSevenByCase n (stepByCase n) + (stepCompanion n - stepCompanion n)
  def stepCompanion : Nat → Nat
    | 0 => 4
    | n + 1 => stepByCase n % 3
end

example (n : Nat) : stepByCase n = 7 * n + 2 := by induct_auto_root_early

example (n : Nat) : zeroLeft n = 0 := by induct_auto_root_early
"""


PERIODIC_SOURCE = """import ATPResearch.Search.JointInduction
import ATPResearch.Benchmark.MutualNatValidationCases
import ATPResearch.Benchmark.MutualNatPeriodicCases

open ATPResearch.MutualNatValidationCases ATPResearch.MutualNatPeriodicCases

example (n : Nat) : (evenIndicator n = 1 - n % 2) ∧ True := by
  constructor
  · induct_auto_periodic
  · trivial

example (n : Nat) : nextPhase n = (n % 3 + 1) % 3 := by induct_auto_periodic
example (n : Nat) : dial n = Nat.mod n 4 := by induct_auto_periodic
example (n : Nat) : doubleWithResidue n = n + n := by induct_auto_periodic

example : drift 9 ≠ 9 % 3 := by decide

example (n : Nat) : ∃ k, k = n := by
  fail_if_success
    have : drift n = n % 3 := by induct_auto_periodic
  exact ⟨n, rfl⟩
"""


TRANSITION_SOURCE = """import ATPResearch.Search.JointInduction
import ATPResearch.Benchmark.MutualNatPeriodicCases
import ATPResearch.Benchmark.MutualNatTransitionCases
import ATPResearch.Benchmark.MutualNatSamplingCases
import ATPResearch.Benchmark.Export

open ATPResearch.MutualNatPeriodicCases ATPResearch.MutualNatTransitionCases
open ATPResearch.MutualNatSamplingCases (rotor)
open ATPResearch.ResidueTransition

example (n : Nat) : (nextPhase n = (n % 3 + 1) % 3) ∧ True := by
  constructor
  · induct_auto_periodic_table
  · trivial

example (n : Nat) : dial n = Nat.mod n 4 := by induct_auto_periodic_table

example : checkRows 3 (fun r next => .eq ((r + 1) % 3) next) = true := rfl
example : checkRows 3 (fun r next => .eq ((r + 1) % 4) next) = false := rfl

def smallStates : List Values := [⟨0, 2, 1⟩, ⟨1, 0, 2⟩, ⟨2, 1, 0⟩]

example : checkPackedRows 3 (fun _ _ current next =>
    .and (.eq ((current.second + 1) % 3) next.second)
         (.eq ((current.third + 1) % 3) next.third)) smallStates = true := rfl
example : checkPackedRows 3
    (fun _ _ current next => .eq (current.first + 1) next.first) smallStates = false := rfl

example (n : Nat) : (nextPhase n = (n % 3 + 1) % 3) ∧ True := by
  constructor
  · induct_auto_periodic_packed
  · trivial

example (n : Nat) : turn n = n % 8 := by induct_auto_periodic_packed

theorem sharedStates (n : Nat) : (turn n = n % 8) ∧ True := by
  constructor
  · induct_auto_periodic_packed_let
  · trivial

example (n : Nat) : (rotor n = n % 5) ∧ True := by
  constructor
  · induct_auto_periodic_packed_forward
  · trivial

example (n : Nat) : ∃ k, k = n := by
  fail_if_success
    have : drift n = n % 3 := by induct_auto_periodic_table
  fail_if_success
    have : drift n = n % 3 := by induct_auto_periodic_packed
  fail_if_success
    have : drift n = n % 3 := by induct_auto_periodic_packed_let
  fail_if_success
    have : drift n = n % 3 := by induct_auto_periodic_packed_forward
  exact ⟨n, rfl⟩
"""


GUARD_SOURCE = """import ATPResearch.Search.JointInduction
import ATPResearch.Benchmark.MutualNatGuardCases

open ATPResearch.MutualNatGuardCases

example (n : Nat) : zeroRoot n = n % 4 := by induct_auto_periodic_zero

example (n : Nat) : (deadRoot n = n % 4) ∧ True := by
  fail_if_success
    have : deadRoot n = n % 4 := by induct_auto_periodic_zero
  constructor
  · induct_auto_periodic_guards
  · trivial

example (n : Nat) : ∃ k, k = n := by
  fail_if_success
    have : liveRoot n = n % 4 := by induct_auto_periodic_guards
  exact ⟨n, rfl⟩
"""

HISTORY_SOURCE = """import ATPResearch.Search.JointInduction
import ATPResearch.Benchmark.MutualNatHistoryCases
import ATPResearch.Benchmark.MutualNatHistoryEightCases

open ATPResearch.MutualNatHistoryCases
open ATPResearch.MutualNatHistoryEightCases (turn)
open ATPResearch.ResidueTransition

def cycle : List Values := [⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨2, 0, 0⟩]

example : checkHistoryRows 3 (fun r s t a b c =>
  .and (.eq a.first r) (.and (.eq b.first s) (.eq c.first t))) cycle = true := rfl

example : checkHistoryRows 3 (fun r _ t _ _ c =>
  .eq c.first (if r == 1 then 1 else t)) cycle = false := rfl

example : checkHistoryRows 2 (fun r _ t a _ c => .and (.eq a.first r) (.eq c.first t))
  (cycle.take 2) = true := rfl

example (n : Nat) : (lagRoot n = n % 3) ∧ True := by
  constructor
  · induct_auto_periodic_history
  · trivial

example (n : Nat) : selfRoot n = n % 4 := by induct_auto_periodic_history

example (n : Nat) : (turn n = n % 8) ∧ True := by
  constructor
  · induct_auto_periodic_history_table
  · trivial

example (n : Nat) : ∃ k, k = n := by
  fail_if_success
    have : lateRoot n = n % 3 := by induct_auto_periodic_history
  fail_if_success
    have : lateRoot n = n % 3 := by induct_auto_periodic_history_table
  exact ⟨n, rfl⟩
"""

TWO_BASE_SOURCE = """import ATPResearch.Search.JointInduction
import ATPResearch.Benchmark.ExternalNatCases
import ATPResearch.Benchmark.MutualNatTwoBaseCases

open ATPResearch.ExternalNatCases (fibTwoBaseLeft)
open ATPResearch.MutualNatTwoBaseCases

example (n : Nat) : fibTwoBaseLeft n = (if n % 3 = 2 then 0 else 1) := by
  induct_auto_periodic_two_base

example (n : Nat) : (mixedRoot n = n % 3) ∧ True := by
  constructor
  · induct_auto_periodic_two_base
  · trivial

mutual
  def wellLeft : Nat → Nat
    | 0 | 1 => 1
    | n + 2 => (wellRight (n + 1) + wellRight n) % 2
  termination_by n => n

  def wellRight : Nat → Nat
    | 0 | 1 => 1
    | n + 2 => (wellLeft (n + 1) + wellLeft n) % 2
  termination_by n => n
end

example (n : Nat) : wellLeft n = (if n % 3 = 2 then 0 else 1) := by
  induct_auto_periodic_two_base

example (n : Nat) : ∃ k, k = n := by
  fail_if_success
    have : lateLeft n = (if n % 3 = 2 then 0 else 1) := by induct_auto_periodic_two_base
  exact ⟨n, rfl⟩
"""

REMAINDER_SOURCE = """import ATPResearch.Search.JointInduction
import ATPResearch.Benchmark.ExternalNatCases
import ATPResearch.Benchmark.MutualNatRemainderCases

open ATPResearch.ExternalNatCases (fibLeft)
open ATPResearch.MutualNatRemainderCases

example (n : Nat) : fibLeft n % 2 = (if n % 3 = 2 then 0 else 1) := by
  induct_auto_periodic_remainder

example (n : Nat) : (Nat.mod (rise n) 5 = (3 * (n % 5)) % 5) ∧ True := by
  constructor
  · induct_auto_periodic_remainder
  · trivial

example (n : Nat) : ∃ k, k = n := by
  fail_if_success
    have : lateRise n % 5 = (3 * (n % 5)) % 5 := by induct_auto_periodic_remainder
  fail_if_success
    have : subRoot n % 3 = (2 * (n % 3)) % 3 := by induct_auto_periodic_remainder
  exact ⟨n, rfl⟩
"""

PRODUCT_SOURCE = """import ATPResearch.Search.JointInduction
import ATPResearch.Benchmark.MutualNatProductCases
import ATPResearch.Benchmark.MutualNatRemainderCases

open ATPResearch.MutualNatProductCases
open ATPResearch.MutualNatRemainderCases (subRoot)

example (n : Nat) : (grow n % 7 = ([0, 1, 1, 2, 3] : List Nat).getD (n % 5) 0) ∧ True := by
  constructor
  · induct_auto_periodic_polynomial
  · trivial

example (n : Nat) : lagLeft n % 3 = ([0, 1, 1, 2] : List Nat).getD (n % 4) 0 := by
  induct_auto_periodic_polynomial

example (n : Nat) : ∃ k, k = n := by
  fail_if_success
    have : lateGrow n % 7 = ([0, 1, 1, 2, 3] : List Nat).getD (n % 5) 0 := by
      induct_auto_periodic_polynomial
  fail_if_success
    have : subRoot n % 3 = (2 * (n % 3)) % 3 := by induct_auto_periodic_polynomial
  exact ⟨n, rfl⟩
"""

CONDITIONAL_SOURCE = """import ATPResearch.Search.JointInduction
import ATPResearch.Benchmark.MutualNatConditionalCases

open ATPResearch.MutualNatConditionalCases

example (n : Nat) : choose n % 6 = ([2, 1, 3] : List Nat).getD (n % 3) 0 := by
  fail_if_success induct_auto_periodic_polynomial
  induct_auto_periodic_conditional

example : lateChoose 13 % 6 = 4 := by decide

example (n : Nat) : ∃ k, k = n := by
  fail_if_success
    have : lateChoose n % 6 = ([2, 1, 3] : List Nat).getD (n % 3) 0 := by
      induct_auto_periodic_conditional
  exact ⟨n, rfl⟩

mutual
  def guardedLeft : Nat → Nat
    | 0 => 0
    | 1 => 1
    | n + 2 =>
      if (n + 1) % 4 = 2 ∧ n % 4 = 1 then guardedRight n + 1
      else guardedRight (n + 1) * guardedRight n + 1

  def guardedRight : Nat → Nat
    | 0 => 0
    | 1 => 1
    | n + 2 => guardedLeft (n + 1) * guardedLeft n + 1
end

example (n : Nat) : guardedLeft n % 3 = ([0, 1, 1, 2] : List Nat).getD (n % 4) 0 := by
  induct_auto_periodic_conditional
"""

RECURSIVE_GUARD_SOURCE = """import ATPResearch.Search.JointInduction
import ATPResearch.Benchmark.MutualNatRecursiveGuardCases

open ATPResearch.MutualNatRecursiveGuardCases

example (n : Nat) : choose n % 9 = ([4, 7, 5, 8, 6] : List Nat).getD (n % 5) 0 := by
  fail_if_success induct_auto_periodic_conditional
  induct_auto_periodic_recursive_guard

example : fullValue 12 % 9 = 2 ∧ otherModulus 12 % 9 = 2 := by decide

example (n : Nat) : ∃ k, k = n := by
  fail_if_success
    have : fullValue n % 9 = ([4, 7, 5, 8, 6] : List Nat).getD (n % 5) 0 := by
      induct_auto_periodic_recursive_guard
  fail_if_success
    have : otherModulus n % 9 = ([4, 7, 5, 8, 6] : List Nat).getD (n % 5) 0 := by
      induct_auto_periodic_recursive_guard
  exact ⟨n, rfl⟩

mutual
  def guardedLeft : Nat → Nat
    | 0 => 0
    | 1 => 1
    | n + 2 =>
      if guardedRight (n + 1) % 3 = 1 ∧ guardedRight n % 3 = 1 then guardedRight n + 1
      else guardedRight (n + 1) * guardedRight n + 1

  def guardedRight : Nat → Nat
    | 0 => 0
    | 1 => 1
    | n + 2 => guardedLeft (n + 1) * guardedLeft n + 1
end

example (n : Nat) : guardedLeft n % 3 = ([0, 1, 1, 2] : List Nat).getD (n % 4) 0 := by
  induct_auto_periodic_recursive_guard
"""

LIFTED_MODULUS_SOURCE = """import ATPResearch.Search.JointInduction
import ATPResearch.Benchmark.MutualNatLiftedModulusCases

open ATPResearch.MutualNatLiftedModulusCases

example (n : Nat) : choose n % 3 = ([2, 0, 2] : List Nat).getD (n % 3) 0 := by
  fail_if_success induct_auto_periodic_recursive_guard
  induct_auto_periodic_lifted_modulus

example (n : Nat) : ∃ k, k = n := by
  fail_if_success
    have : choose n % 3 = ([2, 0, 2] : List Nat).getD (n % 3) 0 +
        (if n = 12 then 1 else 0) := by induct_auto_periodic_lifted_modulus
  exact ⟨n, rfl⟩

mutual
  def liftedLeft : Nat → Nat
    | 0 => 5
    | 1 => 0
    | n + 2 =>
      if liftedRight (n + 1) % 2 = 0 ∧ liftedRight n % 2 = 1 then liftedRight n
      else liftedRight (n + 1) * liftedRight n + liftedRight (n + 1)

  def liftedRight : Nat → Nat
    | 0 => 5
    | 1 => 0
    | n + 2 =>
      if liftedLeft (n + 1) % 2 = 0 then liftedLeft n
      else liftedLeft (n + 1) * liftedLeft n + liftedLeft (n + 1)
end

example (n : Nat) : (liftedLeft n % 3 = ([2, 0, 2] : List Nat).getD (n % 3) 0) ∧ True := by
  constructor
  · induct_auto_periodic_lifted_modulus
  · trivial

mutual
  def wideRoot : Nat → Nat
    | 0 => 5
    | n + 1 =>
      if wideRoot n % 2 = 0 then widePrevious n
      else wideRoot n * widePrevious n + wideRoot n

  def widePrevious : Nat → Nat
    | 0 => 5
    | n + 1 => wideRoot n + 6 * wideThird n

  def wideThird : Nat → Nat
    | 0 => 5
    | n + 1 => wideFourth n

  def wideFourth : Nat → Nat
    | 0 => 0
    | n + 1 => widePrevious n
end

example (n : Nat) : wideRoot n % 3 = ([2, 0, 2] : List Nat).getD (n % 3) 0 := by
  induct_auto_periodic_lifted_modulus
"""


class InductionSearchTest(unittest.TestCase):
    def test_abstraction_and_goal_handling(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "CheckInduction.lean"
            source.write_text(SOURCE, encoding="utf-8")
            run = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", str(source)],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            self.assertIn("atp_induction_work: 2 1 0 1 1 0", run.stdout)
            self.assertIn("atp_induction_work: 1 1 0 1 1 1", run.stdout)
            self.assertIn("atp_induction_work: 2 1 0 0 0 1", run.stdout)
            self.assertIn("atp_induction_work: 1 0 0 0 0 0", run.stdout)
            self.assertRegex(run.stdout, r"atp_induction_auto: 3 1 3 [1-9]\d*")
            self.assertRegex(run.stdout, r"atp_induction_auto: 3 3 3 [1-9]\d*")
            self.assertRegex(run.stdout, r"atp_induction_auto: 2 1 2 [1-9]\d*")
            self.assertEqual(run.stdout.count("atp_induction_secondary_split: 2"), 2)
            self.assertIn("atp_joint_work: 2 1", run.stdout)
            self.assertIn("atp_joint_offset_work: proposed 0 1", run.stdout)
            self.assertIn("atp_joint_offset_work: proposed 1 0", run.stdout)
            self.assertEqual(run.stdout.count("atp_joint_affine_work: proposed"), 11)
            self.assertEqual(run.stdout.count("atp_joint_relative_work: 1"), 2)
            self.assertEqual(run.stdout.count("atp_joint_relative_work: 0"), 2)
            self.assertRegex(run.stdout, r"atp_joint_probe_work: 2 2 (exact|standalone)")
            self.assertIn("atp_joint_probe_work: 1 0 exact", run.stdout)
            scored_pairs = re.findall(r"atp_joint_symbolic_work: 2 2 (exact|standalone|relative)", run.stdout)
            self.assertEqual(len(scored_pairs), 2)
            self.assertIn("atp_joint_symbolic_work: 1 0 exact", run.stdout)

    def test_affine_normalization_and_omega_fallback(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "CheckAffineNormalization.lean"
            source.write_text(NORMALIZATION_SOURCE, encoding="utf-8")
            run = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", str(source)],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            work = [tuple(map(int, counts)) for counts in re.findall(
                r"atp_joint_normalization_work: ([0-9]+) ([0-9]+)", run.stdout,
            )]
            self.assertEqual(len(work), 2)
            self.assertGreater(work[0][0], 0)
            self.assertEqual(work[0][0], work[0][1])
            self.assertGreater(work[1][0], work[1][1])

    def test_targeted_successor_and_branch_rollback(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "CheckSuccessorRewrite.lean"
            source.write_text(SUCCESSOR_SOURCE, encoding="utf-8")
            run = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", str(source)],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            routes = re.findall(r"atp_joint_successor_work: (\w+) ", run.stdout)
            self.assertEqual(routes, ["narrow", "narrow", "fallback", "fallback"])

    def test_joint_first_schedule_and_ordinary_rollback(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "CheckJointSchedule.lean"
            source.write_text(SCHEDULE_SOURCE, encoding="utf-8")
            run = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", str(source)],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            rows = re.findall(r"atp_joint_schedule_work: (\w+) ((?:\d+ ){6}\d+)", run.stdout)
            self.assertEqual([route for route, _ in rows],
                             ["joint", "ordinary_fallback", "ordinary", "ordinary", "ordinary"])
            stages = [tuple(map(int, counts.split())) for _, counts in rows]
            first, fallback, ordinary, acyclic, wrapper = stages
            self.assertEqual(first[:2], (3, 0))
            self.assertTrue(all(count > 0 for count in first[2:]))
            self.assertEqual(fallback[0], 2)
            self.assertTrue(all(count > 0 for count in fallback[1:-1]))
            self.assertEqual(fallback[-1], 0)
            for row in (ordinary, acyclic, wrapper):
                self.assertEqual(row[0], 0)
                self.assertGreater(row[1], 0)
                self.assertEqual(row[3:], (0, 0, 0, 0))
            self.assertEqual(ordinary[2], 0)
            self.assertGreater(acyclic[2], 0)
            self.assertGreater(wrapper[2], 0)

    def test_cancellation_schedule_restores_both_routes(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "CheckCancellationSchedule.lean"
            source.write_text(CANCELLATION_SOURCE, encoding="utf-8")
            run = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", str(source)],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            decisions = re.findall(r"atp_joint_cancellation_work: (\w+) (\d+)", run.stdout)
            self.assertEqual([decision for decision, _ in decisions],
                             ["cancelled", "survives", "cancelled", "survives", "unreached"])
            self.assertTrue(all(int(raw) > 0 for _, raw in decisions[:-1]))
            self.assertEqual(decisions[-1][1], "0")
            successors = re.findall(r"atp_joint_successor_work: (\w+) ", run.stdout)
            self.assertEqual(successors, ["deferred", "fallback", "fallback", "fallback", "narrow"])
            rows = re.findall(r"atp_joint_schedule_work: (\w+) ((?:\d+ ){6}\d+)", run.stdout)
            self.assertEqual([route for route, _ in rows], ["ordinary_fallback", "joint", "joint", "joint", "joint"])
            ordinary_costs = [int(counts.split()[1]) for _, counts in rows]
            self.assertGreater(ordinary_costs[0], 0)
            self.assertGreater(ordinary_costs[2], 0)
            self.assertEqual([ordinary_costs[i] for i in (1, 3, 4)], [0, 0, 0])

    def test_bounded_root_proof_and_both_fallbacks(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "CheckRootProof.lean"
            source.write_text(ROOT_PROOF_SOURCE, encoding="utf-8")
            run = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", str(source)],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            outcomes = re.findall(r"atp_joint_root_work: (\w+) (\d+)", run.stdout)
            self.assertEqual([outcome for outcome, _ in outcomes], ["closed", "miss", "miss", "unreached"])
            self.assertTrue(all(int(raw) > 0 for _, raw in outcomes[:-1]))
            self.assertEqual(outcomes[-1][1], "0")
            rows = re.findall(r"atp_joint_schedule_work: (\w+) ((?:\d+ ){6}\d+)", run.stdout)
            self.assertEqual([route for route, _ in rows], ["root", "joint", "ordinary_fallback", "joint"])
            self.assertIn("atp_joint_successor_work: deferred", run.stdout)
            self.assertIn("atp_joint_successor_work: fallback", run.stdout)
            ordinary_costs = [int(counts.split()[1]) for _, counts in rows]
            self.assertGreater(ordinary_costs[2], 0)
            self.assertEqual([ordinary_costs[i] for i in (0, 1, 3)], [0, 0, 0])

    def test_single_affine_helper_unfolding(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "CheckHelperUnfolding.lean"
            source.write_text(HELPER_SOURCE, encoding="utf-8")
            run = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", str(source)],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            self.assertEqual(re.findall(r"atp_joint_helper_work: ([01])", run.stdout),
                             ["1", "1", "0", "1", "0"])
            self.assertEqual(re.findall(r"atp_joint_root_work: (\w+) ", run.stdout),
                             ["closed", "closed", "miss", "miss", "miss"])
            self.assertEqual(re.findall(r"atp_joint_schedule_work: (\w+) ", run.stdout),
                             ["root", "root", "joint", "joint", "joint"])

    def test_checked_helper_rewrite_counts_repeated_applications(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "CheckHelperRewrite.lean"
            source.write_text(
                HELPER_SOURCE.replace("induct_auto_root_unfold", "induct_auto_root_rewrite") + SHARED_HELPER_SOURCE,
                encoding="utf-8",
            )
            run = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", str(source)],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            self.assertEqual(re.findall(r"atp_joint_helper_work: ([01])", run.stdout),
                             ["1", "1", "0", "1", "0", "1"])
            self.assertEqual(re.findall(r"atp_joint_root_work: (\w+) ", run.stdout),
                             ["closed", "closed", "miss", "miss", "miss", "miss"])
            self.assertEqual(re.findall(r"atp_joint_schedule_work: (\w+) ", run.stdout),
                             ["root", "root", "joint", "joint", "joint", "joint"])

    def test_constructor_conversion_under_root_budget(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "CheckConstructorConversion.lean"
            source.write_text(CONVERSION_SOURCE, encoding="utf-8")
            run = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", str(source)],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            self.assertEqual(re.findall(r"atp_joint_helper_work: ([01])", run.stdout),
                             ["1", "0", "1", "0", "1"])
            self.assertEqual(re.findall(r"atp_joint_root_work: (\w+) ", run.stdout),
                             ["closed", "closed", "closed", "miss", "miss"])
            self.assertEqual(re.findall(r"atp_joint_schedule_work: (\w+) ", run.stdout),
                             ["root", "root", "root", "joint", "joint"])

    def test_early_root_recovers_before_fit_and_preserves_fallbacks(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "CheckEarlyRoot.lean"
            source.write_text(EARLY_ROOT_SOURCE, encoding="utf-8")
            run = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", str(source)],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            rows = re.findall(r"atp_joint_schedule_work: (\w+) ((?:\d+ ){6}\d+)", run.stdout)
            self.assertEqual([route for route, _ in rows], ["root", "joint", "ordinary_fallback", "joint"])
            stages = [tuple(map(int, counts.split())) for _, counts in rows]
            self.assertEqual(stages[0][3:], (0, 0, 0, 0))
            self.assertGreater(stages[1][3], 0)
            self.assertGreater(stages[2][1], 0)
            self.assertEqual(re.findall(r"atp_joint_root_work: (\w+) ", run.stdout),
                             ["closed", "miss", "miss", "unreached"])
            self.assertEqual(re.findall(r"atp_joint_cancellation_work: (\w+) ", run.stdout),
                             ["cancelled", "cancelled", "cancelled", "survives"])

    def test_periodic_induction_checks_all_residues(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "CheckPeriodicInduction.lean"
            source.write_text(PERIODIC_SOURCE, encoding="utf-8")
            run = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", str(source)],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            stages = re.findall(r"atp_joint_periodic_work: (\w+) (\d+) (\d+)", run.stdout)[:4]
            self.assertEqual([(outcome, modulus) for outcome, modulus, _ in stages],
                             [("closed", "2"), ("closed", "3"), ("closed", "4"), ("unreached", "0")])
            self.assertTrue(all(0 < int(work) <= 200_000 for _, _, work in stages[:3]))

    def test_shared_transition_checker(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "CheckResidueTransition.lean"
            certificate = Path(directory) / "shared.json"
            source.write_text(
                TRANSITION_SOURCE + f"\n#atp_export sharedStates {json.dumps(str(certificate))}\n",
                encoding="utf-8",
            )
            run = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", str(source)],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            proofs = re.findall(r"atp_joint_periodic_proof: (\w+)", run.stdout)
            self.assertEqual(proofs[:6], ["table", "table", "packed", "packed", "packed", "packed"])
            self.assertRegex(run.stdout, r"atp_joint_periodic_sampling: \d+ 36 0\b")
            exported = certificate.read_text(encoding="utf-8")
            self.assertIn('"letE":', exported)
            self.assertEqual(exported.count('"name":{"str":[null,"periodicStates"]}'), 1)

    def test_periodic_equations_and_checked_guards(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "CheckPeriodicGuards.lean"
            source.write_text(GUARD_SOURCE, encoding="utf-8")
            run = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", str(source)],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            preparation = re.findall(r"atp_joint_periodic_preparation: (\w+) (\w+)", run.stdout)
            self.assertEqual(preparation, [("equations", "rewritten"), ("equations", "rewritten")])

    def test_two_row_periodic_induction(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "CheckPeriodicHistory.lean"
            source.write_text(HISTORY_SOURCE, encoding="utf-8")
            run = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", str(source)],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            routes = re.findall(r"atp_joint_periodic_proof: (\w+)", run.stdout)
            self.assertEqual(routes, ["history", "history", "history_table"])
            sampling = re.findall(r"atp_joint_periodic_sampling: \d+ (\d+) (\d+)", run.stdout)
            self.assertEqual(sampling, [("10", "0"), ("14", "0"), ("45", "0")])

    def test_registered_two_base_periodic_induction(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "CheckTwoBaseInduction.lean"
            source.write_text(TWO_BASE_SOURCE, encoding="utf-8")
            run = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", str(source)],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            routes = re.findall(r"atp_joint_periodic_proof: (\w+)", run.stdout)
            self.assertEqual(routes, ["history_table"] * 3)
            sampling = re.findall(r"atp_joint_periodic_sampling: \d+ (\d+) (\d+)", run.stdout)
            self.assertEqual(sampling, [("8", "2"), ("9", "1"), ("8", "2")])
            preparation = re.findall(r"atp_joint_periodic_preparation: (\w+) (\w+)", run.stdout)
            self.assertEqual(preparation[-1], ("equations", "rewritten"))

    def test_additive_periodic_remainders(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "CheckPeriodicRemainders.lean"
            source.write_text(REMAINDER_SOURCE, encoding="utf-8")
            run = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", str(source)],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            routes = re.findall(r"atp_joint_periodic_proof: (\w+)", run.stdout)
            self.assertEqual(routes, ["history_table", "packed"])
            sampling = re.findall(r"atp_joint_periodic_sampling: \d+ (\d+) (\d+)", run.stdout)
            self.assertEqual(sampling, [("8", "2"), ("18", "0")])

    def test_polynomial_periodic_remainders(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "CheckPolynomialRemainders.lean"
            source.write_text(PRODUCT_SOURCE, encoding="utf-8")
            run = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", str(source)],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            routes = re.findall(r"atp_joint_periodic_proof: (\w+)", run.stdout)
            self.assertEqual(routes, ["packed", "history_table"])
            sampling = re.findall(r"atp_joint_periodic_sampling: \d+ (\d+) (\d+)", run.stdout)
            self.assertEqual(sampling, [("18", "0"), ("12", "2")])

    def test_conditionals_in_periodic_remainders(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "CheckConditionalRemainders.lean"
            source.write_text(CONDITIONAL_SOURCE, encoding="utf-8")
            run = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", str(source)],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            routes = re.findall(r"atp_joint_periodic_proof: (\w+)", run.stdout)
            self.assertEqual(routes, ["packed", "history_table"])
            sampling = re.findall(r"atp_joint_periodic_sampling: \d+ (\d+) (\d+)", run.stdout)
            self.assertEqual(sampling, [("10", "0"), ("12", "2")])

    def test_recursive_guards_in_periodic_remainders(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "CheckRecursiveGuardRemainders.lean"
            source.write_text(RECURSIVE_GUARD_SOURCE, encoding="utf-8")
            run = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", str(source)],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            routes = re.findall(r"atp_joint_periodic_proof: (\w+)", run.stdout)
            self.assertEqual(routes, ["packed", "history_table"])
            sampling = re.findall(r"atp_joint_periodic_sampling: \d+ (\d+) (\d+)", run.stdout)
            self.assertEqual(sampling, [("18", "0"), ("12", "2")])

    def test_lifted_moduli_in_periodic_remainders(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "CheckLiftedModulus.lean"
            source.write_text(LIFTED_MODULUS_SOURCE, encoding="utf-8")
            run = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", str(source)],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            self.assertEqual(re.findall(r"atp_joint_periodic_lift: (\d+) (\d+)", run.stdout),
                             [("3", "6")] * 3)
            self.assertEqual(re.findall(r"atp_joint_periodic_proof: (\w+)", run.stdout),
                             ["packed", "history_table", "packed"])


if __name__ == "__main__":
    unittest.main()
