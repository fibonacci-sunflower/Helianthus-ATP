import ATPResearch.Search.SiblingReuse
import Lean.Elab.Tactic.Omega

open Lean Elab Tactic in
elab "measure_reduction" name:ident " => " solver:tacticSeq : tactic => do
  let start ← IO.getNumHeartbeats
  evalTactic solver
  logInfo m!"reduction {name.getId}: {(← IO.getNumHeartbeats) - start}"

set_option maxHeartbeats 200000

theorem deMorganIndependent : ∀ (a b : Bool), !(a && b) = (!a || !b) := by
  intro a b
  cases a <;> cases b
  measure_reduction deMorganIndependent =>
    all_goals
      decide

theorem deMorganExact : ∀ (a b : Bool), !(a && b) = (!a || !b) := by
  intro a b
  cases a <;> cases b
  measure_reduction deMorganExact =>
    reuse_siblings =>
      decide

theorem deMorganReduced : ∀ (a b : Bool), !(a && b) = (!a || !b) := by
  intro a b
  cases a <;> cases b
  measure_reduction deMorganReduced =>
    reuse_siblings_reduced =>
      decide

#print axioms deMorganIndependent
#print axioms deMorganExact
#print axioms deMorganReduced

theorem boolDistribIndependent : ∀ (a b c : Bool), (a && (b || c)) = ((a && b) || (a && c)) := by
  intro a b c
  cases a <;> cases b <;> cases c
  measure_reduction boolDistribIndependent =>
    all_goals
      decide

theorem boolDistribExact : ∀ (a b c : Bool), (a && (b || c)) = ((a && b) || (a && c)) := by
  intro a b c
  cases a <;> cases b <;> cases c
  measure_reduction boolDistribExact =>
    reuse_siblings =>
      decide

theorem boolDistribReduced : ∀ (a b c : Bool), (a && (b || c)) = ((a && b) || (a && c)) := by
  intro a b c
  cases a <;> cases b <;> cases c
  measure_reduction boolDistribReduced =>
    reuse_siblings_reduced =>
      decide

#print axioms boolDistribIndependent
#print axioms boolDistribExact
#print axioms boolDistribReduced

theorem isEmptyMapIndependent : ∀ (xs : List Nat) (f : Nat → Nat), (xs.map f).isEmpty = xs.isEmpty := by
  intro xs f
  cases xs
  measure_reduction isEmptyMapIndependent =>
    all_goals
      rfl

theorem isEmptyMapExact : ∀ (xs : List Nat) (f : Nat → Nat), (xs.map f).isEmpty = xs.isEmpty := by
  intro xs f
  cases xs
  measure_reduction isEmptyMapExact =>
    reuse_siblings =>
      rfl

theorem isEmptyMapReduced : ∀ (xs : List Nat) (f : Nat → Nat), (xs.map f).isEmpty = xs.isEmpty := by
  intro xs f
  cases xs
  measure_reduction isEmptyMapReduced =>
    reuse_siblings_reduced =>
      rfl

#print axioms isEmptyMapIndependent
#print axioms isEmptyMapExact
#print axioms isEmptyMapReduced

theorem isEmptyReplicateIndependent : ∀ (n a : Nat), (List.replicate n a).isEmpty = decide (n = 0) := by
  intro n a
  induction n
  measure_reduction isEmptyReplicateIndependent =>
    all_goals
      rfl

theorem isEmptyReplicateExact : ∀ (n a : Nat), (List.replicate n a).isEmpty = decide (n = 0) := by
  intro n a
  induction n
  measure_reduction isEmptyReplicateExact =>
    reuse_siblings =>
      rfl

theorem isEmptyReplicateReduced : ∀ (n a : Nat), (List.replicate n a).isEmpty = decide (n = 0) := by
  intro n a
  induction n
  measure_reduction isEmptyReplicateReduced =>
    reuse_siblings_reduced =>
      rfl

#print axioms isEmptyReplicateIndependent
#print axioms isEmptyReplicateExact
#print axioms isEmptyReplicateReduced

set_option linter.unusedSimpArgs false in
theorem lengthAppendIndependent : ∀ (xs ys : List Nat), (xs ++ ys).length = xs.length + ys.length := by
  intro xs ys
  induction xs <;> cases ys
  measure_reduction lengthAppendIndependent =>
    all_goals
      simp only [List.nil_append, List.cons_append, List.length_nil, List.length_cons, *] <;> omega

set_option linter.unusedSimpArgs false in
theorem lengthAppendExact : ∀ (xs ys : List Nat), (xs ++ ys).length = xs.length + ys.length := by
  intro xs ys
  induction xs <;> cases ys
  measure_reduction lengthAppendExact =>
    reuse_siblings =>
      simp only [List.nil_append, List.cons_append, List.length_nil, List.length_cons, *] <;> omega

set_option linter.unusedSimpArgs false in
theorem lengthAppendReduced : ∀ (xs ys : List Nat), (xs ++ ys).length = xs.length + ys.length := by
  intro xs ys
  induction xs <;> cases ys
  measure_reduction lengthAppendReduced =>
    reuse_siblings_reduced =>
      simp only [List.nil_append, List.cons_append, List.length_nil, List.length_cons, *] <;> omega

#print axioms lengthAppendIndependent
#print axioms lengthAppendExact
#print axioms lengthAppendReduced

-- Both targets reduce to false = true. Only the first premise proves it.
example : True := by
  fail_if_success
    have : (false = true → (!true) = true) ∧ (true = true → false = true) := by
      constructor <;> intro h
      reuse_siblings_reduced => exact h
  trivial

-- Reflexivity closes these ground equality branches by kernel reduction.

theorem deMorganRflIndependent : ∀ (a b : Bool), !(a && b) = (!a || !b) := by
  intro a b
  cases a <;> cases b
  measure_reduction deMorganRflIndependent =>
    all_goals
      rfl

theorem deMorganRflExact : ∀ (a b : Bool), !(a && b) = (!a || !b) := by
  intro a b
  cases a <;> cases b
  measure_reduction deMorganRflExact =>
    reuse_siblings =>
      rfl

theorem deMorganRflReduced : ∀ (a b : Bool), !(a && b) = (!a || !b) := by
  intro a b
  cases a <;> cases b
  measure_reduction deMorganRflReduced =>
    reuse_siblings_reduced =>
      rfl

#print axioms deMorganRflIndependent
#print axioms deMorganRflExact
#print axioms deMorganRflReduced

theorem boolDistribRflIndependent : ∀ (a b c : Bool), (a && (b || c)) = ((a && b) || (a && c)) := by
  intro a b c
  cases a <;> cases b <;> cases c
  measure_reduction boolDistribRflIndependent =>
    all_goals
      rfl

theorem boolDistribRflExact : ∀ (a b c : Bool), (a && (b || c)) = ((a && b) || (a && c)) := by
  intro a b c
  cases a <;> cases b <;> cases c
  measure_reduction boolDistribRflExact =>
    reuse_siblings =>
      rfl

theorem boolDistribRflReduced : ∀ (a b c : Bool), (a && (b || c)) = ((a && b) || (a && c)) := by
  intro a b c
  cases a <;> cases b <;> cases c
  measure_reduction boolDistribRflReduced =>
    reuse_siblings_reduced =>
      rfl

#print axioms boolDistribRflIndependent
#print axioms boolDistribRflExact
#print axioms boolDistribRflReduced
