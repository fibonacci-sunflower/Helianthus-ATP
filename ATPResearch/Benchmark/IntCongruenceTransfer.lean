import ATPResearch.Benchmark.IntCongruenceCases

set_option maxHeartbeats 200000

-- NPTEL Module 2, Lecture 4, page 1.
theorem lectureDivisibility (x : Int) (a : 10 ∣ x - 3) (b : 8 ∣ x - 2) : False := by
  compare_remainders
  int_remainder_contradiction

theorem lectureRemainder (x : Int) (a : x % 10 = 3) (b : x % 8 = 2) : False := by
  compare_remainders
  fail_if_success int_congruence_contradiction
  int_remainder_contradiction

-- Perturb the last residue in the compatible system on page 3.
theorem lectureTriple (x : Int) (a : x % 12 = 2) (_b : 10 ∣ x - 6) (c : 10 = x % 45) : False := by
  compare_remainders
  int_remainder_contradiction

-- Perturb the second residue of CMU exercise 3.3.46 by one.
theorem exercisePerturbed (x : Int) (a : 12 ∣ x - 3) (b : x % 20 = 14) : False := by
  compare_remainders
  int_remainder_contradiction

theorem singleOutOfRange (x : Int) (h : x % 5 = 5) : False := by
  compare_remainders
  fail_if_success int_remainder_contradiction
  omega

example : (33 : Int) % 10 = 3 ∧ (33 : Int) % 8 = 1 := by decide
example : (146 : Int) % 12 = 2 ∧ (146 : Int) % 10 = 6 ∧ (146 : Int) % 45 = 11 := by decide
example : (15 : Int) % 12 = 3 ∧ (15 : Int) % 20 = 15 := by decide

example (x : Int) (_a : x % 12 = 2) (_b : 10 ∣ x - 6) (_c : 11 = x % 45) : True := by
  fail_if_success
    have : False := by int_remainder_contradiction
  trivial

#print axioms lectureDivisibility
#print axioms lectureRemainder
#print axioms lectureTriple
#print axioms exercisePerturbed
