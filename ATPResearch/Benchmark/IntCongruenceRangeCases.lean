import ATPResearch.Benchmark.IntCongruenceCases

set_option maxHeartbeats 200000

theorem equalToModulus (x : Int) (h : x % 11 = 11) : False := by
  compare_remainder_ranges
  int_remainder_range_contradiction

theorem negativeResidue (x : Int) (h : -1 = x % 13) : False := by
  compare_remainder_ranges
  int_remainder_range_contradiction

theorem negativeDivisor (x : Int) (h : x % (-17) = 18) : False := by
  compare_remainder_ranges
  int_remainder_range_contradiction

theorem validRangeConflict (x : Int) (a : x % 18 = 5) (b : 6 = x % 24) : False := by
  compare_remainder_ranges
  int_remainder_range_contradiction

theorem zeroModulusConflict (x : Int) (a : x % 0 = -3) (b : x % 8 = 0) : False := by
  compare_remainder_ranges
  int_remainder_range_contradiction

example (x : Int) (_a : x % 12 = 2) (_b : 11 = x % 45) (_c : x % (-10) = 6) : True := by
  compare_remainder_ranges_open
  fail_if_success
    have : False := by int_remainder_range_contradiction
  trivial

example (x : Int) (_h : x % 0 = -3) : True := by
  compare_remainder_ranges_open
  fail_if_success
    have : False := by int_remainder_range_contradiction
  trivial

example : (146 : Int) % 12 = 2 ∧ 11 = (146 : Int) % 45 ∧ (146 : Int) % (-10) = 6 := by decide
example : (-3 : Int) % 0 = -3 := by decide

#print axioms equalToModulus
#print axioms negativeResidue
#print axioms negativeDivisor
#print axioms validRangeConflict
#print axioms zeroModulusConflict
