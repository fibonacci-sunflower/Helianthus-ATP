import ATPResearch.Benchmark.IntCongruenceCases

set_option maxHeartbeats 200000

theorem directCenter (x : Int) (a : x % 14 = 1) (b : 22 ∣ x - 2) : False := by
  compare_congruence_transport
  int_congruence_with_equalities

theorem nonlinearAlias (x y u : Int) (same : x * y = u) (a : 9 ∣ u - 2)
    (b : (x * y) % 15 = 4) : False := by
  compare_congruence_transport
  int_congruence_with_equalities

theorem equalityChain (a b c d u v : Int) (_noise : u = v)
    (ab : a = b) (cb : c = b) (cd : c = d) (first : a % 16 = 1)
    (last : 24 ∣ d - 4) : False := by
  compare_congruence_transport
  int_congruence_with_equalities

-- The search stops before the fifth equality. Substitution supplies a separate proof.
example (a b c d e f : Int) (ab : a = b) (bc : b = c) (cd : c = d)
    (de : d = e) (ef : e = f) (first : a % 18 = 2) (last : f % 24 = 3) : False := by
  compare_congruence_transport
  fail_if_success int_congruence_with_equalities
  subst b c d e f
  int_remainder_range_contradiction

example (x y u v : Int) (_noise : u = v)
    (_first : x % 14 = 1) (_last : 22 ∣ y - 2) : True := by
  compare_congruence_transport_open
  fail_if_success
    have : False := by int_congruence_with_equalities
  trivial

example (x y : Int) (_same : x = y)
    (_first : x % 10 = 3) (_last : y % 8 = 1) : True := by
  compare_congruence_transport_open
  fail_if_success
    have : False := by int_congruence_with_equalities
  trivial

example : (1 : Int) % 14 = 1 ∧ (22 : Int) ∣ 2 - 2 := by decide
example : (33 : Int) % 10 = 3 ∧ (33 : Int) % 8 = 1 := by decide

#print axioms directCenter
#print axioms nonlinearAlias
#print axioms equalityChain
