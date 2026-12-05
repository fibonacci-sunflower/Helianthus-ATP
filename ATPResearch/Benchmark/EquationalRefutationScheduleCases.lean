import ATPResearch.Benchmark.EquationalNatAccumulatorCases

namespace ATPResearch.EquationalRefutationScheduleCases

def sumWithoutTwos : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = 2 then 0 else x) + sumWithoutTwos xs

end ATPResearch.EquationalRefutationScheduleCases
