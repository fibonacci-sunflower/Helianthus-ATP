import Aesop

namespace ATPResearch

-- Import the same environment used by the benchmark runner and exercise both baselines.
example (p : Prop) (h : p) : p ∨ False := by aesop

example (n : Nat) : n < n + 2 := by omega

end ATPResearch
