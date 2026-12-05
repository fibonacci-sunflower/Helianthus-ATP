import Init.Data.List.Basic

namespace ATPResearch.EquationalAccumulatorCases

-- The direct recursive form of the left fold in The Haskell School of Music's slowConcat.
def concatAcc : List (List α) → List α → List α
  | [], acc => acc
  | chunk :: rest, acc => concatAcc rest (acc ++ chunk)

end ATPResearch.EquationalAccumulatorCases
