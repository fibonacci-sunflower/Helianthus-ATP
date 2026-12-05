namespace ATPResearch.ExternalNatCases

-- MIT 18.404, Recitation 1, exercise 3. Each function accepts from one state.
mutual
  def mitThree0 : Nat → Nat
    | 0 => 1
    | n + 1 => mitThree1 n
  def mitThree1 : Nat → Nat
    | 0 => 0
    | n + 1 => mitThree2 n
  def mitThree2 : Nat → Nat
    | 0 => 0
    | n + 1 => mitThree0 n
end

-- The same published construction at five states tests the component bound.
mutual
  def mitFive0 : Nat → Nat
    | 0 => 1
    | n + 1 => mitFive1 n
  def mitFive1 : Nat → Nat
    | 0 => 0
    | n + 1 => mitFive2 n
  def mitFive2 : Nat → Nat
    | 0 => 0
    | n + 1 => mitFive3 n
  def mitFive3 : Nat → Nat
    | 0 => 0
    | n + 1 => mitFive4 n
  def mitFive4 : Nat → Nat
    | 0 => 0
    | n + 1 => mitFive0 n
end

-- Wehar, DFA Intersection Problems, slide 14. Start states 0 and 1 precede the cycle.
mutual
  def wehar2 : Nat → Nat
    | 0 => 0
    | n + 1 => wehar3 n
  def wehar3 : Nat → Nat
    | 0 => 1
    | n + 1 => wehar4 n
  def wehar4 : Nat → Nat
    | 0 => 1
    | n + 1 => wehar5 n
  def wehar5 : Nat → Nat
    | 0 => 0
    | n + 1 => wehar2 n
end

def wehar1 : Nat → Nat
  | 0 => 1
  | n + 1 => wehar2 n

def wehar0 : Nat → Nat
  | 0 => 0
  | n + 1 => wehar1 n

-- Deshpande and Edwards, Figure 2. Keep the two seeds from that figure.
mutual
  def fibLeft : Nat → Nat
    | 0 | 1 => 1
    | n + 2 => fibRight (n + 1) + fibRight n
  def fibRight : Nat → Nat
    | 0 | 1 => 1
    | n + 2 => fibLeft (n + 1) + fibLeft n
end

-- Two equivalent encodings of the same residue-valued recurrence.
mutual
  def fibTwoBaseLeft : Nat → Nat
    | 0 | 1 => 1
    | n + 2 => (fibTwoBaseRight (n + 1) + fibTwoBaseRight n) % 2
  def fibTwoBaseRight : Nat → Nat
    | 0 | 1 => 1
    | n + 2 => (fibTwoBaseLeft (n + 1) + fibTwoBaseLeft n) % 2
end

mutual
  def fibModTwoLeft : Nat → Nat
    | 0 => 1
    | n + 1 => if n = 0 then 1 else (fibModTwoRight n + fibModTwoRight (n - 1)) % 2
  termination_by n => n
  decreasing_by all_goals omega
  def fibModTwoRight : Nat → Nat
    | 0 => 1
    | n + 1 => if n = 0 then 1 else (fibModTwoLeft n + fibModTwoLeft (n - 1)) % 2
  termination_by n => n
  decreasing_by all_goals omega
end

mutual
  def fibModThreeLeft : Nat → Nat
    | 0 => 1
    | n + 1 => if n = 0 then 1 else (fibModThreeRight n + fibModThreeRight (n - 1)) % 3
  termination_by n => n
  decreasing_by all_goals omega
  def fibModThreeRight : Nat → Nat
    | 0 => 1
    | n + 1 => if n = 0 then 1 else (fibModThreeLeft n + fibModThreeLeft (n - 1)) % 3
  termination_by n => n
  decreasing_by all_goals omega
end

-- Software Foundations, Basics. Retain the Boolean result and skipped predecessor.
def sfEven : Nat → Bool
  | 0 => true
  | 1 => false
  | n + 2 => sfEven n

end ATPResearch.ExternalNatCases
