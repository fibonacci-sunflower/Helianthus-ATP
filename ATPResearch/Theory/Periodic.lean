import ATPResearch.Search.ResidueCases

namespace ATPResearch.Theory.Periodic

/-- Tracking a remainder preserves another remainder on every Nat exactly under divisibility. -/
theorem remainderFactors_iff_dvd (divisor tracked : Nat) :
    (∀ a : Nat, (a % tracked) % divisor = a % divisor) ↔ divisor ∣ tracked := by
  constructor
  · intro factors
    exact Nat.dvd_of_mod_eq_zero (by simpa using (factors tracked).symm)
  · intro divides a
    exact Nat.mod_mod_of_dvd a divides

private theorem foldLcm_dvd_iff (requested tracked : Nat) (guards : List Nat) :
    guards.foldl Nat.lcm requested ∣ tracked ↔
      requested ∣ tracked ∧ ∀ d ∈ guards, d ∣ tracked := by
  induction guards generalizing requested with
  | nil => simp
  | cons guard guards ih =>
    rw [List.foldl_cons, ih, Nat.lcm_dvd_iff]
    simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

/-- Every modulus that preserves the requested remainder and all the guard remainders
    is a multiple of their common modulus. -/
theorem commonModulus_iff_preserves (requested tracked : Nat) (guards : List Nat) :
    guards.foldl Nat.lcm requested ∣ tracked ↔
      ∀ d ∈ requested :: guards, ∀ a : Nat, (a % tracked) % d = a % d := by
  simp only [remainderFactors_iff_dvd, List.mem_cons, forall_eq_or_imp, foldLcm_dvd_iff]

/-- For a deterministic phase-dependent recurrence, returning to the starting
    state at the same phase is equivalent to having that period from zero. -/
theorem period_iff_return {State : Type u} (state : Nat → State) (step : Nat → State → State)
    (phase shift : Nat) (divides : phase ∣ shift)
    (update : ∀ n, state (n + 1) = step (n % phase) (state n)) :
    (∀ n, state (n + shift) = state n) ↔ state shift = state 0 := by
  constructor
  · intro periodic
    simpa using periodic 0
  · intro initial n
    induction n with
    | zero => simpa using initial
    | succ n ih =>
      have samePhase : (n + shift) % phase = n % phase := by
        rw [Nat.add_mod n shift phase, Nat.mod_eq_zero_of_dvd divides, Nat.add_zero, Nat.mod_mod]
      rw [Nat.succ_add, update, update, samePhase, ih]

/-- The two-row criterion applies the one-row theorem to pairs of consecutive states. -/
theorem historyPeriod_iff_return {State : Type u} (state : Nat → State)
    (step : Nat → State → State → State) (phase shift : Nat) (divides : phase ∣ shift)
    (update : ∀ n, state (n + 2) = step (n % phase) (state n) (state (n + 1))) :
    (∀ n, state (n + shift) = state n) ↔
      state shift = state 0 ∧ state (shift + 1) = state 1 := by
  constructor
  · intro periodic
    exact ⟨by simpa using periodic 0, by simpa [Nat.one_add] using periodic 1⟩
  · rintro ⟨first, second⟩ n
    let rows := fun n => (state n, state (n + 1))
    let advance := fun phase (row : State × State) => (row.2, step phase row.1 row.2)
    have advances : ∀ n, rows (n + 1) = advance (n % phase) (rows n) := by
      intro n
      exact Prod.ext rfl (update n)
    have initial : rows shift = rows 0 := Prod.ext first second
    exact congrArg Prod.fst ((period_iff_return rows advance phase shift divides advances).2 initial n)

/-- A finite table may use a multiple of the period mentioned in the target. -/
theorem projectTable {State : Type u} {Output : Type v} (state table : Nat → State)
    (observe : State → Output) (target : Nat → Output) (phase period : Nat)
    (positive : 0 < period) (divides : phase ∣ period)
    (invariant : ∀ n, state n = table (n % period))
    (agrees : ∀ r < period, observe (table r) = target (r % phase)) (n : Nat) :
    observe (state n) = target (n % phase) := by
  rw [invariant n, agrees _ (Nat.mod_lt n positive), Nat.mod_mod_of_dvd n divides]

end ATPResearch.Theory.Periodic
