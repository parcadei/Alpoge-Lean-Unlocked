module
public import P.PeriodicCountError_M04600

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

private theorem prime_condition_add_factorial_sq (z n : ℕ) :
    no_small_prime_square_divisor z (n + z.factorial ^ 2) ↔ no_small_prime_square_divisor z n := by
  unfold no_small_prime_square_divisor
  refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun hpz => ?_
  have h : p ^ 2 ∣ z.factorial ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpz) 2
  rw [Nat.dvd_add_left h]

theorem real_auxiliary_estimate : real_estimate_condition_2 := by
  intro z g m
  have e : ∀ i, m + z.factorial ^ 2 + i = m + i + z.factorial ^ 2 := fun i => by ring
  simp only [prime_selection_condition_1, e, prime_condition_add_factorial_sq]

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
