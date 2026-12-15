module
public import P.PowerfulPartMulRadicalSqBound_M81656

public section

namespace w_arith.FiniteIndexFilters

open AbcStatement_1

namespace powerful_part_mul_radical_sq_bound

private theorem squareful_factor_mul_sq_le (p e : ℕ) (he : 1 ≤ e) :
    (if 2 ≤ e then p ^ e else 1) * p ^ 2 ≤ (p ^ e) ^ 2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · split_ifs <;> simp [Nat.zero_pow (by omega : 0 < e)]
  split_ifs with h2
  · rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right hp (by omega)
  · obtain rfl : e = 1 := by omega
    simp

private theorem squareful_part_eq_prod (m : ℕ) :
    prime_level_bound_1 m = ∏ p ∈ m.primeFactors,
      (if 2 ≤ m.factorization p then p ^ m.factorization p else 1) := by
  rw [prime_level_bound_1, Finset.prod_filter]

end powerful_part_mul_radical_sq_bound

open powerful_part_mul_radical_sq_bound in
theorem finite_prime_set_condition_3 : powerful_part_mul_radical_sq_bound := by
  intro m hm
  have height_bound_prod : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
    Nat.prod_factorization_pow_eq_self hm.ne'
  calc prime_level_bound_1 m * naturalRadical_1 m ^ 2
      = ∏ p ∈ m.primeFactors,
          (if 2 ≤ m.factorization p then p ^ m.factorization p else 1) * p ^ 2 := by
        rw [squareful_part_eq_prod, naturalRadical_1, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    _ ≤ ∏ p ∈ m.primeFactors, (p ^ m.factorization p) ^ 2 := by
        refine Finset.prod_le_prod fun p hp => squareful_factor_mul_sq_le p _ ?_
        exact (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hm.ne'
          (Nat.dvd_of_mem_primeFactors hp))
    _ = m ^ 2 := by rw [Finset.prod_pow, height_bound_prod]

end w_arith.FiniteIndexFilters
