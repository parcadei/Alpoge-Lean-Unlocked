module
public import P.PrimeEstimateOfTableBound_M18976
public import P.ProdIdealsLePowSum_M95333

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1 w_arith.FiniteIndexFilters w_arith.FiniteIndexFilters.finite_set_condition_of_selection

namespace effective_polynomial_sieve_bound

theorem period_quadratic_expansion (k j : ℕ) :
    (k : ℝ) - 1 - 1 / (((2 * j + 1 : ℕ) : ℝ) + 1) = (k : ℝ) - 1 - 1 / ((j : ℝ) + 1) / 2 := by
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  push_cast
  field_simp
  ring

theorem natural_radical_pos_1 (m : ℕ) : 0 < naturalRadical_1 m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

end effective_polynomial_sieve_bound

open effective_polynomial_sieve_bound in
theorem effective_polynomial_sieve : effective_polynomial_sieve_bound := by
  intro hB hR c hc k hk j n hn
  set ε : ℝ := 1 / ((j : ℝ) + 1)
  have form_nonneg_of_mem : (0 : ℝ) < n := by exact_mod_cast hn
  set P := ∏ m ∈ Finset.Ioc n (n + k), m
  set x : ℝ := (n : ℝ) ^ ((k : ℝ) - 1 - ε / 2) with hx
  set C : ℝ := (c k (2 * j + 1) : ℝ) with hC
  have h_loc_1568 : x ≤ C * (naturalRadical_1 P : ℝ) := by
    have := hc k hk (2 * j + 1) n hn
    rwa [period_quadratic_expansion] at this
  have hlo_118 : (0 : ℝ) < naturalRadical_1 P := by exact_mod_cast natural_radical_pos_1 P
  have h_loc_3471 : ((∏ m ∈ Finset.Ioc n (n + k), prime_level_bound_1 m : ℕ) : ℝ) * (naturalRadical_1 P : ℝ) ^ 2 ≤
      (P : ℝ) ^ 2 := by exact_mod_cast prime_product_mul_radical_sq_le hB hR n k
  have hle_118 : (P : ℝ) ≤ ((1 + k) * n : ℝ) ^ k := by exact_mod_cast prod_ideals_le_pow_sum n k hn
  have hx0 : 0 ≤ x := by positivity
  have hP2 : (P : ℝ) ^ 2 ≤ (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * x ^ 2 := by
    calc (P : ℝ) ^ 2 ≤ (((1 + k) * n : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) hle_118 2
      _ = (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) := by
        rw [← pow_mul, mul_pow, mul_comm k 2]
      _ = (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * x ^ 2 := by
        rw [← rpow_cancel_epsilon (n : ℝ) form_nonneg_of_mem k ε, ← hx]
        ring
  have hcx : x ^ 2 ≤ (C * (naturalRadical_1 P : ℝ)) ^ 2 := pow_le_pow_left₀ hx0 h_loc_1568 2
  have hfin : ((∏ m ∈ Finset.Ioc n (n + k), prime_level_bound_1 m : ℕ) : ℝ) * (naturalRadical_1 P : ℝ) ^ 2 ≤
      ((indexed_growth_bound c k j : ℕ) : ℝ) * (n : ℝ) ^ (2 + ε) * (naturalRadical_1 P : ℝ) ^ 2 := by
    refine h_loc_3471.trans (hP2.trans ?_)
    have : ((indexed_growth_bound c k j : ℕ) : ℝ) = C ^ 2 * (k + 1 : ℝ) ^ (2 * k) := by
      simp [indexed_growth_bound, hC]
    rw [this]
    calc (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * x ^ 2
        ≤ (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * (C * (naturalRadical_1 P : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hcx (by positivity)
      _ = C ^ 2 * (k + 1 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * (naturalRadical_1 P : ℝ) ^ 2 := by ring
  have := le_of_mul_le_mul_right hfin (pow_pos hlo_118 2)
  simpa using this

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
