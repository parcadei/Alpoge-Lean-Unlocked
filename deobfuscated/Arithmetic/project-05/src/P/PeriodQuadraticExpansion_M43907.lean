module
public import P.CombinePolynomialThresholds_M59593
public import P.ToricDedekindCorollary_M55729

@[expose] public section

namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1

namespace combine_polynomial_thresholds

theorem period_quadratic_expansion (r A : ℕ) :
    (1 : ℝ) - 1 / ((2 * (8 * r * (A + 1)) : ℕ) : ℝ) = 1 - prime_polynomial_real_bound_1 r A / 2 := by
  unfold prime_polynomial_real_bound_1
  rw [abs_of_nonneg (Nat.cast_nonneg A)]
  push_cast
  rw [div_div, mul_comm (2 : ℝ)]

end combine_polynomial_thresholds

open combine_polynomial_thresholds in
theorem polynomial_thresholds_combined : combine_polynomial_thresholds := by
  intro Cb S hB hS f H k A hsep hr hH hk hF X
  have hL : polynomial_approximation_bound_1 (3 * f.natDegree) (1 / 4) A := w_arith.FinitePolynomialEstimates.ridout_bound_of_prime_ideal_bound (by omega) hF
  have h_loc_9582 : 8 ≤ 8 * f.natDegree * (A + 1) := by
    have := Nat.mul_le_mul hr (Nat.succ_le_succ (Nat.zero_le A))
    nlinarith
  have h_loc_3471 := hS f H k (8 * f.natDegree * (A + 1)) (Cb f.natDegree H A) hsep hr hH hk h_loc_9582
    (hB f H A hsep hr hH hL) X
  rw [period_quadratic_expansion] at h_loc_3471
  exact h_loc_3471

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
