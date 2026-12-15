module
public import P.PrimrecPow_M49794
public import P.PolynomialFiniteSumCriterion_M37725
public import P.AbsEvalLeOfCoeffBound_M52886
public import P.RealPolynomialPrimeEstimate_M86062
public import P.NaturalResidueBound_M33265
public import P.PrimeResiduePolynomialBound_M85958

@[expose] public section

namespace Corollaries_1.PrimeExponentialSum

open AbcStatement_1

private theorem one_le_of_natural_inequality {ε : ℝ} {K : ℕ} (hK : NaturalInequalityAt_1 ε K) : (1 : ℝ) ≤ K := by
  rcases Nat.eq_zero_or_pos K with rfl | h
  · have := hK 1 1 2 one_pos one_pos (by simp) rfl
    norm_num at this
  · exact_mod_cast h

theorem prime_finset_bound_of_natural_inequality {K : ℕ} (hK : NaturalInequalityAt_1 (1 / (((23 : ℕ) : ℝ) + 1)) K) :
    prime_polynomial_constant_spec (84 + 24 * Nat.log 2 K) :=
  natural_residue_bound K
    (prime_estimate_of_natural_inequality (by positivity) (one_le_of_natural_inequality hK) hK)

theorem polynomial_bound_of_natural_inequality (hG : polynomial_sieve_condition_1) {e K : ℕ}
    (hK : NaturalInequalityAt_1 (1 / (((2 * e + 3 : ℕ) : ℝ) + 1)) K) :
    degree_prime_bound_spec (e + 2) (prime_bound_by_degree_and_size K (e + 2)) :=
  real_polynomial_prime_estimate_1 hG polynomial_finite_sum_criterion polynomial_finite_product_criterion e K
    (natural_bound_of_inequality (by positivity) hK)

theorem prime_bound_of_natural_inequality_2 (hτ : polynomial_density_condition_1) {K : ℕ}
    (hK : NaturalInequalityAt_1 (1 / (((1 : ℕ) : ℝ) + 1)) K) : prime_threshold_spec (prime_stage_bound K) :=
  prime_residue_polynomial_bound hτ K (polynomial_bound_of_natural_inequality_2 (by positivity) hK)

theorem natural_estimate_of_reciprocal_inequalities (hG : polynomial_sieve_condition_1) (h_loc_6384 : uniform_prime_polynomial_condition)
    (hτ : polynomial_density_condition_1) {K : ℕ → ℕ} (hK : ∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) :
    polynomial_prime_bound_condition_1 K :=
  nat_bound_of_natural_inequalities hG polynomial_finite_sum_criterion polynomial_finite_product_criterion
    real_polynomial_prime_estimate_1 natural_residue_bound h_loc_6384 hτ
    prime_residue_polynomial_bound hK

end Corollaries_1.PrimeExponentialSum
