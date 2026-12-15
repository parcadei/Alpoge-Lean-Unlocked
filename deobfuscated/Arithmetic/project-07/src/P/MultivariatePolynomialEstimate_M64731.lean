module
public import P.RestrictionEstimateOfLocalBounds_M01098

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.subspace_bound_condition

theorem multivariate_polynomial_estimate_15 : polynomial_relation_condition_19 := by
  intro K K' hle hK n m hm r hr S hS hdiff
  have h_loc_7890 : 0 ≤ (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := by positivity
  have hcast : (K n : ℝ) ≤ (K' n : ℝ) := by exact_mod_cast hle n
  calc (S.card : ℝ)
      ≤ (K n : ℝ) * (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := hK n m hm r hr S hS hdiff
    _ ≤ (K' n : ℝ) * (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hcast h_loc_7890

end w_arith.PolynomialMeasure_10.subspace_bound_condition
