module
public import P.CeilingBoundOfFiniteIndex_M13287

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.subspace_bound_condition

theorem finite_set_index_bound : finite_family_condition_19 := by
  intro m₀ h_arg_6775 n m hm r hr S hS hdiff
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hbound := h_arg_6775 (1 / ((n : ℝ) + 1)) hε m hm r hr S hS hdiff
  have h_loc_7890 : 0 ≤ (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := by positivity
  have hceil : approximation_scale m₀ (1 / ((n : ℝ) + 1)) ≤ (⌈approximation_scale m₀ (1 / ((n : ℝ) + 1))⌉₊ : ℝ) := Nat.le_ceil _
  calc (S.card : ℝ)
      ≤ approximation_scale m₀ (1 / ((n : ℝ) + 1)) * (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := hbound
    _ ≤ (⌈approximation_scale m₀ (1 / ((n : ℝ) + 1))⌉₊ : ℝ) * (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hceil h_loc_7890

end w_arith.PolynomialMeasure_10.subspace_bound_condition
