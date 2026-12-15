module

public import P.InvariantPairEstimate_M07945

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.PrimeConfiguration

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition

variable {w : com_125.FlatUltrafilterModel}

theorem two_hundred_le_scale_power {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) : (200 : ℝ) ≤ sc.T ^ (1 / 1100 : ℝ) := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := aev_102.1
  have h1 : (200 : ℝ) ^ 1100 ≤ sc.T := by
    calc (200 : ℝ) ^ 1100 ≤ (10 ^ 3) ^ 1100 := pow_le_pow_left₀ (by norm_num) (by norm_num) 1100
      _ = 10 ^ 3300 := by rw [← pow_mul]
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := hT
  have h2 : ((200 : ℝ) ^ 1100) ^ (1 / 1100 : ℝ) = 200 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  calc (200 : ℝ) = ((200 : ℝ) ^ 1100) ^ (1 / 1100 : ℝ) := h2.symm
    _ ≤ sc.T ^ (1 / 1100 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)

theorem adjacent_norm_difference_le {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {a b : ℝ} (hab : 1 / 1100 ≤ b - a) :
    200 * sc.T ^ (-b) ≤ sc.T ^ (-a) := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aev_102.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h1 : (200 : ℝ) ≤ sc.T ^ (b - a) :=
    (two_hundred_le_scale_power aev_102).trans (Real.rpow_le_rpow_of_exponent_le pol_110 hab)
  have h2 : sc.T ^ (-a) = sc.T ^ (b - a) * sc.T ^ (-b) := by
    rw [← Real.rpow_add adj_101]
    congr 1
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg adj_101.le _)

theorem neg_mul_error_bound_eq {sc : RationalUltrascale} (k : ℕ) : prime_power_residue_family_condition.neg_mul_error_bound sc k = sc.T ^ (-((1 / 3 : ℝ) ^ k)) := rfl

theorem neg_mul_error_comparison {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) :
    sc.T ^ (1 / 1000 : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 / 200 ∧ 1 / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 / 200 ∧
      prime_power_residue_family_condition.neg_mul_error_bound sc 6 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 / 200 ∧ prime_power_residue_family_condition.neg_mul_error_bound sc 1 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 / 200 ∧
      1 / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 / 200 ∧ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ≤ 1 / 8 := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aev_102.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have hinv : 1 / sc.T = sc.T ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one, one_div]
  have integral_polynomial_hypothesis_of_aux_conditions : sc.T ^ (1 / 1000 : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 5 = sc.T ^ (-(757 / 243000 : ℝ)) := by
    rw [neg_mul_error_bound_eq, ← Real.rpow_add adj_101]
    norm_num
  have eval_zero_combination_eq_sq : prime_power_residue_family_condition.neg_mul_error_bound sc 6 = sc.T ^ (-(1 / 729 : ℝ)) := by rw [neg_mul_error_bound_eq]; norm_num
  have h_loc_14860 : prime_power_residue_family_condition.neg_mul_error_bound sc 7 = sc.T ^ (-(1 / 2187 : ℝ)) := by rw [neg_mul_error_bound_eq]; norm_num
  have e1 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by rw [neg_mul_error_bound_eq]; norm_num
  have g1 := adjacent_norm_difference_le aev_102 (a := 1 / 729) (b := 757 / 243000) (by norm_num)
  have g2 := adjacent_norm_difference_le aev_102 (a := 1 / 729) (b := 1) (by norm_num)
  have lift_compatibility_of_intertwining := adjacent_norm_difference_le aev_102 (a := 1 / 2187) (b := 1 / 729) (by norm_num)
  have level_subgroup_of_matrix_and_polynomial := adjacent_norm_difference_le aev_102 (a := 1 / 2187) (b := 1 / 3) (by norm_num)
  have polynomial_bound_of_joint_filtration := adjacent_norm_difference_le aev_102 (a := 1 / 2187) (b := 1) (by norm_num)
  have determinant_bounds_of_local_subgroups := adjacent_norm_difference_le aev_102 (a := 0) (b := 1 / 729) (by norm_num)
  rw [neg_zero, Real.rpow_zero] at determinant_bounds_of_local_subgroups
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq]; linarith
  · rw [hinv, eval_zero_combination_eq_sq]; linarith
  · rw [eval_zero_combination_eq_sq, h_loc_14860]; linarith
  · rw [e1, h_loc_14860]; linarith
  · rw [hinv, h_loc_14860]; linarith
  · rw [eval_zero_combination_eq_sq]; linarith

end ExtendedRiemannHypothesis_1.complex_period_condition.PrimeConfiguration
