module

public import P.EqZeroOfGridVanishing_M91130
public import P.AdmissibleScaleOfSmallParameters_M09247
public import P.ExistsIntegralAdjointSeparator_M34069
public import P.HeightLeRadiusAddError_M43701
public import P.SeparatedScaleBounds_M23067
public import P.AnalyticMatrixBoundsMono_M00916
public import P.CombineResidueCoordinatesBijective_M11926
public import P.InverseScaleErrorBounds_M05341
public import P.IndexedModulusApproximationBound_M10658
public import P.MeasureValLtLe_M34013

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.absolute_value_valuation_compatibility.NonnegativeReal

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition ExtendedRiemannHypothesis_1.Filter

theorem combined_modular_error_bound {sc : RationalUltrascale} (hT : modular_divisibility_data_condition_1 sc) {M Λ : ℝ} (first_period_eq : 0 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_le_3902 : 0 ≤ Λ) (hΛ : Λ ≤ sc.T ^ (1 / 100 : ℝ)) :
    Λ * int_to_lex_product ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) + neg_mul_error_bound sc 3 + 2 * (neg_mul_error_bound sc 2 * Real.sqrt M) ≤ neg_mul_error_bound sc 9 := by
  obtain ⟨hle_123, -, -⟩ := hT
  have e2 : neg_mul_error_bound sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by rw [ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.neg_mul_error_bound]; norm_num
  have spe_100 : neg_mul_error_bound sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by rw [ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.neg_mul_error_bound]; norm_num
  have field_condition_of_matrix_valuation : neg_mul_error_bound sc 9 = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := rfl
  rw [e2, spe_100, field_condition_of_matrix_valuation]
  generalize h_arg_14208 : sc.T = T at hM hΛ hle_123 ⊢
  have h_lt_382 : (16 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hle_123
  have pol_110 : (1 : ℝ) ≤ T := le_trans (by norm_num) h_lt_382
  have adj_101 : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) h_lt_382
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T ^ (-(1 / 27 : ℝ)) := ⟨_, rfl⟩
  rw [← hu]
  have h5 : (5 : ℝ) ≤ T ^ (1 / 54 : ℝ) := by
    have hp : (5 : ℝ) ^ 54 ≤ T :=
      calc (5 : ℝ) ^ 54 ≤ 10 ^ 54 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ T := hle_123
    have integral_polynomial_hypothesis_of_aux_conditions : (5 : ℝ) = ((5 : ℝ) ^ 54) ^ (1 / 54 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (5 : ℝ) = ((5 : ℝ) ^ 54) ^ (1 / 54 : ℝ) := integral_polynomial_hypothesis_of_aux_conditions
      _ ≤ T ^ (1 / 54 : ℝ) := Real.rpow_le_rpow (by positivity) hp (by norm_num)
  have h4 : 5 * u ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by
    have hs : u = T ^ (-(1 / 54 : ℝ)) * T ^ (-(1 / 54 : ℝ)) := by
      rw [hu, ← Real.rpow_add adj_101]; norm_num
    have hpos : 0 < T ^ (1 / 54 : ℝ) := Real.rpow_pos_of_pos adj_101 _
    have hs1 : 5 * T ^ (-(1 / 54 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg adj_101.le, ← div_eq_mul_inv, div_le_one hpos]; exact h5
    have det_eq_weight_two_minor : T ^ (-(1 / 54 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) :=
      Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    have hnn : 0 ≤ T ^ (-(1 / 54 : ℝ)) := Real.rpow_nonneg adj_101.le _
    calc 5 * u = (5 * T ^ (-(1 / 54 : ℝ))) * T ^ (-(1 / 54 : ℝ)) := by rw [hs]; ring
      _ ≤ 1 * T ^ (-(1 / 54 : ℝ)) := mul_le_mul_of_nonneg_right hs1 hnn
      _ ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by rw [one_mul]; exact det_eq_weight_two_minor
  have hsq : Real.sqrt M ≤ T ^ (1 / 2000 : ℝ) := by
    calc Real.sqrt M ≤ Real.sqrt (T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul adj_101.le]; norm_num
  have double_block_equiv_1 : 2 * (T ^ (-(1 / 9 : ℝ)) * Real.sqrt M) ≤ 2 * u := by
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : T ^ (-(1 / 9 : ℝ)) * T ^ (1 / 2000 : ℝ) ≤ u := by
      rw [hu, ← Real.rpow_add adj_101]
      exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    have := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg adj_101.le (-(1 / 9 : ℝ)))
    linarith
  have h_loc_22993 : T ^ (1 / 1000 : ℝ) ≤ T := by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = T := Real.rpow_one T
  have h_le_4907 : 0 ≤ (T ^ 9)⁻¹ := by positivity
  have hτ : (T ^ 9)⁻¹ ≤ (T ^ 3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by norm_num))
  have h_loc_20735 : ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) ≤ (T ^ 2)⁻¹ := by
    calc ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) ≤ ((T ^ 3)⁻¹) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h_le_4907 hτ (by norm_num)
      _ = T ^ ((-3 : ℝ) * (3 / 4)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_neg adj_101.le, ← Real.rpow_mul adj_101.le]; norm_num
      _ ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = (T ^ 2)⁻¹ := by rw [Real.rpow_neg adj_101.le]; norm_cast
  have hκ : int_to_lex_product ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ 2 / T := by
    have combine_arithmetic_bounds : 3 * ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) + (T ^ 9)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (2 / T) ^ 2 := by
      have h2 : (T ^ 9)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (T ^ 3)⁻¹ * T :=
        mul_le_mul hτ h_loc_22993 (Real.rpow_nonneg adj_101.le _) (by positivity)
      have e1 : (T ^ 3)⁻¹ * T = (T ^ 2)⁻¹ := by
        rw [show T ^ 3 = T ^ 2 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ adj_101.ne', mul_one]
      have h_loc_9570 : (2 / T) ^ 2 = 4 * (T ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
      rw [h_loc_9570]; linarith
    rw [com_125.int_to_lex_product, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / T)]
    exact Real.sqrt_le_sqrt combine_arithmetic_bounds
  have h_loc_9432 : Λ * int_to_lex_product ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ 2 * u := by
    have h_loc_8506 : 0 ≤ int_to_lex_product ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) := by
      rw [com_125.int_to_lex_product]; exact Real.sqrt_nonneg _
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : T ^ (1 / 100 : ℝ) * T⁻¹ ≤ u := by
      rw [hu, ← Real.rpow_neg_one, ← Real.rpow_add adj_101]
      exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    calc Λ * int_to_lex_product ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ T ^ (1 / 100 : ℝ) * (2 / T) :=
          mul_le_mul hΛ hκ h_loc_8506 (Real.rpow_nonneg adj_101.le _)
      _ = 2 * (T ^ (1 / 100 : ℝ) * T⁻¹) := by ring
      _ ≤ 2 * u := by linarith
  linarith

end ExtendedRiemannHypothesis_1.Base.absolute_value_valuation_compatibility.NonnegativeReal
