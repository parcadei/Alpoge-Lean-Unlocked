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

namespace ExtendedRiemannHypothesis_1.Base.absolute_value_valuation_compatibility.RealComparison_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition ExtendedRiemannHypothesis_1.Filter

theorem ultrascale_sqrt_error_bound {sc : RationalUltrascale} (hT : modular_divisibility_data_condition_1 sc) {M Λ : ℝ} (first_period_eq : 0 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_le_3902 : 0 ≤ Λ) (hΛ : Λ ≤ sc.T ^ (1 / 100 : ℝ)) :
    rational_ultrascale_residue_scale sc / 2 * Real.sqrt M + Λ * int_to_lex_product (M * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ neg_mul_error_bound sc 9 := by
  obtain ⟨hle_123, -, -⟩ := hT
  generalize h_arg_14208 : sc.T = T at hM hΛ hle_123 ⊢
  have h_lt_382 : (16 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hle_123
  have pol_110 : (1 : ℝ) ≤ T := le_trans (by norm_num) h_lt_382
  have adj_101 : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) h_lt_382
  have hsq : Real.sqrt M ≤ T ^ (1 / 2000 : ℝ) := by
    calc Real.sqrt M ≤ Real.sqrt (T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul adj_101.le]; norm_num
  have hc : rational_ultrascale_residue_scale sc = T ^ (-(1 / 27 : ℝ)) := by
    rw [rational_ultrascale_residue_scale, neg_mul_error_bound, h_arg_14208]; norm_num
  have h_le_6118 : neg_mul_error_bound sc 9 = (T ^ ((1 / 3 : ℝ) ^ 9))⁻¹ := by
    rw [neg_mul_error_bound, h_arg_14208, Real.rpow_neg adj_101.le]
  rw [h_le_6118]
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = T ^ ((1 / 3 : ℝ) ^ 9) := ⟨_, rfl⟩
  rw [← hb]
  have analytic_polynomial_condition_of_special_linear : 0 < b := hb ▸ Real.rpow_pos_of_pos adj_101 _
  have mem_base_of_mem_dvr_localizations : rational_ultrascale_residue_scale sc / 2 * Real.sqrt M ≤ b⁻¹ / 2 := by
    rw [hc]
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 2000 : ℝ) ≤ b⁻¹ := by
      rw [← Real.rpow_add adj_101, hb, ← Real.rpow_neg adj_101.le]
      exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    calc T ^ (-(1 / 27 : ℝ)) / 2 * Real.sqrt M ≤ T ^ (-(1 / 27 : ℝ)) / 2 * T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 2000 : ℝ)) / 2 := by ring
      _ ≤ b⁻¹ / 2 := by linarith
  have h_le_4907 : 0 ≤ M * (T ^ 4)⁻¹ := by positivity
  have h_loc_22993 : T ^ (1 / 1000 : ℝ) ≤ T := by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = T := Real.rpow_one T
  have hτ : M * (T ^ 4)⁻¹ ≤ (T ^ 3)⁻¹ := by
    calc M * (T ^ 4)⁻¹ ≤ T * (T ^ 4)⁻¹ := mul_le_mul_of_nonneg_right (hM.trans h_loc_22993) (by positivity)
      _ = (T ^ 3)⁻¹ := by
        rw [show T ^ 4 = T * T ^ 3 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ adj_101.ne', one_mul]
  have h_loc_20735 : (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ (T ^ 2)⁻¹ := by
    calc (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ ((T ^ 3)⁻¹) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h_le_4907 hτ (by norm_num)
      _ = T ^ ((-3 : ℝ) * (3 / 4)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_neg adj_101.le, ← Real.rpow_mul adj_101.le]; norm_num
      _ ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = (T ^ 2)⁻¹ := by rw [Real.rpow_neg adj_101.le]; norm_cast
  have hκ : int_to_lex_product (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ 2 / T := by
    have combine_arithmetic_bounds : 3 * (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) + M * (T ^ 4)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (2 / T) ^ 2 := by
      have h2 : M * (T ^ 4)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (T ^ 3)⁻¹ * T :=
        mul_le_mul hτ h_loc_22993 (Real.rpow_nonneg adj_101.le _) (by positivity)
      have e1 : (T ^ 3)⁻¹ * T = (T ^ 2)⁻¹ := by
        rw [show T ^ 3 = T ^ 2 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ adj_101.ne', mul_one]
      have e2 : (2 / T) ^ 2 = 4 * (T ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
      rw [e2]; linarith
    rw [com_125.int_to_lex_product, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / T)]
    exact Real.sqrt_le_sqrt combine_arithmetic_bounds
  have h_loc_9432 : Λ * int_to_lex_product (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ b⁻¹ / 2 := by
    have hab : T ^ (1 / 100 : ℝ) * b ≤ T ^ (1 / 2 : ℝ) := by
      rw [hb, ← Real.rpow_add adj_101]
      exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    have hcc : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by rw [← Real.rpow_add adj_101]; norm_num
    have h_lt_978 : 4 ≤ T ^ (1 / 2 : ℝ) := by
      have finite_prime_condition_of_max_valuation_diff : (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [finite_prime_condition_of_max_valuation_diff]; exact Real.rpow_le_rpow (by norm_num) h_lt_382 (by norm_num)
    have key : 4 * (T ^ (1 / 100 : ℝ) * b) ≤ T := by
      calc 4 * (T ^ (1 / 100 : ℝ) * b) ≤ 4 * T ^ (1 / 2 : ℝ) := by linarith
        _ ≤ T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h_lt_978 (Real.rpow_nonneg adj_101.le _)
        _ = T := hcc
    have h_loc_8506 : 0 ≤ int_to_lex_product (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) := by rw [com_125.int_to_lex_product]; exact Real.sqrt_nonneg _
    have hb' : b ≠ 0 := analytic_polynomial_condition_of_special_linear.ne'
    have hT' : T ≠ 0 := adj_101.ne'
    calc Λ * int_to_lex_product (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ T ^ (1 / 100 : ℝ) * (2 / T) :=
          mul_le_mul hΛ hκ h_loc_8506 (Real.rpow_nonneg adj_101.le _)
      _ = (4 * (T ^ (1 / 100 : ℝ) * b) / T) * (b⁻¹ / 2) := by field_simp; ring
      _ ≤ 1 * (b⁻¹ / 2) := mul_le_mul_of_nonneg_right ((div_le_one adj_101).2 key) (by positivity)
      _ = b⁻¹ / 2 := one_mul _
  linarith

end ExtendedRiemannHypothesis_1.Base.absolute_value_valuation_compatibility.RealComparison_1
