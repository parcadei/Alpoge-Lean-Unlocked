module

public import P.SeparatedScaleBounds_M23067

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.NonnegativeRealBounds_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

theorem projection_weight_bound {Θ BoundedProjectionData m κ height_one_prime_weight h_arg_10909 : ℝ} (hΘ : 100 ≤ Θ) (hCs : 0 ≤ BoundedProjectionData) (h_loc_1322 : BoundedProjectionData + 2 ≤ Θ) (hm1 : 1 ≤ m)
    (h_loc_10017 : m ≤ Θ) (h_le_1469 : 1 ≤ κ) (h_loc_6687 : κ ≤ Θ) (h_ne_zero_58 : 0 ≤ height_one_prime_weight) (h_ne_zero_180 : height_one_prime_weight ≤ Θ) (hlo_200 : 0 ≤ h_arg_10909)
    (hl : h_arg_10909 ≤ Θ ^ 2) : κ * (m + 1) * (height_one_prime_weight + (BoundedProjectionData + 2) * m + (BoundedProjectionData + 2) * h_arg_10909) + 1 ≤ (Θ ^ 3) ^ 2 := by
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_loc_2407 : 0 ≤ height_one_prime_weight + (BoundedProjectionData + 2) * m + (BoundedProjectionData + 2) * h_arg_10909 := by positivity
  have h1 : (BoundedProjectionData + 2) * m ≤ Θ * Θ := mul_le_mul h_loc_1322 h_loc_10017 (by linarith) (by linarith)
  have h2 : (BoundedProjectionData + 2) * h_arg_10909 ≤ Θ * Θ ^ 2 := mul_le_mul h_loc_1322 hl hlo_200 (by linarith)
  have h3 : Θ ≤ Θ ^ 3 := le_self_pow₀ h_le_5806 (by norm_num)
  have e1 : Θ * Θ ^ 2 = Θ ^ 3 := by ring
  have h4 : Θ * Θ ≤ Θ ^ 3 := by nlinarith
  have combine_arithmetic_bounds : height_one_prime_weight + (BoundedProjectionData + 2) * m + (BoundedProjectionData + 2) * h_arg_10909 ≤ 3 * Θ ^ 3 := by linarith
  have h5 : κ * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul h_loc_6687 (by linarith) (by linarith) (by linarith)
  have abv_100 : κ * (m + 1) * (height_one_prime_weight + (BoundedProjectionData + 2) * m + (BoundedProjectionData + 2) * h_arg_10909) ≤ Θ * (2 * Θ) * (3 * Θ ^ 3) :=
    mul_le_mul h5 combine_arithmetic_bounds h_loc_2407 (by positivity)
  have h7 : (1 : ℝ) ≤ Θ ^ 5 := one_le_pow₀ h_le_5806
  have h_loc_9582 : 100 * Θ ^ 5 ≤ Θ * Θ ^ 5 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have e2 : Θ * (2 * Θ) * (3 * Θ ^ 3) = 6 * Θ ^ 5 := by ring
  have spe_100 : (Θ ^ 3) ^ 2 = Θ * Θ ^ 5 := by ring
  linarith

theorem log_terms_le_fractional_powers {T h : ℝ} (hT : 10 ^ 10 ≤ T) (h_loc_2794 : T ≤ h) (hw : ∃ ω : indexed_polynomial_family_parameter_condition, (h * T) ^ 1260 ≤ ω.Λ) :
    SeparatedScaleBounds ((h * T) ^ 9) (T ^ 2) T⁻¹ := by
  have pol_110 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have adj_101 : (0 : ℝ) < T := by linarith
  have h_le_3732 : (1 : ℝ) ≤ h := by linarith
  have h_loc_16353 : T * T ≤ h * T := mul_le_mul_of_nonneg_right h_loc_2794 adj_101.le
  have h_loc_10516 : T ≤ T * T := le_mul_of_one_le_left adj_101.le pol_110
  have h_loc_7722 : (1 : ℝ) ≤ h * T := by linarith
  have polynomial_relation_iff : (10 : ℝ) ^ 10 ≤ T ^ 2 := by rw [sq]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : h * T ≤ (h * T) ^ 9 := le_self_pow₀ h_loc_7722 (by norm_num)
    linarith
  · linarith
  · have h1 : T ^ 2 ≤ (h * T) ^ 2 := pow_le_pow_left₀ (by positivity) (le_trans h_loc_10516 h_loc_16353) 2
    have h2 : (h * T) ^ 2 ≤ (h * T) ^ 9 := pow_le_pow_right₀ h_loc_7722 (by norm_num)
    linarith
  · have h1 : (T ^ 2) ^ 8 ≤ (T * T) ^ 9 := by
      have e1 : (T ^ 2) ^ 8 = T ^ 16 := by ring
      have e2 : (T * T) ^ 9 = T ^ 18 := by ring
      rw [e1, e2]; exact pow_le_pow_right₀ pol_110 (by norm_num)
    have h2 : (T * T) ^ 9 ≤ (h * T) ^ 9 := pow_le_pow_left₀ (by positivity) h_loc_16353 9
    linarith
  · rw [one_div]; exact inv_anti₀ adj_101 (by rw [sq]; exact h_loc_10516)
  · exact inv_le_one_of_one_le₀ pol_110
  · obtain ⟨ω, hω⟩ := hw
    exact ⟨ω, by rw [← pow_mul]; exact hω⟩

theorem scale_product_power_bound {T h : ℝ} (hT : 10 ^ 10 ≤ T) (h_loc_2794 : T ≤ h) : 10 * (h * T ^ 16) ≤ (h * T) ^ 9 / 10 ^ 9 := by
  have pol_110 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have h_loc_9582 : T ^ 8 ≤ h ^ 8 := pow_le_pow_left₀ (by linarith) h_loc_2794 8
  have h0 : 0 ≤ h * T ^ 16 := mul_nonneg (by linarith) (by positivity)
  have hA : h * T ^ 17 ≤ (h * T) ^ 9 := by
    have e1 : (h * T) ^ 9 = h * h ^ 8 * T ^ 9 := by ring
    have e2 : h * T ^ 17 = h * T ^ 8 * T ^ 9 := by ring
    rw [e1, e2]
    have log_height_linear_family : 0 ≤ h := by linarith
    have := mul_le_mul_of_nonneg_left h_loc_9582 log_height_linear_family
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have e : h * T ^ 17 = (h * T ^ 16) * T := by ring
  have hB : (h * T ^ 16) * 10 ^ 10 ≤ (h * T ^ 16) * T := mul_le_mul_of_nonneg_left hT h0
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

theorem scaled_product_le_seventh_power {a σ L Θ : ℝ} (hΘ : 100 ≤ Θ) (ha0 : 0 ≤ a) (ha : a ≤ 2 * Θ ^ 2) (h_le_6533 : 0 ≤ σ)
    (hσ : σ ≤ Θ ^ 3) (h_lt_325 : 0 ≤ L) (hL : L ≤ 2 * Θ) : a * σ * (1 + L) ≤ Θ ^ 7 := by
  have h_le_3767 : (0 : ℝ) ≤ Θ := by linarith
  have h1 : a * σ ≤ 2 * Θ ^ 2 * Θ ^ 3 := mul_le_mul ha hσ h_le_6533 (by positivity)
  have h2 : a * σ * (1 + L) ≤ 2 * Θ ^ 2 * Θ ^ 3 * (3 * Θ) := mul_le_mul h1 (by linarith) (by linarith) (by positivity)
  have h3 : 100 * Θ ^ 6 ≤ Θ * Θ ^ 6 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have e1 : 2 * Θ ^ 2 * Θ ^ 3 * (3 * Θ) = 6 * Θ ^ 6 := by ring
  have e2 : Θ ^ 7 = Θ * Θ ^ 6 := by ring
  have h4 : (0 : ℝ) ≤ Θ ^ 6 := by positivity
  linarith

theorem sq_add_small_le_nine_sq {a o : ℝ} (ha : 1 ≤ a) (h0 : 0 ≤ o) (h1 : o ≤ 1) : (a + o + 1) ^ 2 ≤ 9 * a ^ 2 := by
  have : a + o + 1 ≤ 3 * a := by linarith
  have h2 : (a + o + 1) ^ 2 ≤ (3 * a) ^ 2 := pow_le_pow_left₀ (by linarith) this 2
  linarith [show (3 * a) ^ 2 = 9 * a ^ 2 by ring]

theorem weighted_error_le_radius {ϖ HermitianLieRepresentation smul_aeval_mem_of_integral Θ X R : ℝ} (hϖ : 1 ≤ ϖ) (h_le_3414 : 0 ≤ HermitianLieRepresentation) (h_le_1608 : HermitianLieRepresentation ≤ Θ ^ 7) (h_loc_3619 : 0 ≤ smul_aeval_mem_of_integral)
    (h_loc_19604 : smul_aeval_mem_of_integral ≤ 1) (hΘ : 100 ≤ Θ) (hX : Θ ^ 8 ≤ X) (hR : ϖ * X ≤ R) : ϖ * (4 * HermitianLieRepresentation + 4 * smul_aeval_mem_of_integral + 2) + 4 ≤ R := by
  have h7 : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have h_le_4737 : (1 : ℝ) ≤ Θ ^ 7 := one_le_pow₀ (by linarith)
  have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
  have h1 : 4 * HermitianLieRepresentation + 4 * smul_aeval_mem_of_integral + 6 ≤ X := by linarith
  have h2 : ϖ * (4 * HermitianLieRepresentation + 4 * smul_aeval_mem_of_integral + 6) ≤ ϖ * X := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : ϖ * (4 * HermitianLieRepresentation + 4 * smul_aeval_mem_of_integral + 6) = ϖ * (4 * HermitianLieRepresentation + 4 * smul_aeval_mem_of_integral + 2) + 4 * ϖ := by ring
  linarith

theorem combined_error_le_scale_sq {T h_arg_4331 HermitianLieRepresentation smul_aeval_mem_of_integral Θ : ℝ} (hT : 100 ≤ T) (h_le_864 : h_arg_4331 ≤ T) (h_le_1608 : HermitianLieRepresentation ≤ Θ ^ 7) (h_loc_19604 : smul_aeval_mem_of_integral ≤ 1)
    (h_le_3823 : Θ ^ 8 ≤ T) (hΘ : 100 ≤ Θ) : h_arg_4331 + 4 * HermitianLieRepresentation + 4 * smul_aeval_mem_of_integral + 10 ≤ T ^ 2 := by
  have h7 : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
  have h2 : 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT (by linarith)
  rw [sq]; linarith

theorem reduction_parameter_bound {SeparatingPolynomialData ReductionBounds V CanonicalAnticommutationRelations DominatesAckermann T h S : ℝ} (h_le_2869 : 0 ≤ SeparatingPolynomialData) (h_le_7024 : SeparatingPolynomialData ≤ T) (hDz : ReductionBounds ≤ T ^ 14)
    (hV : V ≤ 9 * (h * T ^ 14)) (h_loc_10868 : CanonicalAnticommutationRelations ≤ T ^ 2) (h_le_1860 : DominatesAckermann ≤ T ^ 13) (hT : 100 ≤ T) (hh : 1 ≤ h)
    (h0 : 0 ≤ 10 * ReductionBounds + V + CanonicalAnticommutationRelations + DominatesAckermann) (hS : 10 * (h * T ^ 16) ≤ S) : SeparatingPolynomialData * (10 * ReductionBounds + V + CanonicalAnticommutationRelations + DominatesAckermann) ≤ S := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have a1 : T ^ 14 ≤ h * T ^ 14 := le_mul_of_one_le_left (by positivity) hh
  have a2 : T ^ 2 ≤ T ^ 14 := pow_le_pow_right₀ pol_110 (by norm_num)
  have a3 : T ^ 13 ≤ T ^ 14 := pow_le_pow_right₀ pol_110 (by norm_num)
  have combine_arithmetic_bounds : 10 * ReductionBounds + V + CanonicalAnticommutationRelations + DominatesAckermann ≤ 21 * (h * T ^ 14) := by linarith
  have h1 : SeparatingPolynomialData * (10 * ReductionBounds + V + CanonicalAnticommutationRelations + DominatesAckermann) ≤ T * (21 * (h * T ^ 14)) := mul_le_mul h_le_7024 combine_arithmetic_bounds h0 (by linarith)
  have h2 : 0 ≤ h * T ^ 15 := by positivity
  have h3 : 100 * (h * T ^ 15) ≤ T * (h * T ^ 15) := mul_le_mul_of_nonneg_right hT h2
  have e1 : T * (21 * (h * T ^ 14)) = 21 * (h * T ^ 15) := by ring
  have e2 : T * (h * T ^ 15) = h * T ^ 16 := by ring
  linarith

theorem sqrt_log_estimate {Θ X Y Z R' : ℝ} (hΘ : 100 ≤ Θ) (hX1 : 1 ≤ X) (hR : R' ≤ X) (hY : Y ≤ 3 * Θ)
    (int_109 : Z ≤ Θ ^ 7) : 3 * R' + Y + Z + 1 ≤ X * Θ ^ 8 := by
  have h7 : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have h_le_4737 : Θ ≤ Θ ^ 7 := le_self_pow₀ (by linarith) (by norm_num)
  have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
  have h_loc_9582 : 4 + 3 * Θ + Θ ^ 7 ≤ Θ ^ 8 := by linarith
  have h_loc_102 : X * (4 + 3 * Θ + Θ ^ 7) ≤ X * Θ ^ 8 := mul_le_mul_of_nonneg_left h_loc_9582 (by linarith)
  have hlo_156 : 1 * (1 + 3 * Θ + Θ ^ 7) ≤ X * (1 + 3 * Θ + Θ ^ 7) :=
    mul_le_mul_of_nonneg_right hX1 (by positivity)
  nlinarith

theorem projective_height_error_bound {ReductionBounds SeparatingPolynomialData A B CanonicalAnticommutationRelations DominatesAckermann T relation_witness_compatible Θ : ℝ} (hDz : ReductionBounds ≤ T ^ 14) (hP : SeparatingPolynomialData * A ≤ B)
    (hX1 : SeparatingPolynomialData * CanonicalAnticommutationRelations ≤ Θ * T ^ 2) (hX2 : SeparatingPolynomialData * DominatesAckermann ≤ Θ * T ^ 13) (h_le_1860 : DominatesAckermann ≤ T ^ 13) (theta_pow_le_scale_1 : Θ ≤ T)
    (hT : 100 ≤ T) (hme_102 : T ^ 15 ≤ relation_witness_compatible) : 10 * ReductionBounds + SeparatingPolynomialData * (A + CanonicalAnticommutationRelations + DominatesAckermann) + DominatesAckermann ≤ B + relation_witness_compatible := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have a1 : Θ * T ^ 2 ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right theta_pow_le_scale_1 (by positivity)
  have a2 : Θ * T ^ 13 ≤ T * T ^ 13 := mul_le_mul_of_nonneg_right theta_pow_le_scale_1 (by positivity)
  have e1 : T * T ^ 2 = T ^ 3 := by ring
  have e2 : T * T ^ 13 = T ^ 14 := by ring
  have a3 : T ^ 3 ≤ T ^ 14 := pow_le_pow_right₀ pol_110 (by norm_num)
  have le_one_sub_inv_mul : T ^ 13 ≤ T ^ 14 := pow_le_pow_right₀ pol_110 (by norm_num)
  have iterate_two_pow_le_ack : 100 * T ^ 14 ≤ T * T ^ 14 := mul_le_mul_of_nonneg_right hT (by positivity)
  have spe_100 : T * T ^ 14 = T ^ 15 := by ring
  have finite_prime_condition_of_max_valuation_diff : SeparatingPolynomialData * (A + CanonicalAnticommutationRelations + DominatesAckermann) = SeparatingPolynomialData * A + SeparatingPolynomialData * CanonicalAnticommutationRelations + SeparatingPolynomialData * DominatesAckermann := by ring
  have iterate_ack_le_higher_ack : (0 : ℝ) ≤ T ^ 14 := by positivity
  linarith

theorem prime_ideal_interpolation_formula {Θ T SeparatingPolynomialData ChainMatrixConditions m ϖ : ℝ} (hΘ : 100 ≤ Θ) (adj_101 : 0 < T) (theta_pow_le_scale_1 : (Θ ^ 4) ^ 50 ≤ T) (h_le_2869 : 0 ≤ SeparatingPolynomialData)
    (h_loc_20016 : SeparatingPolynomialData ≤ Θ) (h_loc_10017 : m ≤ Θ) (h_loc_14170 : 0 ≤ ChainMatrixConditions * (m + 1)) (mem_of_coeff_mem : ChainMatrixConditions * (m + 1) ≤ Θ * (2 * Θ))
    (h_ne_zero_1094 : 0 < ϖ) (hϖ : T ≤ 3 * ϖ) :
    SeparatingPolynomialData * (ChainMatrixConditions * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ) + (2 * (5 * m) + 3) * T⁻¹ ≤ T ^ (-(49 / 50 : ℝ)) := by
  have h_lt_227 : 0 < T⁻¹ := inv_pos.mpr adj_101
  have h_le_1135 : 1 / ϖ ≤ 3 * T⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ h_ne_zero_1094 adj_101]; linarith
  have h_ne_zero_861 : 0 ≤ ChainMatrixConditions * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ := by
    have : 0 ≤ 1 / ϖ := by positivity
    have : 0 ≤ ChainMatrixConditions * (m + 1) * T⁻¹ := mul_nonneg h_loc_14170 h_lt_227.le
    linarith
  have h_loc_19604 : ChainMatrixConditions * (m + 1) * T⁻¹ ≤ Θ * (2 * Θ) * T⁻¹ := mul_le_mul_of_nonneg_right mem_of_coeff_mem h_lt_227.le
  have hA : ChainMatrixConditions * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ ≤ (Θ * (2 * Θ) + 4) * T⁻¹ := by
    have e : (Θ * (2 * Θ) + 4) * T⁻¹ = Θ * (2 * Θ) * T⁻¹ + 4 * T⁻¹ := by ring
    linarith
  have h1 : SeparatingPolynomialData * (ChainMatrixConditions * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ) ≤ Θ * ((Θ * (2 * Θ) + 4) * T⁻¹) :=
    mul_le_mul h_loc_20016 hA h_ne_zero_861 (by linarith)
  have h2 : (2 * (5 * m) + 3) * T⁻¹ ≤ (10 * Θ + 3) * T⁻¹ := mul_le_mul_of_nonneg_right (by linarith) h_lt_227.le
  have h3 : Θ * (Θ * (2 * Θ) + 4) + (10 * Θ + 3) ≤ Θ ^ 4 := by
    have evr_100 : 100 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right hΘ (by positivity)
    have blm_100 : Θ ≤ Θ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have e1 : Θ * (Θ * (2 * Θ) + 4) = 2 * Θ ^ 3 + 4 * Θ := by ring
    have e2 : Θ * Θ ^ 3 = Θ ^ 4 := by ring
    linarith
  have h4 : (Θ * (Θ * (2 * Θ) + 4) + (10 * Θ + 3)) * T⁻¹ ≤ Θ ^ 4 * T⁻¹ :=
    mul_le_mul_of_nonneg_right h3 h_lt_227.le
  have hrp : Θ ^ 4 * T⁻¹ ≤ T ^ (-(49 / 50 : ℝ)) := by
    have pol_110 : Θ ^ 4 ≤ T ^ (((50 : ℕ) : ℝ)⁻¹) :=
      calc Θ ^ 4 = ((Θ ^ 4) ^ 50) ^ (((50 : ℕ) : ℝ)⁻¹) :=
            (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
        _ ≤ T ^ (((50 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) theta_pow_le_scale_1 (by positivity)
    have h2' : T ^ (((50 : ℕ) : ℝ)⁻¹) * T⁻¹ = T ^ (-(49 / 50 : ℝ)) := by
      rw [← Real.rpow_neg_one T, ← Real.rpow_add adj_101]; norm_num
    rw [← h2']; exact mul_le_mul_of_nonneg_right pol_110 h_lt_227.le
  have e : Θ * ((Θ * (2 * Θ) + 4) * T⁻¹) + (10 * Θ + 3) * T⁻¹ =
      (Θ * (Θ * (2 * Θ) + 4) + (10 * Θ + 3)) * T⁻¹ := by ring
  linarith

end ExtendedRiemannHypothesis_1.Base.NonnegativeRealBounds_2
