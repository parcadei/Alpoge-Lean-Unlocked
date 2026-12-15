module
public import P.EqZeroOfGridVanishing_M91130
public import P.DivisibilityScaleBound_M95805
public import P.AnalyticMatrixBoundsMono_M00916
public import P.SeparatedScaleBounds_M23067
public import P.LogCardEquivariantMapsLe_M36145

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.FiniteResidueFamily

open ExtendedRiemannHypothesis_1.Base com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.SignedPairingIdentities

namespace FiniteTypeEstimates

theorem exists_scale_parameter {Θ κ m height_one_prime_weight BoundedProjectionData : ℝ} (hΘ : 100 ≤ Θ) (h_le_1469 : 1 ≤ κ) (h_loc_6687 : κ ≤ Θ) (hm1 : 1 ≤ m)
    (h_loc_10017 : m ≤ Θ) (h_ne_zero_58 : 0 ≤ height_one_prime_weight) (h_ne_zero_180 : height_one_prime_weight ≤ Θ) (h_le_5865 : 0 ≤ BoundedProjectionData) (h_loc_1322 : BoundedProjectionData + 2 ≤ Θ) :
    ∃ σ : ℝ, 1 ≤ σ ∧ σ ≤ Θ ^ 3 ∧
      κ * (m + 1) * (height_one_prime_weight + (BoundedProjectionData + 2) * m + (BoundedProjectionData + 2) * Real.log (κ * m)) ≤ σ ^ 2 := by
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_loc_14540 : (1 : ℝ) ≤ κ * m := one_le_mul_of_one_le_of_one_le h_le_1469 hm1
  have h_le_5351 : 0 ≤ Real.log (κ * m) := Real.log_nonneg h_loc_14540
  have h_le_2018 : Real.log (κ * m) ≤ Θ ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < κ * m)
    have h2 : κ * m ≤ Θ * Θ := mul_le_mul h_loc_6687 h_loc_10017 (by linarith) (by linarith)
    nlinarith
  have h_loc_2407 : 0 ≤ height_one_prime_weight + (BoundedProjectionData + 2) * m + (BoundedProjectionData + 2) * Real.log (κ * m) := by positivity
  have combine_arithmetic_bounds : height_one_prime_weight + (BoundedProjectionData + 2) * m + (BoundedProjectionData + 2) * Real.log (κ * m) ≤ 3 * Θ ^ 3 := by
    have h1 : (BoundedProjectionData + 2) * m ≤ Θ * Θ := mul_le_mul h_loc_1322 h_loc_10017 (by linarith) (by linarith)
    have h2 : (BoundedProjectionData + 2) * Real.log (κ * m) ≤ Θ * Θ ^ 2 := mul_le_mul h_loc_1322 h_le_2018 h_le_5351 (by linarith)
    have h3 : Θ ≤ Θ ^ 3 := le_self_pow₀ h_le_5806 (by norm_num)
    have h4 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ h_le_5806 (by norm_num)
    have e1 : Θ * Θ = Θ ^ 2 := by ring
    have e2 : Θ * Θ ^ 2 = Θ ^ 3 := by ring
    linarith
  have hQ : κ * (m + 1) * (height_one_prime_weight + (BoundedProjectionData + 2) * m + (BoundedProjectionData + 2) * Real.log (κ * m)) + 1 ≤ (Θ ^ 3) ^ 2 := by
    have h1 : κ * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul h_loc_6687 (by linarith) (by linarith) (by linarith)
    have h2 : κ * (m + 1) * (height_one_prime_weight + (BoundedProjectionData + 2) * m + (BoundedProjectionData + 2) * Real.log (κ * m)) ≤
        Θ * (2 * Θ) * (3 * Θ ^ 3) := mul_le_mul h1 combine_arithmetic_bounds h_loc_2407 (by positivity)
    have h5 : (1 : ℝ) ≤ Θ ^ 5 := one_le_pow₀ h_le_5806
    have abv_100 := mul_le_mul_of_nonneg_right hΘ (by positivity : (0 : ℝ) ≤ Θ ^ 5)
    have e1 : Θ * (2 * Θ) * (3 * Θ ^ 3) = 6 * Θ ^ 5 := by ring
    have e2 : Θ * Θ ^ 5 = (Θ ^ 3) ^ 2 := by ring
    linarith
  have h_ne_zero_368 : 0 ≤ κ * (m + 1) * (height_one_prime_weight + (BoundedProjectionData + 2) * m + (BoundedProjectionData + 2) * Real.log (κ * m)) := by positivity
  refine ⟨Real.sqrt (κ * (m + 1) * (height_one_prime_weight + (BoundedProjectionData + 2) * m + (BoundedProjectionData + 2) * Real.log (κ * m)) + 1), ?_, ?_, ?_⟩
  · simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤
      κ * (m + 1) * (height_one_prime_weight + (BoundedProjectionData + 2) * m + (BoundedProjectionData + 2) * Real.log (κ * m)) + 1)
  · calc _ ≤ Real.sqrt ((Θ ^ 3) ^ 2) := Real.sqrt_le_sqrt hQ
      _ = Θ ^ 3 := Real.sqrt_sq (by positivity)
  · rw [Real.sq_sqrt (by linarith)]; linarith

theorem inverse_multiple_bounds {m Λ e E : ℝ} (hm1 : 1 ≤ m) (h_le_3902 : 0 ≤ Λ) (he : 0 ≤ e) (hE : 0 ≤ E) :
    (5 * m)⁻¹ * (Λ + 2 * (5 * m)) ≤ Λ + 2 ∧ (5 * m)⁻¹ * e ≤ e + E := by
  have hc1 : (5 * m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have commute_adjoin_of_commute_pow : (5 * m)⁻¹ * (5 * m) = 1 := inv_mul_cancel₀ (by positivity)
  have h1 := mul_le_mul_of_nonneg_right hc1 h_le_3902
  have h2 := mul_le_mul_of_nonneg_right hc1 he
  have e1 : (5 * m)⁻¹ * (Λ + 2 * (5 * m)) = (5 * m)⁻¹ * Λ + 2 * ((5 * m)⁻¹ * (5 * m)) := by ring
  refine ⟨?_, ?_⟩
  · rw [e1, commute_adjoin_of_commute_pow]; linarith
  · linarith

set_option maxHeartbeats 800000 in
theorem log_scale_parameter_estimate {T h Θ m σ R' D o : ℝ} (ω : indexed_polynomial_family_parameter_condition) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (h_loc_18456 : Θ ^ 1300 ≤ T) (h_arg_12090 : T ^ 1300 ≤ h) (h_le_2736 : Real.log (h * T) ≤ Θ)
    (hw : (h * T) ^ 1300 ≤ ω.Λ) (hm1 : 1 ≤ m) (h_loc_10017 : m ≤ Θ) (hσ1 : 1 ≤ σ) (h_loc_18126 : σ ≤ Θ ^ 3)
    (hR1 : 1 ≤ R') (hRT : R' ≤ T ^ (1 / 2 : ℝ)) (hD0 : 0 ≤ D) (h_loc_17854 : D ≤ h * T) (ho : 0 ≤ o) :
    SeparatedScaleBounds ((h * T) ^ 9) (T ^ 2) T⁻¹ ∧ (5 * m)⁻¹ ≤ T ^ 2 ∧ 5 * m ≤ T ^ 2 ∧ R' ≤ T ^ 2 ∧ σ ≤ T ^ 2 ∧
    D ≤ (h * T) ^ 9 / 10 ^ 9 ∧
    R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 ≤ T ^ 2 ∧
    D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤ (h * T) ^ 9 / 10 ^ 9 ∧
    R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 + T⁻¹ ≤ T ^ 2 ∧
    D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤
      (h * T) ^ 9 / 10 ^ 9 ∧
    (5 * m)⁻¹ * (R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 + T⁻¹) + T⁻¹ ≤ R' + Θ ^ 5 ∧
    (5 * m)⁻¹ * (D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9)) +
      (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤ (5 * m)⁻¹ * D + T ^ 1300 ∧
    (5 * m)⁻¹ * (o + (2 * (5 * m) + 1) * T⁻¹ + 2 * T⁻¹) + T⁻¹ ≤ o + T ^ (-(49 / 50 : ℝ)) := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have adj_101 : (0 : ℝ) < T := by linarith
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_999 : ∀ k : ℕ, k ≤ 1300 → Θ ^ k ≤ T := fun k hk => (pow_le_pow_right₀ h_le_5806 hk).trans h_loc_18456
  have h_le_1683 : T ≤ T ^ 1300 := le_self_pow₀ pol_110 (by norm_num)
  have h_loc_2794 : T ≤ h := h_le_1683.trans h_arg_12090
  have h_le_3732 : (1 : ℝ) ≤ h := by linarith
  have log_height_linear_family : (0 : ℝ) < h := by linarith
  have h_loc_7722 : (1 : ℝ) ≤ h * T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
  have h_le_3076 : T ≤ h * T := le_mul_of_one_le_left adj_101.le h_le_3732
  have h_loc_4601 : Real.log T ≤ Θ := (Real.log_le_log adj_101 h_le_3076).trans h_le_2736
  have theta_pow_le_scale_1 : Θ ≤ T := by simpa using h_le_999 1 (by norm_num)
  have h_loc_3391 : Θ ^ 3 ≤ T := h_le_999 3 (by norm_num)
  have h_le_7845 : Θ ^ 6 ≤ T := h_le_999 6 (by norm_num)
  have h_ne_zero_1243 : (10 : ℝ) ^ 10 ≤ T := by
    have : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
    have h5 : Θ ^ 5 ≤ T := h_le_999 5 (by norm_num)
    norm_num at this ⊢; linarith
  have h_loc_10516 : 100 * T ≤ T ^ 2 := by
    calc 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT adj_101.le
      _ = T ^ 2 := by ring
  have h_lt_227 : 0 < T⁻¹ := inv_pos.mpr adj_101
  have h_le_7421 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ pol_110
  have h_loc_23734 : σ ≤ T := h_loc_18126.trans h_loc_3391
  have h_le_1409 : R' ≤ T := by
    have := Real.rpow_le_rpow_of_exponent_le pol_110 (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at this; linarith
  have h_loc_2028 : SeparatedScaleBounds ((h * T) ^ 9) (T ^ 2) T⁻¹ := by
    have h_loc_102 : h * T ≤ (h * T) ^ 9 := le_self_pow₀ h_loc_7722 (by norm_num)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith
    · have := pow_le_pow_left₀ (by norm_num) h_ne_zero_1243 2
      norm_num at this ⊢; linarith
    · have h1 : T ^ 2 ≤ (h * T) ^ 2 := pow_le_pow_left₀ adj_101.le h_le_3076 2
      have h2 : (h * T) ^ 2 ≤ (h * T) ^ 9 := pow_le_pow_right₀ h_loc_7722 (by norm_num)
      linarith
    · have h1 : (T ^ 2) ^ 8 ≤ (T * T) ^ 9 := by
        have e1 : (T ^ 2) ^ 8 = T ^ 16 := by ring
        have e2 : (T * T) ^ 9 = T ^ 18 := by ring
        rw [e1, e2]; exact pow_le_pow_right₀ pol_110 (by norm_num)
      have h2 : (T * T) ^ 9 ≤ (h * T) ^ 9 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h_loc_2794 adj_101.le) 9
      linarith
    · rw [one_div]; exact inv_anti₀ adj_101 (by linarith only [h_loc_10516, hT])
    · exact h_le_7421
    · refine ⟨ω, ?_⟩
      rw [← pow_mul]
      exact (pow_le_pow_right₀ h_loc_7722 (by norm_num)).trans hw
  have h_le_3762 : 0 ≤ Real.log (σ / T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hσ1 pol_110)
  have h_le_5840 : Real.log (σ / T⁻¹) ≤ 2 * Θ := by
    rw [div_inv_eq_mul]
    have h1 : Real.log (σ * T) ≤ Real.log (T * T) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right h_loc_23734 adj_101.le)
    have h2 : Real.log (T * T) = 2 * Real.log T := by
      rw [Real.log_mul (by positivity) (by positivity)]; ring
    linarith only [h1, h2, h_loc_4601]
  have hP0 : 0 ≤ σ * (1 + Real.log (σ / T⁻¹)) := by positivity
  have hP : σ * (1 + Real.log (σ / T⁻¹)) ≤ Θ ^ 3 * (3 * Θ) :=
    mul_le_mul h_loc_18126 (by linarith) (by linarith) (by positivity)
  have h_loc_19757 : 5 * m * (σ * (1 + Real.log (σ / T⁻¹))) ≤ 5 * Θ * (Θ ^ 3 * (3 * Θ)) :=
    mul_le_mul (by linarith) hP hP0 (by positivity)
  have h_le_8772 : 100 * Θ ^ 5 ≤ Θ ^ 6 := by
    have := mul_le_mul_of_nonneg_right hΘ (by positivity : (0 : ℝ) ≤ Θ ^ 5)
    have e : Θ * Θ ^ 5 = Θ ^ 6 := by ring
    linarith
  have h_le_6456 : 100 * Θ ^ 4 ≤ Θ ^ 5 := by
    have := mul_le_mul_of_nonneg_right hΘ (by positivity : (0 : ℝ) ≤ Θ ^ 4)
    have e : Θ * Θ ^ 4 = Θ ^ 5 := by ring
    linarith
  have component_mul_projection_apply : 5 * Θ * (Θ ^ 3 * (3 * Θ)) = 15 * Θ ^ 5 := by ring
  have h_loc_12186 : Θ ^ 3 * (3 * Θ) = 3 * Θ ^ 4 := by ring
  have projection_relations_vanish : R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 =
      R' + 20 * (5 * m * (σ * (1 + Real.log (σ / T⁻¹)))) + 1 := by ring
  have rea_104 : R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 ≤ 5 * T := by
    rw [projection_relations_vanish]; linarith only [h_le_1409, h_loc_19757, component_mul_projection_apply, h_le_8772, h_le_7845, pol_110]
  have h_mem_1551 : Real.log ((h * T) ^ 9) = 9 * Real.log (h * T) := by
    rw [Real.log_pow]; push_cast; ring
  have h_le_4130 : 0 ≤ Real.log (h * T) := Real.log_nonneg h_loc_7722
  have h_le_2887 : 0 ≤ (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) := by rw [h_mem_1551]; positivity
  have h_le_1860 : (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤ T ^ 13 := by
    rw [h_mem_1551]
    have e : (T ^ 2) ^ 6 = T ^ 12 := by ring
    rw [e]
    have h_le_3752 : 9 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h_le_1350 : Θ ^ 2 ≤ T := h_le_999 2 (by norm_num)
    have field_condition_of_matrix_valuation : Θ * Θ = Θ ^ 2 := by ring
    have h_loc_102 : 9 * Real.log (h * T) ≤ T := by linarith only [h_le_3752, h_le_1350, field_condition_of_matrix_valuation, h_le_2736]
    calc T ^ 12 * (9 * Real.log (h * T)) ≤ T ^ 12 * T := mul_le_mul_of_nonneg_left h_loc_102 (by positivity)
      _ = T ^ 13 := by ring
  have h_le_8121 : h * T ^ 17 ≤ (h * T) ^ 9 := by
    have h_loc_9582 : T ^ 8 ≤ h ^ 8 := pow_le_pow_left₀ adj_101.le h_loc_2794 8
    have e1 : (h * T) ^ 9 = h * h ^ 8 * T ^ 9 := by ring
    have e2 : h * T ^ 17 = h * T ^ 8 * T ^ 9 := by ring
    rw [e1, e2]; gcongr
  have h_le_3819 : 10 * (h * T ^ 16) ≤ (h * T) ^ 9 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    have e : h * T ^ 17 = (h * T ^ 16) * T := by ring
    have h0 : 0 ≤ h * T ^ 16 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left h_ne_zero_1243 h0, h_le_8121, e]
  have h_mem_894 : ∀ k : ℕ, k ≤ 16 → T ^ k ≤ h * T ^ 16 := fun k hk =>
    (pow_le_pow_right₀ pol_110 hk).trans (le_mul_of_one_le_left (by positivity) h_le_3732)
  have h_le_3641 : h * T ≤ h * T ^ 16 := by
    have h2 : T ≤ T ^ 16 := le_self_pow₀ pol_110 (by norm_num)
    exact mul_le_mul_of_nonneg_left h2 log_height_linear_family.le
  have h_loc_16319 : T ^ 13 ≤ h * T ^ 16 := h_mem_894 13 (by norm_num)
  have h_le_5251 : 3 * T ^ 13 ≤ T ^ 1300 := by
    have h1 : 3 * T ^ 13 ≤ T ^ 14 := by
      have h3 := mul_le_mul_of_nonneg_left (by linarith : (3 : ℝ) ≤ T) (pow_pos adj_101 13).le
      have e : T ^ 14 = T ^ 13 * T := by ring
      linarith only [h3, e]
    exact h1.trans (pow_le_pow_right₀ pol_110 (by norm_num))
  have h_loc_628 : (6 : ℝ) ^ 50 ≤ T :=
    (pow_le_pow_left₀ (by norm_num) (by linarith : (6 : ℝ) ≤ Θ) 50).trans (h_le_999 50 (by norm_num))
  have abv_100 : (6 : ℝ) ≤ T ^ (1 / 50 : ℝ) := by
    have eval_zero_combination_eq_sq : ((6 : ℝ) ^ 50) ^ (1 / 50 : ℝ) = 6 := by
      rw [show (1 / 50 : ℝ) = ((50 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    rw [← eval_zero_combination_eq_sq]
    exact Real.rpow_le_rpow (by positivity) h_loc_628 (by norm_num)
  have h_loc_17865 : T ^ (-(49 / 50 : ℝ)) = T ^ (1 / 50 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add adj_101]; norm_num
  have h_le_4168 : 6 * T⁻¹ ≤ T ^ (-(49 / 50 : ℝ)) := by
    rw [h_loc_17865]; exact mul_le_mul_of_nonneg_right abv_100 h_lt_227.le
  have hc0 : (0 : ℝ) ≤ (5 * m)⁻¹ := by positivity
  have hc1 : (5 * m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have commute_adjoin_of_commute_pow : (5 * m)⁻¹ * (5 * m) = 1 := inv_mul_cancel₀ (by positivity)
  have h_le_5920 : 0 ≤ h * T ^ 16 := by positivity
  have h_le_4227 : (1 : ℝ) ≤ Θ ^ 4 := one_le_pow₀ h_le_5806
  refine ⟨h_loc_2028, hc1.trans (one_le_pow₀ pol_110), by linarith only [h_loc_10017, theta_pow_le_scale_1, h_loc_10516, hT],
    by linarith only [h_le_1409, h_loc_10516, hT], by linarith only [h_loc_23734, h_loc_10516, hT],
    by linarith only [h_loc_17854, h_le_3641, h_le_3819, h_le_5920], by linarith only [rea_104, h_loc_10516, hT],
    by linarith only [h_loc_17854, h_le_3641, h_le_1860, h_loc_16319, h_le_3819, h_le_5920], by linarith only [rea_104, h_le_7421, h_loc_10516, hT],
    by linarith only [h_loc_17854, h_le_3641, h_le_1860, h_loc_16319, h_le_3819, h_le_5920], ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right hc1 (by linarith : (0 : ℝ) ≤ R')
    have h2 := mul_le_mul_of_nonneg_right hc1 (by positivity : (0 : ℝ) ≤ 1 + T⁻¹)
    have h4 : (5 * m)⁻¹ * (R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 + T⁻¹) =
        (5 * m)⁻¹ * R' + 20 * ((5 * m)⁻¹ * (5 * m) * (σ * (1 + Real.log (σ / T⁻¹)))) +
          (5 * m)⁻¹ * (1 + T⁻¹) := by ring
    rw [h4, commute_adjoin_of_commute_pow, one_mul]
    linarith only [h1, h2, hP, h_loc_12186, h_le_7421, h_le_6456, h_le_4227]
  · have h1 := mul_le_mul_of_nonneg_right hc1 (add_nonneg h_le_2887 h_le_2887)
    have h4 : (5 * m)⁻¹ * (D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9)) =
        (5 * m)⁻¹ * D + (5 * m)⁻¹ * ((T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) +
          (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9)) := by ring
    rw [h4]
    linarith only [h1, h_le_1860, h_le_5251]
  · have h1 := mul_le_mul_of_nonneg_right hc1 ho
    have h2 := mul_le_mul_of_nonneg_right hc1 h_lt_227.le
    have h4 : (5 * m)⁻¹ * (o + (2 * (5 * m) + 1) * T⁻¹ + 2 * T⁻¹) =
        (5 * m)⁻¹ * o + 2 * ((5 * m)⁻¹ * (5 * m)) * T⁻¹ + 3 * ((5 * m)⁻¹ * T⁻¹) := by ring
    rw [h4, commute_adjoin_of_commute_pow]
    linarith only [h1, h2, h_le_4168]

end FiniteTypeEstimates

theorem exists_uniform_modular_scale_threshold (hH : com_125.galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∀ BoundedProjectionData cs : ℕ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale)
    (h η ε Θ : ℝ) (m κ kl linear_approximation_filter N R : ℕ) [NeZero N], ∀ hS : ModularScaleParameters ce C c B x sc h η ε Θ m κ kl linear_approximation_filter N R,
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), weight_encoding_condition BoundedProjectionData 𝓔 N →
    ∀ (U δ e₁ S Λ e R' D o : ℝ),
      (N : ℝ) * (BoundedProjectionData : ℝ) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      S ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log 𝓔.card + Fintype.card (NormalizedWeightCoordinates κ m) * Real.log N ≤ S →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) →
      0 ≤ δ → 0 ≤ e₁ → 0 ≤ e → 0 ≤ o →
      (∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) → (N : ℝ) * (BoundedProjectionData : ℝ) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData * (h * sc.T) ^ c ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q → Real.log Q ≤ U →
        ∀ J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc Q ((root_enumeration_certificate_at_scale η m α.2).concatenate_intervals h η),
          Le (translate_weight_coordinates 𝓔 N Q) (Inv_100.smul (m : ℝ≥0) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)) (lattice_span_locus_mono (w := w) 𝓔 N (nonnegative_scale_2 h) R)
            (δ * Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m)))) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (BoundedProjectionData : ℝ) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData * sc.T ^ cs ≤ N →
          ((BoundedProjectionData : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc N₁ (finite_ball_weight_3 hS.eq_zero_of_grid_vanishing kl kl linear_approximation_filter α), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
          Le (twist_equivariant_map (𝓔 := 𝓔) (N₁ := N₁)) (lattice_span_locus_mono (w := w) 𝓔 N (nonnegative_scale_2 h) R) (Inv_100.smul (5 * m : ℝ≥0) (Inv_100.wei_100 fun α => (ζ α).toInv_100)) e₁) →
      dist_le_of_observable_family_close (lattice_span_locus_mono (w := w) 𝓔 N (nonnegative_scale_2 h) R) S Λ e → cartier_image_condition (lattice_span_locus_mono (w := w) 𝓔 N (nonnegative_scale_2 h) R) R' D o →
      dist_le_of_observable_family_close (normalized_invariant_siegel_family (w := w) 𝓔 N (nonnegative_scale_2 h) R) S (Λ + 2) (e + prime_power_residue_family_condition.neg_mul_error_bound sc 9) ∧
        cartier_image_condition (normalized_invariant_siegel_family (w := w) 𝓔 N (nonnegative_scale_2 h) R) (R' + Θ ^ C) ((5 * m : ℝ)⁻¹ * D + sc.T ^ c) (o + sc.T ^ (-(49 / 50 : ℝ))) := by
  refine ⟨0, fun ce _ BoundedProjectionData cs => ⟨BoundedProjectionData + 20, 1300, ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl linear_approximation_filter N R _ hS 𝓔 h_arg_9053 U δ e₁ S Λ e R' D o _ _ _ _ hSc h_le_3902 _ hD0 h_loc_17854 hR1 hRT _ _ he ho _ _
    hMod h_loc_22492
  have hC : ((BoundedProjectionData + 20 : ℕ) : ℝ) = (BoundedProjectionData : ℝ) + 20 := by push_cast; ring
  have h_loc_16224 := hS.finite_weight_condition_5
  rw [hC] at h_loc_16224
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith [hS.hundred_le_theta]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
  have h_le_6600 : 1 ≤ κ := by
    have hε := hS.ε_pos
    have h_loc_13060 : 1 ≤ ε⁻¹ := by rw [← one_div, le_div_iff₀ hε]; linarith [hS.epsilon_le_one_div_hundred]
    have h1 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ h_loc_13060
    have h2 : (1 : ℝ) ≤ κ := by rw [hS.kappa_eq_ceil_inv_sq]; exact h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have h_le_1469 : (1 : ℝ) ≤ κ := by exact_mod_cast h_le_6600
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have h_ne_zero_58 : 0 ≤ Real.log N := Real.log_nonneg hN1
  obtain ⟨σ, hσ1, h_loc_18126, h_loc_22762⟩ := FiniteTypeEstimates.exists_scale_parameter hS.hundred_le_theta h_le_1469 hS.local_log_condition hm1 hS.log_eq h_ne_zero_58 hS.period_index_le_exp
    (Nat.cast_nonneg BoundedProjectionData) (by linarith)
  have hcard : Real.log (Fintype.card (EquivariantDomainMap 𝓔 N)) ≤ σ ^ 2 :=
    (WeightCongruences.log_card_equivariant_maps_le BoundedProjectionData 𝓔 N hS.m_pos h_le_6600 h_arg_9053).trans h_loc_22762
  obtain ⟨h_loc_2028, hc1, h_le_5827, h_le_389, h_le_1106, exists_normalized_moment_derivative, rea_104, has_deriv_at_linear_mul_difference, hlo_128, hlo_173, h_loc_4634, h_loc_1639, h_arg_1221⟩ :=
    FiniteTypeEstimates.log_scale_parameter_estimate sc.ω sc.hundred_le_thirtieth_power hS.hundred_le_theta hS.finite_family_condition_35 hS.exists_normal_closure_valuations.scale_pow_le_2 hS.linear_relation hS.exists_normal_closure_valuations.bound_trans_eq hm1 hS.log_eq hσ1 h_loc_18126
      hR1 hRT hD0 h_loc_17854 ho
  have h_le_2721 : Θ ^ 5 ≤ Θ ^ (BoundedProjectionData + 20) := pow_le_pow_right₀ h_le_5806 (by omega)
  have h_loc_22474 : Real.log (Fintype.card ↥𝓔) ≤ S := by
    rw [Fintype.card_coe]
    have : 0 ≤ (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * Real.log N := mul_nonneg (Nat.cast_nonneg _) h_ne_zero_58
    linarith
  haveI : Nonempty ↥𝓔 := h_arg_9053.1.to_subtype
  have hlo_101 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_nonneg (by linarith [sc.hundred_le_thirtieth_power]) _
  have orbit_height := FiniteTypeEstimates.inverse_multiple_bounds hm1 h_le_3902 he hlo_101
  refine ⟨?_, ?_⟩
  ·
    unfold normalized_invariant_siegel_family
    refine analytic_matrix_bounds_mono (analytic_matrix_bounds_smul_1 ((5 * m : ℝ≥0)⁻¹) (analytic_matrix_bounds_push (analytic_matrix_bounds_map_1 (FiniteIndexData.uniform_fibers_of_equiv _)
      (analytic_matrix_bounds_corner (5 * m : ℝ≥0) Prod.fst h_loc_22474 hMod)))) ?_ ?_
    · simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using orbit_height.1
    · simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using orbit_height.2
  ·
    unfold normalized_invariant_siegel_family
    refine cartier_image_condition_mono (cartier_image_smul h_loc_2028 ((5 * m : ℝ≥0)⁻¹) ?c1 ?add_le_mul_add_div hlo_173
      (cartier_image_push h_loc_2028 ?r2 has_deriv_at_linear_mul_difference (cartier_image_reindex (FiniteIndexData.uniform_fibers_of_equiv _)
        (entropy_bound_of_separated_scales h_loc_2028 (5 * m : ℝ≥0) ?h_loc_7310 Prod.fst hσ1 h_le_1106 ?hH h_le_389 exists_normalized_moment_derivative h_loc_22492)))) ?R ?D ?O
    case hH =>
      intro X hX
      open Ari_102.PrimeLocalAnalysis.FiniteMeasureModels in
      exact (entropy_le_of_observable hX.1 fun ω ω' h => by simp only [h]).trans ((siegel_uniformization_1.H hX).le.trans hcard)
    case c1 => simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using hc1
    case h_loc_7310 => simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using h_le_5827
    case r2 => simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using rea_104
    case add_le_mul_add_div => simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using hlo_128
    case R =>
      simp only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
      exact h_loc_4634.trans (add_le_add (le_refl R') h_le_2721)
    case D => simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using h_loc_1639
    case O => simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using h_arg_1221

end ExtendedRiemannHypothesis_1.Base.FiniteResidueFamily
