module
public import P.ExistsUniformRootCertificateExponent_M95884
public import P.NegMulErrorBoundMono_M95025

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate.RealLogarithm_2

open com_125 ExtendedRiemannHypothesis_1.CutOutInWeight_1

theorem differential_height_error_bound {DifferentialHeightData D C h W ρ E T Θ : ℝ} {K : ℕ} (h_loc_23471 : 0 ≤ DifferentialHeightData) (h_loc_11380 : DifferentialHeightData ≤ Θ) (hD0 : 0 ≤ D) (hD : D ≤ h * Θ)
    (analytic_geometry : 0 ≤ C) (hC : C ≤ Θ ^ K) (h_ne_zero_699 : 0 ≤ W) (hW : W ≤ Θ ^ 2) (h_lt_505 : 0 ≤ ρ) (hρ : ρ ≤ 2 * Θ)
    (h_loc_1940 : 0 ≤ E) (hE : E ≤ Θ) (hΘ : 100 ≤ Θ) (hTK : Θ ^ (K + 20) ≤ T) (hh : T ^ 8 ≤ h)
    (exh_100 : Real.log (h * T ^ 2) ≤ 2 * Θ) :
    DifferentialHeightData * D + C * h * W * ρ * (E + 1) + T ^ 6 * Real.log (h * T ^ 2) ≤ h * T ^ 2 / 10 ^ 9 := by
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have hP1 : (1 : ℝ) ≤ Θ ^ K := one_le_pow₀ h_le_5806
  have pol_110 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ h_le_5806) hTK
  have log_height_linear_family : (0 : ℝ) ≤ h := le_trans (by positivity) hh
  set H := h * Θ ^ 4 * Θ ^ K with hH
  have a1 : DifferentialHeightData * D ≤ H := by
    calc DifferentialHeightData * D ≤ Θ * (h * Θ) := mul_le_mul h_loc_11380 hD hD0 (by linarith)
      _ = h * Θ ^ 2 * 1 := by ring
      _ ≤ h * Θ ^ 4 * Θ ^ K := by
        apply mul_le_mul _ hP1 (by norm_num) (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_5806 (by norm_num)) log_height_linear_family
  have a2 : C * h * W * ρ * (E + 1) ≤ 4 * H := by
    have e1 : C * h * W ≤ Θ ^ K * h * Θ ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hC log_height_linear_family) hW h_ne_zero_699 (by positivity)
    have e2 : C * h * W * ρ ≤ Θ ^ K * h * Θ ^ 2 * (2 * Θ) := mul_le_mul e1 hρ h_lt_505 (by positivity)
    have spe_100 : C * h * W * ρ * (E + 1) ≤ Θ ^ K * h * Θ ^ 2 * (2 * Θ) * (2 * Θ) :=
      mul_le_mul e2 (by linarith) (by linarith) (by positivity)
    calc _ ≤ Θ ^ K * h * Θ ^ 2 * (2 * Θ) * (2 * Θ) := spe_100
      _ = 4 * H := by rw [hH]; ring
  have h_loc_19907 : Θ ^ K * Θ ^ 20 ≤ T := by rw [← pow_add]; exact hTK
  have h_lt_382 : (10 : ℝ) ^ 32 ≤ Θ ^ 16 := by
    calc (10 : ℝ) ^ 32 = 100 ^ 16 := by norm_num
      _ ≤ Θ ^ 16 := pow_le_pow_left₀ (by norm_num) hΘ 16
  have hHT : 10 ^ 32 * H ≤ h * T ^ 2 := by
    have evr_100 : H * Θ ^ 16 ≤ h * T := by
      calc H * Θ ^ 16 = h * (Θ ^ K * Θ ^ 20) := by rw [hH]; ring
        _ ≤ h * T := mul_le_mul_of_nonneg_left h_loc_19907 log_height_linear_family
    have blm_100 : h * T ≤ h * T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) log_height_linear_family
    have h_ne_zero_173 : 0 ≤ H := by positivity
    nlinarith
  have matrix_submodule_eq : T ^ 6 * Real.log (h * T ^ 2) ≤ T ^ 6 * (2 * Θ) := mul_le_mul_of_nonneg_left exh_100 (by positivity)
  have theta_pow_le_scale_1 : 2 * Θ * 10 ^ 10 ≤ T ^ 4 := by
    have c1 : Θ ^ 20 ≤ T := le_trans (le_mul_of_one_le_left (by positivity) hP1) h_loc_19907
    have c2 : 2 * Θ * 10 ^ 10 ≤ Θ ^ 20 := by
      have : (10 : ℝ) ^ 10 * 2 ≤ Θ ^ 19 := by
        calc (10 : ℝ) ^ 10 * 2 ≤ 100 ^ 19 := by norm_num
          _ ≤ Θ ^ 19 := pow_le_pow_left₀ (by norm_num) hΘ 19
      have e : Θ ^ 20 = Θ * Θ ^ 19 := by ring
      rw [e]; nlinarith
    have curve_point_vanishing_of_fiber_hypotheses : T ≤ T ^ 4 := le_self_pow₀ pol_110 (by norm_num)
    linarith
  have h_ne_zero_1243 : T ^ 6 * (2 * Θ) * 10 ^ 10 ≤ h * T ^ 2 := by
    calc T ^ 6 * (2 * Θ) * 10 ^ 10 = T ^ 6 * (2 * Θ * 10 ^ 10) := by ring
      _ ≤ T ^ 6 * T ^ 4 := mul_le_mul_of_nonneg_left theta_pow_le_scale_1 (by positivity)
      _ = T ^ 8 * T ^ 2 := by ring
      _ ≤ h * T ^ 2 := mul_le_mul_of_nonneg_right hh (by positivity)
  have h_ne_zero_173 : 0 ≤ H := by positivity
  have hx : 0 ≤ h * T ^ 2 := by positivity
  nlinarith

theorem differential_height_scale_bound {DifferentialHeightData maximal_valuation_difference D C h W ρ E T Θ : ℝ} (h_loc_11380 : DifferentialHeightData ≤ maximal_valuation_difference) (hD0 : 0 ≤ D) (hC : 0 ≤ C) (hW : 1 ≤ W)
    (hρ : 1 ≤ ρ) (h_loc_1940 : 0 ≤ E) (hΘ : 100 ≤ Θ) (h_le_163 : Θ ^ 2 ≤ T) (hh : T ^ 8 ≤ h)
    (exh_100 : Real.log (h * T ^ 2) ≤ 2 * Θ) :
    DifferentialHeightData * D + C * h * W * ρ * (E + 1) + 3 * T ^ 6 * Real.log (h * T ^ 2) ≤
      maximal_valuation_difference * D + (C + 1) * h * W * ρ * (E + 1) := by
  have pol_110 : (1 : ℝ) ≤ T := le_trans (by nlinarith) h_le_163
  have log_height_linear_family : 0 ≤ h := le_trans (by positivity) hh
  have a1 : DifferentialHeightData * D ≤ maximal_valuation_difference * D := mul_le_mul_of_nonneg_right h_loc_11380 hD0
  have a2 : h ≤ h * W * ρ * (E + 1) := by
    have : (1 : ℝ) ≤ W * ρ * (E + 1) := by
      have := mul_le_mul hW hρ (by norm_num) (by linarith)
      nlinarith
    nlinarith
  have a3 : 3 * T ^ 6 * Real.log (h * T ^ 2) ≤ h := by
    have evr_100 : 3 * T ^ 6 * Real.log (h * T ^ 2) ≤ 3 * T ^ 6 * (2 * Θ) :=
      mul_le_mul_of_nonneg_left exh_100 (by positivity)
    have blm_100 : 6 * Θ ≤ T ^ 2 := by nlinarith
    have def_100 : 3 * T ^ 6 * (2 * Θ) ≤ T ^ 8 := by
      calc 3 * T ^ 6 * (2 * Θ) = T ^ 6 * (6 * Θ) := by ring
        _ ≤ T ^ 6 * T ^ 2 := mul_le_mul_of_nonneg_left blm_100 (by positivity)
        _ = T ^ 8 := by ring
    linarith
  nlinarith

theorem ten_mul_inv_le_rpow {T : ℝ} (hT : 1 ≤ T) (ht : 10 ≤ T ^ (1 / 1000 : ℝ)) : 10 * T⁻¹ ≤ T ^ (-(9 / 10 : ℝ)) := by
  have adj_101 : 0 < T := by linarith
  have h1 : T ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have e : T ^ (-(9 / 10 : ℝ)) = T ^ (1 / 10 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add adj_101]; norm_num
  rw [e]
  exact mul_le_mul_of_nonneg_right (ht.trans h1) (inv_nonneg.mpr adj_101.le)

theorem inverse_scale_error_absorption {scale_eq_1 o θ T : ℝ} (hθ : θ ≤ 1) (hT : 1 ≤ T) (ht : 10 ≤ T ^ (1 / 1000 : ℝ)) :
    scale_eq_1 * o + T ^ (-(9 / 10 : ℝ)) + (2 * θ + 8) * T⁻¹ ≤ scale_eq_1 * o + 2 * T ^ (-(9 / 10 : ℝ)) := by
  have h1 := ten_mul_inv_le_rpow hT ht
  have h0 : 0 ≤ T⁻¹ := inv_nonneg.mpr (by linarith)
  nlinarith

theorem power_loss_le_quadratic_log_loss {U Θ h_le_7708 : ℝ} (hl : h_le_7708 ≤ Θ) (hΘ : 100 ≤ Θ) : U - Θ ^ 20 ≤ U - 3 * Θ ^ 2 - 20 * h_le_7708 := by
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h3 : Θ ^ 3 ≤ Θ ^ 20 := pow_le_pow_right₀ h_le_5806 (by norm_num)
  have h2 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
    have e : Θ ^ 3 = Θ * Θ ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right hΘ (by positivity)
  nlinarith


theorem sqrt_sum_error_bound {G M ScaleDominates δ a c e b : ℝ} (hM : 1 ≤ M) (hne_106 : 0 ≤ G) (hG : G ≤ M * ScaleDominates ^ 2) (h_le_2509 : 1 ≤ ScaleDominates)
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hc : 0 ≤ c) (he : 0 ≤ e) (hb : 0 ≤ b) (ht : a + c + e + b ≤ 10) :
    (Real.sqrt G + ((a + c) * Real.sqrt M + e + b)) ^ 2 - G + 20 * (δ + c) * M * ScaleDominates ≤
      M * (ScaleDominates * (12 * (a + c + e + b) + 20 * (δ + c))) := by
  have first_period_eq : 0 ≤ M := by linarith
  have h_mem_1607 : 1 ≤ Real.sqrt M := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hM
  have h_loc_5914 : Real.sqrt M ^ 2 = M := Real.sq_sqrt first_period_eq
  have hsG : Real.sqrt G ≤ Real.sqrt M * ScaleDominates := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ ScaleDominates), ← Real.sqrt_mul first_period_eq]; exact Real.sqrt_le_sqrt hG
  have h_le_7436 : Real.sqrt G ^ 2 = G := Real.sq_sqrt hne_106
  have h_loc_15558 : 0 ≤ Real.sqrt G := Real.sqrt_nonneg G
  set s := a + c + e + b with hs
  have hs0 : 0 ≤ s := by positivity
  have hx0 : 0 ≤ (a + c) * Real.sqrt M + e + b := by positivity
  have hx : (a + c) * Real.sqrt M + e + b ≤ s * Real.sqrt M := by rw [hs]; nlinarith
  have e1 : (Real.sqrt G + ((a + c) * Real.sqrt M + e + b)) ^ 2 - G =
      2 * Real.sqrt G * ((a + c) * Real.sqrt M + e + b) + ((a + c) * Real.sqrt M + e + b) ^ 2 := by
    linear_combination h_le_7436
  have e2 : 2 * Real.sqrt G * ((a + c) * Real.sqrt M + e + b) ≤ 2 * M * ScaleDominates * s := by
    calc 2 * Real.sqrt G * ((a + c) * Real.sqrt M + e + b)
        ≤ 2 * (Real.sqrt M * ScaleDominates) * (s * Real.sqrt M) := by gcongr
      _ = 2 * Real.sqrt M ^ 2 * ScaleDominates * s := by ring
      _ = 2 * M * ScaleDominates * s := by rw [h_loc_5914]
  have spe_100 : ((a + c) * Real.sqrt M + e + b) ^ 2 ≤ 10 * M * ScaleDominates * s := by
    calc ((a + c) * Real.sqrt M + e + b) ^ 2 ≤ (s * Real.sqrt M) ^ 2 := by gcongr
      _ = s * s * Real.sqrt M ^ 2 := by ring
      _ ≤ s * 10 * M := by rw [h_loc_5914]; gcongr
      _ ≤ 10 * M * ScaleDominates * s := by nlinarith [mul_nonneg (mul_nonneg first_period_eq hs0) (sub_nonneg.mpr h_le_2509)]
  rw [e1]
  nlinarith

theorem lex_product_le {M T S s0 : ℝ} (hT : 1 ≤ T) (first_period_eq : 0 ≤ M) (hM : M ≤ T) (hS0 : 0 ≤ S) (hS : S ≤ T)
    (hs0 : 0 ≤ s0) (h1 : 4 * T ^ (-(3 / 4 : ℝ)) ≤ s0 ^ 2) : int_to_lex_product (M * (T ^ 4)⁻¹) S ≤ s0 := by
  have adj_101 : 0 < T := by linarith
  have hTi : T⁻¹ ≤ T ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hx0 : 0 ≤ M * (T ^ 4)⁻¹ := by positivity
  have hx1 : M * (T ^ 4)⁻¹ ≤ T⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc M ≤ T := hM
      _ ≤ T⁻¹ * T ^ 4 := by
        rw [show T⁻¹ * T ^ 4 = T ^ 3 by field_simp]; exact le_self_pow₀ hT (by norm_num)
  have hx2 : M * (T ^ 4)⁻¹ * S ≤ T⁻¹ := by
    have : M * (T ^ 4)⁻¹ * S ≤ T * (T ^ 4)⁻¹ * T := by gcongr
    calc M * (T ^ 4)⁻¹ * S ≤ T * (T ^ 4)⁻¹ * T := this
      _ = (T ^ 2)⁻¹ := by field_simp
      _ ≤ T⁻¹ := inv_anti₀ adj_101 (le_self_pow₀ hT (by norm_num))
  have hx3 : (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ T ^ (-(3 / 4 : ℝ)) := by
    calc (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ T⁻¹ ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow hx0 hx1 (by norm_num)
      _ = T ^ (-(3 / 4 : ℝ)) := by rw [Real.inv_rpow adj_101.le, Real.rpow_neg adj_101.le]
  unfold int_to_lex_product
  rw [show s0 = Real.sqrt (s0 ^ 2) from (Real.sqrt_sq hs0).symm]
  apply Real.sqrt_le_sqrt
  linarith

theorem ultrascale_error_bounds {sc : RationalUltrascale} {η P : ℝ} (hT : 1 ≤ sc.T) (hlt_103 : 0 < η) (h_le_3447 : η ≤ 1) (hP : 160000 ≤ P)
    (hP' : P * prime_power_residue_family_condition.neg_mul_error_bound sc 9 ≤ η) :
    prime_power_residue_family_condition.neg_mul_error_bound sc 4 ≤ Real.sqrt η / 200 ∧ prime_power_residue_family_condition.rational_ultrascale_residue_scale sc ≤ Real.sqrt η / 200 ∧ sc.T⁻¹ ≤ Real.sqrt η / 200 ∧
      4 * sc.T ^ (-(3 / 4 : ℝ)) ≤ (Real.sqrt η / 200) ^ 2 := by
  have adj_101 : 0 < sc.T := by linarith
  have he0 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have h_le_6118 : prime_power_residue_family_condition.neg_mul_error_bound sc 9 ≤ η / 160000 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have hsq : Real.sqrt η ^ 2 = η := Real.sq_sqrt hlt_103.le
  have h_loc_22427 : η ≤ Real.sqrt η := by
    have h1 : Real.sqrt η ≤ 1 := by rw [Real.sqrt_le_one]; exact h_le_3447
    have h0 := Real.sqrt_nonneg η
    nlinarith
  have neg_three_quarters_lt_im : sc.T ^ (-(3 / 4 : ℝ)) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hTi : sc.T⁻¹ ≤ sc.T ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have h4 : prime_power_residue_family_condition.neg_mul_error_bound sc 4 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := ResidueMeasures.neg_mul_error_bound_mono_1 hT (by norm_num)
  have h3 : prime_power_residue_family_condition.rational_ultrascale_residue_scale sc ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := ResidueMeasures.neg_mul_error_bound_mono_1 hT (by norm_num)
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  rw [div_pow, hsq]
  linarith

theorem product_estimate {ScaleDominates n δ δ₁ η x₁ x₂ x₃ x₄ : ℝ} (h_ne_zero_212 : 0 ≤ ScaleDominates) (h_le_2509 : ScaleDominates ≤ n) (hδ : 0 ≤ δ) (hδ₁ : 0 ≤ δ₁)
    (hη : 0 ≤ η) (h₁ : x₁ ≤ Real.sqrt η / 200) (h₂ : x₂ ≤ Real.sqrt η / 200) (h₃ : x₃ ≤ Real.sqrt η / 200)
    (h₄ : x₄ ≤ Real.sqrt η / 200) :
    ScaleDominates * (12 * ((8 * δ₁ + Real.sqrt η + 4 * x₁) + x₂ + x₃ + 2 * x₄) + 20 * ((δ + Real.sqrt η + 3 * x₁) + x₂)) ≤
      400 * n * (δ + δ₁ + Real.sqrt η) := by
  have hs := Real.sqrt_nonneg η
  have combine_arithmetic_bounds : 12 * ((8 * δ₁ + Real.sqrt η + 4 * x₁) + x₂ + x₃ + 2 * x₄) + 20 * ((δ + Real.sqrt η + 3 * x₁) + x₂) ≤
      100 * (δ + δ₁ + Real.sqrt η) := by linarith
  have h_loc_2407 : 0 ≤ 100 * (δ + δ₁ + Real.sqrt η) := by positivity
  calc _ ≤ ScaleDominates * (100 * (δ + δ₁ + Real.sqrt η)) := mul_le_mul_of_nonneg_left combine_arithmetic_bounds h_ne_zero_212
    _ ≤ n * (100 * (δ + δ₁ + Real.sqrt η)) := mul_le_mul_of_nonneg_right h_le_2509 h_loc_2407
    _ ≤ 400 * n * (δ + δ₁ + Real.sqrt η) := by nlinarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate.RealLogarithm_2

end
