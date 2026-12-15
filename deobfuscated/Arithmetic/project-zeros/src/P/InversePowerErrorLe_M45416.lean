module

public import Mathlib

@[expose] public section

noncomputable section
namespace com_125

theorem logarithmic_error_le {T β bounded_range_condition R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ bounded_range_condition) (h_loc_17465 : bounded_range_condition ≤ T) (hR : 1 ≤ R) :
    bounded_range_condition * (β * R) + 2000 * bounded_range_condition * (bounded_range_condition * (R + 2)) * Real.log (2 * (bounded_range_condition * (R + 2)) / (T ^ 200)⁻¹) ≤
      β * (36001 * T ^ 203 * R ^ 2) := by
  have adj_101 : 0 < T := by linarith
  have hS : 0 < T ^ 200 := pow_pos adj_101 200
  have hA : bounded_range_condition * (R + 2) ≤ 3 * T * R := by nlinarith
  have h_ne_zero_861 : 0 < bounded_range_condition * (R + 2) := by positivity
  have hle_124 : 0 ≤ Real.log (2 * (bounded_range_condition * (R + 2)) / (T ^ 200)⁻¹) := by
    rw [div_inv_eq_mul]
    apply Real.log_nonneg
    have : 1 ≤ T ^ 200 := one_le_pow₀ (by linarith)
    nlinarith
  have exh_100 : Real.log (2 * (bounded_range_condition * (R + 2)) / (T ^ 200)⁻¹) ≤ 6 * T ^ 201 * R := by
    rw [div_inv_eq_mul]
    refine (Real.log_le_self (by positivity)).trans ?_
    have h1 : T ^ 201 = T * T ^ 200 := by ring
    rw [h1]
    have := mul_le_mul_of_nonneg_right hA hS.le
    nlinarith
  have h2 : 2000 * bounded_range_condition * (bounded_range_condition * (R + 2)) * Real.log (2 * (bounded_range_condition * (R + 2)) / (T ^ 200)⁻¹) ≤
      2000 * T * (3 * T * R) * (6 * T ^ 201 * R) := by
    have h_mem_1609 : 2000 * bounded_range_condition * (bounded_range_condition * (R + 2)) ≤ 2000 * T * (3 * T * R) := by
      have := mul_le_mul h_loc_17465 hA h_ne_zero_861.le (by linarith)
      nlinarith
    exact mul_le_mul h_mem_1609 exh_100 hle_124 (by positivity)
  have h3 : bounded_range_condition * (β * R) ≤ T * (β * R) := mul_le_mul_of_nonneg_right h_loc_17465 (by positivity)
  have h4 : T * (β * R) ≤ β * (T ^ 203 * R ^ 2) := by
    have h_loc_10516 : T ≤ T ^ 203 := by
      calc T = T ^ 1 := (pow_one T).symm
        _ ≤ T ^ 203 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h_loc_4634 : R ≤ R ^ 2 := by nlinarith
    have := mul_le_mul h_loc_10516 h_loc_4634 (by linarith) (by positivity)
    nlinarith
  have h5 : 2000 * T * (3 * T * R) * (6 * T ^ 201 * R) ≤ β * (36000 * T ^ 203 * R ^ 2) := by
    have e : 2000 * T * (3 * T * R) * (6 * T ^ 201 * R) = 36000 * T ^ 203 * R ^ 2 := by ring
    rw [e]
    have : 0 ≤ 36000 * T ^ 203 * R ^ 2 := by positivity
    nlinarith
  nlinarith

theorem growth_bound_of_large_scale {T β bounded_range_condition R Λ : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ bounded_range_condition) (h_loc_17465 : bounded_range_condition ≤ T) (hR : 1 ≤ R)
    (hΛ : β * T ^ 810 * R ^ 3 ≤ Λ) :
    8 * (bounded_range_condition * (R + 2)) * bounded_range_condition ^ 3 * (bounded_range_condition * (β * R) + 2000 * bounded_range_condition * (bounded_range_condition * (R + 2)) *
      Real.log (2 * (bounded_range_condition * (R + 2)) / (T ^ 200)⁻¹)) / ((T ^ 200)⁻¹) ^ 3 ≤ Λ := by
  have adj_101 : 0 < T := by linarith
  have hA : bounded_range_condition * (R + 2) ≤ 3 * T * R := by nlinarith
  have combine_arithmetic_bounds := logarithmic_error_le hT hβ hN1 h_loc_17465 hR
  have size_le_theta_pow : bounded_range_condition ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by linarith) h_loc_17465 3
  rw [div_eq_mul_inv, inv_pow, inv_inv]
  have h_loc_2407 : 0 ≤ bounded_range_condition * (β * R) + 2000 * bounded_range_condition * (bounded_range_condition * (R + 2)) *
      Real.log (2 * (bounded_range_condition * (R + 2)) / (T ^ 200)⁻¹) := by
    have : 0 ≤ Real.log (2 * (bounded_range_condition * (R + 2)) / (T ^ 200)⁻¹) := by
      rw [div_inv_eq_mul]
      apply Real.log_nonneg
      have : 1 ≤ T ^ 200 := one_le_pow₀ (by linarith)
      have h1 : 1 ≤ bounded_range_condition * (R + 2) := by nlinarith
      nlinarith
    positivity
  have step : 8 * (bounded_range_condition * (R + 2)) * bounded_range_condition ^ 3 * (bounded_range_condition * (β * R) + 2000 * bounded_range_condition * (bounded_range_condition * (R + 2)) *
      Real.log (2 * (bounded_range_condition * (R + 2)) / (T ^ 200)⁻¹)) * (T ^ 200) ^ 3 ≤
      8 * (3 * T * R) * T ^ 3 * (β * (36001 * T ^ 203 * R ^ 2)) * (T ^ 200) ^ 3 := by
    gcongr
  refine step.trans (le_trans ?_ hΛ)
  have e : 8 * (3 * T * R) * T ^ 3 * (β * (36001 * T ^ 203 * R ^ 2)) * (T ^ 200) ^ 3 =
      864024 * (β * T ^ 807 * R ^ 3) := by ring
  have e2 : β * T ^ 810 * R ^ 3 = T ^ 3 * (β * T ^ 807 * R ^ 3) := by ring
  rw [e, e2]
  have h3 : (864024 : ℝ) ≤ T ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
    norm_num at this
    linarith
  have : 0 ≤ β * T ^ 807 * R ^ 3 := by positivity
  nlinarith

theorem inv_pow_eq_mul_inv_pow {T : ℝ} (hT : 0 < T) : (T ^ 190)⁻¹ = T ^ 10 * (T ^ 200)⁻¹ := by
  have : T ^ 200 = T ^ 190 * T ^ 10 := by ring
  rw [this, mul_inv]
  field_simp

theorem factorial_product_le_power {T : ℝ} (hT : 100 ≤ T) {k : ℕ} (hk : 3 ≤ k) : (864024 : ℝ) ≤ T ^ k := by
  have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
  have hk' : T ^ 3 ≤ T ^ k := pow_le_pow_right₀ (by linarith) hk
  norm_num at h3
  linarith

theorem inverse_power_error_le_2 {T bounded_range_condition : ℝ} (hT : 100 ≤ T) (h_loc_17465 : bounded_range_condition ≤ T) :
    bounded_range_condition * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ ≤ (T ^ 190)⁻¹ ∧ (T ^ 190)⁻¹ < 1 := by
  have adj_101 : 0 < T := by linarith
  have hu : 0 < (T ^ 200)⁻¹ := by positivity
  have hlo_156 := factorial_product_le_power hT (k := 10) (by norm_num)
  rw [inv_pow_eq_mul_inv_pow adj_101]
  refine ⟨?_, ?_⟩
  · have : bounded_range_condition * (T ^ 200)⁻¹ ≤ T * (T ^ 200)⁻¹ := mul_le_mul_of_nonneg_right h_loc_17465 hu.le
    have h1 : T + 1 ≤ T ^ 10 := by
      have h_loc_102 := factorial_product_le_power hT (k := 9) (by norm_num)
      have e : T ^ 10 = T * T ^ 9 := by ring
      rw [e]
      nlinarith
    nlinarith
  · rw [← inv_pow_eq_mul_inv_pow adj_101]
    apply inv_lt_one_of_one_lt₀
    have := factorial_product_le_power hT (k := 190) (by norm_num)
    linarith

theorem scale_error_bounds {T β fin_100 bounded_range_condition : ℝ} (hT : 100 ≤ T) (lie_103 : 0 ≤ bounded_range_condition) (h_loc_17465 : bounded_range_condition ≤ T) (hβ : T ^ 200 ≤ β)
    (h_measurable_7 : fin_100 ≤ β * T ^ 2) :
    41 * bounded_range_condition * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ ≤ 1 ∧
    4 * (fin_100 * (41 * bounded_range_condition * (T ^ 200)⁻¹ + (T ^ 200)⁻¹)) + 2 * fin_100 / T ^ 200 + 4 +
      fin_100 * (41 * bounded_range_condition * (T ^ 200)⁻¹ + (T ^ 200)⁻¹) ≤ β * (T ^ 190)⁻¹ := by
  have adj_101 : 0 < T := by linarith
  have hS : 0 < T ^ 200 := pow_pos adj_101 200
  have hu : 0 < (T ^ 200)⁻¹ := by positivity
  have h_subset_95 : (T ^ 200)⁻¹ * T ^ 200 = 1 := inv_mul_cancel₀ hS.ne'
  have h_ne_zero_1056 : 0 ≤ β := le_trans hS.le hβ
  have he : 41 * bounded_range_condition * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ ≤ 42 * T * (T ^ 200)⁻¹ := by
    have : bounded_range_condition * (T ^ 200)⁻¹ ≤ T * (T ^ 200)⁻¹ := mul_le_mul_of_nonneg_right h_loc_17465 hu.le
    nlinarith
  have he0 : 0 ≤ 41 * bounded_range_condition * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ := by positivity
  have hlo_156 := factorial_product_le_power hT (k := 10) (by norm_num)
  have combined_bound_eq : T ^ 3 * (T ^ 200)⁻¹ ≤ T ^ 10 * (T ^ 200)⁻¹ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) hu.le
  refine ⟨?_, ?_⟩
  · have h1 : 42 * T ≤ T ^ 200 := by
      have : 42 * T ≤ T ^ 2 := by nlinarith
      have : T ^ 2 ≤ T ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have := mul_le_mul_of_nonneg_right h1 hu.le
    rw [mul_inv_cancel₀ hS.ne'] at this
    linarith
  · rw [inv_pow_eq_mul_inv_pow adj_101, div_eq_mul_inv]
    have hA1 : fin_100 * (41 * bounded_range_condition * (T ^ 200)⁻¹ + (T ^ 200)⁻¹) ≤ β * T ^ 2 * (42 * T * (T ^ 200)⁻¹) :=
      mul_le_mul h_measurable_7 he he0 (by positivity)
    have hA2 : 2 * fin_100 * (T ^ 200)⁻¹ ≤ 2 * (β * T ^ 2) * (T ^ 200)⁻¹ := by gcongr
    have complex_derivative_eq : (4 : ℝ) ≤ 4 * β * (T ^ 200)⁻¹ := by
      have := mul_le_mul_of_nonneg_right hβ hu.le
      rw [mul_inv_cancel₀ hS.ne'] at this
      linarith
    have exists_mvpolynomial_of_bivariate : 210 * T ^ 3 + 2 * T ^ 2 + 4 ≤ T ^ 10 := by
      have h7 := factorial_product_le_power hT (k := 7) (by norm_num)
      have e : T ^ 10 = T ^ 7 * T ^ 3 := by ring
      have h23 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h13 : 1 ≤ T ^ 3 := one_le_pow₀ (by linarith)
      rw [e]
      nlinarith
    have hfin := mul_le_mul_of_nonneg_left exists_mvpolynomial_of_bivariate (by positivity : 0 ≤ β * (T ^ 200)⁻¹)
    have e1 : β * T ^ 2 * (42 * T * (T ^ 200)⁻¹) = 42 * (β * (T ^ 200)⁻¹) * T ^ 3 := by ring
    rw [e1] at hA1
    nlinarith

theorem tau_le_inv_pow_1 {T e τ : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1000 ≤ c) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹)
    (hτ : τ ≤ (e / T) ^ 4) : τ ≤ (T ^ 1000)⁻¹ := by
  have pol_110 : 1 ≤ T := by linarith
  have hc1 : (T ^ c)⁻¹ ≤ (T ^ 1000)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 hc)
  have h1 : (T ^ 1000)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)
  have he1 : e ≤ 1 := by linarith
  have hd : e / T ≤ e := div_le_self he0.le pol_110
  have h4 : (e / T) ^ 4 ≤ e ^ 4 := pow_le_pow_left₀ (by positivity) hd 4
  have h5 : e ^ 4 ≤ e := pow_le_of_le_one he0.le he1 (by norm_num)
  linarith

theorem scaled_width_le_inv_pow {T k Alg_100 rational_matrix_point_condition : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1000 ≤ c) (hk : k ≤ T ^ 61)
    (h_ne_zero_368 : 0 < Alg_100) (h_loc_7919 : Alg_100 * T ^ c ≤ rational_matrix_point_condition) : (k + 2) * Alg_100 / rational_matrix_point_condition ≤ 3 * (T ^ 939)⁻¹ := by
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  have hc' : T ^ 1000 ≤ T ^ c := pow_le_pow_right₀ pol_110 hc
  have lie_103 : 0 < rational_matrix_point_condition := lt_of_lt_of_le (by positivity) h_loc_7919
  rw [div_le_iff₀ lie_103]
  have wed_100 : (T ^ 939)⁻¹ * T ^ 939 = 1 := inv_mul_cancel₀ (by positivity)
  have hN' : Alg_100 * (T ^ 939 * T ^ 61) ≤ rational_matrix_point_condition := by
    have : T ^ 1000 = T ^ 939 * T ^ 61 := by ring
    rw [← this]
    exact le_trans (mul_le_mul_of_nonneg_left hc' h_ne_zero_368.le) h_loc_7919
  have height_cons_one_le_sum : 0 ≤ (T ^ 939)⁻¹ := by positivity
  have h1 := mul_le_mul_of_nonneg_left hN' height_cons_one_le_sum
  have e : (T ^ 939)⁻¹ * (Alg_100 * (T ^ 939 * T ^ 61)) = Alg_100 * T ^ 61 := by
    calc (T ^ 939)⁻¹ * (Alg_100 * (T ^ 939 * T ^ 61)) = ((T ^ 939)⁻¹ * T ^ 939) * (Alg_100 * T ^ 61) := by ring
      _ = Alg_100 * T ^ 61 := by rw [wed_100, one_mul]
  rw [e] at h1
  have h2 : k + 2 ≤ 3 * T ^ 61 := by
    have : 1 ≤ T ^ 61 := one_le_pow₀ pol_110
    linarith
  have := mul_le_mul_of_nonneg_right h2 h_ne_zero_368.le
  nlinarith

theorem combined_width_le_inv_pow {T τ w : ℝ} (hT : 100 ≤ T) (h_le_4907 : 0 ≤ τ) (hτ : τ ≤ (T ^ 1000)⁻¹) (hw : w ≤ 3 * (T ^ 939)⁻¹) :
    τ / 4 + (τ / 4 + w) ≤ (T ^ (4 * 200 + 4))⁻¹ := by
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  have h1 : (T ^ 1000)⁻¹ ≤ (T ^ 939)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by norm_num))
  have h2 : 4 * (T ^ 939)⁻¹ ≤ (T ^ (4 * 200 + 4))⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have e : T ^ 939 = T ^ 135 * T ^ (4 * 200 + 4) := by ring
    rw [e, mul_comm (T ^ 135), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have := factorial_product_le_power hT (k := 135) (by norm_num)
    linarith
  linarith

theorem rational_matrix_scale_bound {T ModularBranchData h_arg_3051 G Alg_100 rational_matrix_point_condition : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1000 ≤ c) (hP0 : 0 ≤ ModularBranchData)
    (h_loc_19448 : ModularBranchData ≤ h_arg_3051) (hG : 1 ≤ G) (h_loc_13687 : h_arg_3051 * G ≤ Alg_100) (h_loc_7919 : Alg_100 * T ^ c ≤ rational_matrix_point_condition) : ModularBranchData / rational_matrix_point_condition ≤ (T ^ 1000)⁻¹ := by
  have pol_110 : 1 ≤ T := by linarith
  have h_mem_1528 : 0 ≤ h_arg_3051 := le_trans hP0 h_loc_19448
  have hc' : T ^ 1000 ≤ T ^ c := pow_le_pow_right₀ pol_110 hc
  have hS : 0 < T ^ 1000 := by positivity
  have hN : ModularBranchData * T ^ 1000 ≤ rational_matrix_point_condition := by
    have a1 : ModularBranchData * T ^ 1000 ≤ h_arg_3051 * T ^ c := mul_le_mul h_loc_19448 hc' hS.le h_mem_1528
    have a2 : h_arg_3051 ≤ Alg_100 := le_trans (le_mul_of_one_le_right h_mem_1528 hG) h_loc_13687
    have a3 : h_arg_3051 * T ^ c ≤ Alg_100 * T ^ c := mul_le_mul_of_nonneg_right a2 (by positivity)
    linarith
  rcases hP0.lt_or_eq with hP | hP
  · have lie_103 : 0 < rational_matrix_point_condition := lt_of_lt_of_le (by positivity) hN
    rw [div_le_iff₀ lie_103, ← div_eq_inv_mul, le_div_iff₀ hS]
    linarith
  · rw [← hP, zero_div]
    positivity

theorem triple_height_bound {T β Λ : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hΛ : (β * T) ^ (3 * cH + 1000) ≤ Λ) :
    β * T ^ 810 * (T ^ cH) ^ 3 ≤ Λ := by
  have pol_110 : 1 ≤ T := by linarith
  refine le_trans ?_ hΛ
  rw [mul_pow, ← pow_mul]
  have h1 : β ≤ β ^ (3 * cH + 1000) := by
    calc β = β ^ 1 := (pow_one β).symm
      _ ≤ β ^ (3 * cH + 1000) := pow_le_pow_right₀ hβ (by omega)
  have h2 : T ^ 810 * T ^ (cH * 3) ≤ T ^ (3 * cH + 1000) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ pol_110 (by omega)
  have : 0 ≤ T ^ 810 * T ^ (cH * 3) := by positivity
  calc β * T ^ 810 * T ^ (cH * 3) = β * (T ^ 810 * T ^ (cH * 3)) := by ring
    _ ≤ β ^ (3 * cH + 1000) * T ^ (3 * cH + 1000) := mul_le_mul h1 h2 this (by positivity)

theorem coefficient_height_bound_1 {T β fin_100 : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (h_le_7560 : 0 ≤ fin_100) (h_measurable_7 : fin_100 ≤ β * T ^ 2) :
    fin_100 * (β * (36001 * T ^ 203 * (T ^ cH) ^ 2)) ≤ (β * T) ^ (3 * cH + 1000) := by
  have pol_110 : 1 ≤ T := by linarith
  have h0 : 0 ≤ β * (36001 * T ^ 203 * (T ^ cH) ^ 2) := by positivity
  refine le_trans (mul_le_mul_of_nonneg_right h_measurable_7 h0) ?_
  rw [mul_pow, ← pow_mul]
  have h1 : β ^ 2 ≤ β ^ (3 * cH + 1000) := pow_le_pow_right₀ hβ (by omega)
  have h5 := factorial_product_le_power hT (k := 5) (by norm_num)
  have h2 : 36001 * T ^ 205 * T ^ (cH * 2) ≤ T ^ (3 * cH + 1000) := by
    have e : T ^ (3 * cH + 1000) = T ^ 5 * T ^ 205 * T ^ (cH * 2) * T ^ (cH + 790) := by
      rw [← pow_add, ← pow_add, ← pow_add, show 5 + 205 + cH * 2 + (cH + 790) = 3 * cH + 1000 by omega]
    rw [e]
    have a : 1 ≤ T ^ (cH + 790) := one_le_pow₀ pol_110
    have b : 0 ≤ T ^ 205 * T ^ (cH * 2) := by positivity
    have c2 : 36001 * (T ^ 205 * T ^ (cH * 2)) ≤ T ^ 5 * (T ^ 205 * T ^ (cH * 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) b
    have curve_point_vanishing_of_fiber_hypotheses : T ^ 5 * (T ^ 205 * T ^ (cH * 2)) ≤ T ^ 5 * (T ^ 205 * T ^ (cH * 2)) * T ^ (cH + 790) :=
      le_mul_of_one_le_right (by positivity) a
    calc 36001 * T ^ 205 * T ^ (cH * 2) = 36001 * (T ^ 205 * T ^ (cH * 2)) := by ring
      _ ≤ _ := c2.trans curve_point_vanishing_of_fiber_hypotheses
      _ = T ^ 5 * T ^ 205 * T ^ (cH * 2) * T ^ (cH + 790) := by ring
  have e2 : β * T ^ 2 * (β * (36001 * T ^ 203 * T ^ (cH * 2))) = β ^ 2 * (36001 * T ^ 205 * T ^ (cH * 2)) := by
    ring
  rw [e2]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

end com_125
