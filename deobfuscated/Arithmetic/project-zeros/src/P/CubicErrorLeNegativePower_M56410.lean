module

public import Mathlib

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.WeightCutoffs

theorem cubic_error_le_negative_power {T Θ o N₃ N₄ : ℝ} (hT : 100 ≤ T) (hΘ : 100 ≤ Θ) (theta_pow_le_scale_1 : Θ ^ 602000 ≤ T) (ho : 0 ≤ o)
    (ho' : o ≤ T ^ (-(3 / 5 : ℝ))) (hN₃ : 1 ≤ N₃) (h_arg_11455 : N₃ ≤ Θ ^ 301) (h_arg_8395 : 1 ≤ N₄) :
    Θ ^ 3 * o + T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧ N₃ ≤ T ^ (1 / 2000 : ℝ) ∧
      Real.sqrt N₃ * (Θ ^ 3 * o + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧
      Real.sqrt N₄ * (Real.sqrt N₃ * (Θ ^ 3 * o + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ))) +
          T ^ (-(9 / 10 : ℝ)) ≤ Θ ^ 100 * Real.sqrt (N₃ * N₄) * (o + T ^ (-(9 / 10 : ℝ))) := by
  have adj_101 : 0 < T := by linarith
  have h_le_5806 : 1 ≤ Θ := by linarith
  set u : ℝ := T ^ (-(1 / 10 : ℝ)) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos adj_101 _
  have hu1 : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have ten_101 : ∀ k : ℕ, T ^ (-((k : ℝ) / 10)) = u ^ k := by
    intro k
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    congr 1
    ring
  have h5 : T ^ (-(1 / 2 : ℝ)) = u ^ 5 := by rw [← ten_101 5]; norm_num
  have abv_100 : T ^ (-(3 / 5 : ℝ)) = u ^ 6 := by rw [← ten_101 6]; norm_num
  have h_loc_102 : T ^ (-(9 / 10 : ℝ)) = u ^ 9 := by rw [← ten_101 9]; norm_num
  have hlo_156 : u ^ 10 * T = 1 := by
    rw [← ten_101 10]
    have e : (-(((10 : ℕ) : ℝ) / 10)) = -1 := by norm_num
    rw [e, Real.rpow_neg_one, inv_mul_cancel₀ adj_101.ne']
  set a : ℝ := Θ ^ 154 * u with h_arg_1638
  have ha0 : 0 ≤ a := by positivity
  have ha : a ≤ 1 / 4 := by
    have hb : Θ ^ 1540 * 4 ^ 10 ≤ T := by
      calc Θ ^ 1540 * 4 ^ 10 ≤ Θ ^ 1540 * Θ ^ 10 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ (by norm_num) (by linarith) 10
        _ = Θ ^ 1550 := by ring
        _ ≤ Θ ^ 602000 := pow_le_pow_right₀ h_le_5806 (by norm_num)
        _ ≤ T := theta_pow_le_scale_1
    have e : a ^ 10 * T = Θ ^ 1540 * (u ^ 10 * T) := by rw [h_arg_1638]; ring
    rw [hlo_156, mul_one] at e
    have h1 : (a ^ 10 * 4 ^ 10) * T ≤ 1 * T := by
      have : (a ^ 10 * 4 ^ 10) * T = (a ^ 10 * T) * 4 ^ 10 := by ring
      rw [this, e]
      linarith
    have h2 : a ^ 10 * 4 ^ 10 ≤ 1 := le_of_mul_le_mul_right h1 adj_101
    have h3 : a ^ 10 ≤ (1 / 4) ^ 10 := by
      have : ((1 : ℝ) / 4) ^ 10 = 1 / 4 ^ 10 := by norm_num
      rw [this, le_div_iff₀ (by positivity)]
      exact h2
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h3
  have h_lt_332 : u ^ 4 ≤ u := pow_le_of_le_one hu0.le hu1 (by norm_num)
  have h_le_5124 : u ≤ a := by
    rw [h_arg_1638]
    exact le_mul_of_one_le_left hu0.le (one_le_pow₀ h_le_5806)
  have h_loc_3391 : Θ ^ 3 * u ≤ a := by
    rw [h_arg_1638]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_le_5806 (by norm_num)) hu0.le
  have h_le_3923 : Θ ^ 151 * u ^ 4 ≤ a := by
    rw [h_arg_1638]
    exact mul_le_mul (pow_le_pow_right₀ h_le_5806 (by norm_num)) h_lt_332 (by positivity) (by positivity)
  rw [abv_100] at ho'
  rw [h5, h_loc_102]
  have h_le_1313 : 0 ≤ u ^ 5 := by positivity
  have p1 : Θ ^ 3 * o ≤ Θ ^ 3 * u ^ 6 := mul_le_mul_of_nonneg_left ho' (by positivity)
  have bracket_quadratic_form_le : Θ ^ 3 * u ^ 6 ≤ (1 / 4) * u ^ 5 := by
    have : Θ ^ 3 * u ^ 6 = (Θ ^ 3 * u) * u ^ 5 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (h_loc_3391.trans ha) h_le_1313
  have definable_formula_exists_arrays : u ^ 9 ≤ (1 / 4) * u ^ 5 := by
    have : u ^ 9 = u ^ 4 * u ^ 5 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right ((h_lt_332.trans h_le_5124).trans ha) h_le_1313
  have h_le_7763 : Real.sqrt N₃ ≤ Θ ^ 151 := by
    have h := Real.sqrt_le_sqrt (show N₃ ≤ (Θ ^ 151) ^ 2 by
      calc N₃ ≤ Θ ^ 301 := h_arg_11455
        _ ≤ Θ ^ 302 := pow_le_pow_right₀ h_le_5806 (by norm_num)
        _ = (Θ ^ 151) ^ 2 := by ring)
    rwa [Real.sqrt_sq (by positivity)] at h
  have h_le_1001 : 0 ≤ Θ ^ 3 * o + u ^ 9 := by positivity
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ Θ ^ 602000) theta_pow_le_scale_1 (by norm_num : (0 : ℝ) ≤ 1 / 2000)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      show ((602000 : ℕ) : ℝ) * (1 / 2000) = ((301 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    linarith
  · have r1 : Real.sqrt N₃ * (Θ ^ 3 * o + u ^ 9) ≤ Θ ^ 151 * (Θ ^ 3 * u ^ 6 + u ^ 9) :=
      mul_le_mul h_le_7763 (by linarith) h_le_1001 (by positivity)
    have r2 : Θ ^ 151 * (Θ ^ 3 * u ^ 6 + u ^ 9) = (Θ ^ 154 * u) * u ^ 5 + (Θ ^ 151 * u ^ 4) * u ^ 5 := by ring
    have add_le_mul_add_div : (Θ ^ 154 * u) * u ^ 5 ≤ (1 / 4) * u ^ 5 := mul_le_mul_of_nonneg_right ha h_le_1313
    have mul_pow_add_sq_le : (Θ ^ 151 * u ^ 4) * u ^ 5 ≤ (1 / 4) * u ^ 5 := mul_le_mul_of_nonneg_right (h_le_3923.trans ha) h_le_1313
    linarith
  · set b : ℝ := u ^ 9 with h_arg_11181
    have hb : 0 ≤ b := by positivity
    have h3 : 1 ≤ Real.sqrt N₃ := Real.one_le_sqrt.mpr hN₃
    have h4 : 1 ≤ Real.sqrt N₄ := Real.one_le_sqrt.mpr h_arg_8395
    rw [Real.sqrt_mul (by linarith : (0 : ℝ) ≤ N₃)]
    set cubic_parameter_bound := Real.sqrt N₃
    set delta_le_initial_mul_pow_two := Real.sqrt N₄
    have hP : 1 ≤ cubic_parameter_bound * delta_le_initial_mul_pow_two := one_le_mul_of_one_le_of_one_le h3 h4
    have h_le_4468 : delta_le_initial_mul_pow_two ≤ cubic_parameter_bound * delta_le_initial_mul_pow_two := le_mul_of_one_le_left (by linarith) h3
    have h_loc_7234 : Θ ^ 3 ≤ Θ ^ 100 := pow_le_pow_right₀ h_le_5806 (by norm_num)
    have h_loc_2083 : (3 : ℝ) ≤ Θ ^ 100 := le_trans (by linarith) (le_self_pow₀ h_le_5806 (by norm_num))
    have s1 : (cubic_parameter_bound * delta_le_initial_mul_pow_two) * (Θ ^ 3 * o) ≤ (cubic_parameter_bound * delta_le_initial_mul_pow_two) * (Θ ^ 100 * o) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_loc_7234 ho) (by positivity)
    have s2 : delta_le_initial_mul_pow_two * b ≤ (cubic_parameter_bound * delta_le_initial_mul_pow_two) * b := mul_le_mul_of_nonneg_right h_le_4468 hb
    have mul_vec_eq_zero_of_det_ne_zero : b ≤ (cubic_parameter_bound * delta_le_initial_mul_pow_two) * b := le_mul_of_one_le_left hb hP
    have determinant_product_equations_of_pos : 3 * ((cubic_parameter_bound * delta_le_initial_mul_pow_two) * b) ≤ Θ ^ 100 * ((cubic_parameter_bound * delta_le_initial_mul_pow_two) * b) := mul_le_mul_of_nonneg_right h_loc_2083 (by positivity)
    have e1 : delta_le_initial_mul_pow_two * (cubic_parameter_bound * (Θ ^ 3 * o + b) + b) + b = (cubic_parameter_bound * delta_le_initial_mul_pow_two) * (Θ ^ 3 * o) + (cubic_parameter_bound * delta_le_initial_mul_pow_two) * b + delta_le_initial_mul_pow_two * b + b := by ring
    have e2 : Θ ^ 100 * (cubic_parameter_bound * delta_le_initial_mul_pow_two) * (o + b) = (cubic_parameter_bound * delta_le_initial_mul_pow_two) * (Θ ^ 100 * o) + Θ ^ 100 * ((cubic_parameter_bound * delta_le_initial_mul_pow_two) * b) := by ring
    rw [e1, e2]
    linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.WeightCutoffs
