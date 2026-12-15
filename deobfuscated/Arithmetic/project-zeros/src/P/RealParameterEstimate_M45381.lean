module
public import P.ScaleErrorLeFourthPow_M42569

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.RealLogarithm_3.Base

variable {T h Y h_arg_11094 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y h_arg_11094 Θ η s c K n)
include b

theorem real_parameter_estimate {R₀ a ρ rr o C₁ : ℝ} (ha : a = 7 / 5 * h) (h_le_5827 : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ)
    (hR₀ : R₀ ≤ a * ρ * (12 * K * Θ ^ 4) + 3) (h_lt_1281 : 0 ≤ rr) (h_loc_5812 : rr ≤ h_arg_11094) (h_le_1001 : 0 ≤ o) (h_le_1058 : o ≤ 1)
    (hC₁ : |C₁| ≤ K) : R₀ / (a * ρ) + C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1) ≤ Θ ^ 6 := by
  subst ha
  have hT := b.hundred_le_thirtieth_power
  have adj_101 := b.scale_pos
  have polynomial_relation_iff : T ^ 2 ≤ T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_loc_18083 : 100 * T ≤ h := by linarith [b.scale_pow_le_2, mul_le_mul_of_nonneg_right hT adj_101.le]
  have h_le_2139 : h * 1 ≤ h * ρ := mul_le_mul_of_nonneg_left h_le_5827 (by linarith)
  have hpos : 0 < 7 / 5 * h * ρ := by nlinarith
  have hinv : 1 / (7 / 5 * h * ρ) ≤ 1 / (2 * T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h_loc_15051 : 1 / (2 * T) = T⁻¹ / 2 := by ring
  have hΘ := b.hundred_le_theta
  have h_le_5374 : 2 * K ^ 2 ≤ Θ := by linarith [b.quadratic_le_constant, b.truncated_cubic_coefficient_le, b.theta_lower_bound, sq_nonneg K]
  have hr1 : 0 ≤ rr + 1 := by linarith
  have exc_101 := Real.sqrt_nonneg (rr + 1)
  have height_pair_one := Real.sq_sqrt hr1
  have hK0 : 0 ≤ K := by linarith [b.one_le_parameter_1]
  have h_le_1872 : K * Real.sqrt (rr + 1) ≤ Θ := by
    by_contra hc
    push_neg at hc
    have hm := mul_lt_mul'' hc hc (by linarith) (by linarith)
    have e : K * Real.sqrt (rr + 1) * (K * Real.sqrt (rr + 1)) = K ^ 2 * Real.sqrt (rr + 1) ^ 2 := by ring
    rw [height_pair_one] at e
    have hA : K ^ 2 * (rr + 1) ≤ K ^ 2 * (2 * Θ) :=
      mul_le_mul_of_nonneg_left (by linarith [b.theta_lower_bound]) (sq_nonneg K)
    have hB : 2 * K ^ 2 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right h_le_5374 (by linarith)
    nlinarith
  have h_loc_20126 : 0 ≤ T⁻¹ := inv_nonneg.mpr adj_101.le
  have h_loc_24386 : 0 ≤ Real.sqrt (rr + 1) * o + T⁻¹ := by positivity
  have hC : C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1) ≤ K * (Real.sqrt (rr + 1) * o + T⁻¹ + 1) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by linarith)).trans
      (mul_le_mul_of_nonneg_right hC₁ (by linarith))
  have h_le_7421 : T⁻¹ ≤ 1 := by
    nlinarith [mul_inv_cancel₀ (ne_of_gt adj_101), mul_nonneg (by linarith : (0 : ℝ) ≤ T - 1) h_loc_20126]
  have h_le_3728 : K * Real.sqrt (rr + 1) * o ≤ Θ * o := mul_le_mul_of_nonneg_right h_le_1872 h_le_1001
  have h_le_363 : K * T⁻¹ ≤ K * 1 := mul_le_mul_of_nonneg_left h_le_7421 hK0
  have h3 : 3 ≤ 7 / 5 * h * ρ := by nlinarith
  have hR : R₀ / (7 / 5 * h * ρ) ≤ 12 * K * Θ ^ 4 + 1 := by
    rw [div_le_iff₀ hpos]; nlinarith
  have h_le_4362 : K * Θ ^ 4 ≤ Θ * Θ ^ 4 := mul_le_mul_of_nonneg_right b.index_le_theta (by positivity)
  have h_le_1837 : Θ ≤ Θ ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have h_lt_382 : 16 * Θ ^ 5 ≤ Θ * Θ ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have integral_polynomial_hypothesis_of_aux_conditions : Θ * Θ ^ 4 = Θ ^ 5 := by ring
  have eval_zero_combination_eq_sq : Θ * Θ ^ 5 = Θ ^ 6 := by ring
  nlinarith [b.index_le_theta]

theorem sqrt_error_le_2 {a ρ rr o C₁ : ℝ} (ha : a = 7 / 5 * h) (h_le_5827 : 1 ≤ ρ) (h_lt_1281 : 0 ≤ rr) (h_loc_5812 : rr ≤ h_arg_11094)
    (h_le_1001 : 0 ≤ o) (hC₁ : |C₁| ≤ K) :
    C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (a * ρ)) ≤ Θ * o + T ^ (-(9 / 10 : ℝ)) := by
  subst ha
  have hT := b.hundred_le_thirtieth_power
  have adj_101 := b.scale_pos
  have polynomial_relation_iff : T ^ 2 ≤ T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_loc_18083 : 100 * T ≤ h := by linarith [b.scale_pow_le_2, mul_le_mul_of_nonneg_right hT adj_101.le]
  have h_le_2139 : h * 1 ≤ h * ρ := mul_le_mul_of_nonneg_left h_le_5827 (by linarith)
  have hpos : 0 < 7 / 5 * h * ρ := by nlinarith
  have hinv : 1 / (7 / 5 * h * ρ) ≤ 1 / (2 * T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h_loc_15051 : 1 / (2 * T) = T⁻¹ / 2 := by ring
  have hΘ := b.hundred_le_theta
  have h_le_5374 : 2 * K ^ 2 ≤ Θ := by linarith [b.quadratic_le_constant, b.truncated_cubic_coefficient_le, b.theta_lower_bound, sq_nonneg K]
  have hr1 : 0 ≤ rr + 1 := by linarith
  have exc_101 := Real.sqrt_nonneg (rr + 1)
  have height_pair_one := Real.sq_sqrt hr1
  have hK0 : 0 ≤ K := by linarith [b.one_le_parameter_1]
  have h_le_1872 : K * Real.sqrt (rr + 1) ≤ Θ := by
    by_contra hc
    push_neg at hc
    have hm := mul_lt_mul'' hc hc (by linarith) (by linarith)
    have e : K * Real.sqrt (rr + 1) * (K * Real.sqrt (rr + 1)) = K ^ 2 * Real.sqrt (rr + 1) ^ 2 := by ring
    rw [height_pair_one] at e
    have hA : K ^ 2 * (rr + 1) ≤ K ^ 2 * (2 * Θ) :=
      mul_le_mul_of_nonneg_left (by linarith [b.theta_lower_bound]) (sq_nonneg K)
    have hB : 2 * K ^ 2 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right h_le_5374 (by linarith)
    nlinarith
  have h_loc_20126 : 0 ≤ T⁻¹ := inv_nonneg.mpr adj_101.le
  have h_loc_24386 : 0 ≤ Real.sqrt (rr + 1) * o + T⁻¹ := by positivity
  have hC : C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (7 / 5 * h * ρ)) ≤
      K * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (7 / 5 * h * ρ)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hC₁ (by positivity))
  have h_le_3728 : K * Real.sqrt (rr + 1) * o ≤ Θ * o := mul_le_mul_of_nonneg_right h_le_1872 h_le_1001
  have h_le_8262 : K * (1 / (7 / 5 * h * ρ)) ≤ K * (T⁻¹ / 2) := mul_le_mul_of_nonneg_left (hinv.trans h_loc_15051.le) hK0
  have hs : Θ ≤ s := by simpa using b.theta_pow_le_scale_2 (k := 1) (by norm_num)
  have det_eq_weight_two_minor : s ≤ s ^ 10000 := b.le_pow_of_one_le (by norm_num)
  have h_le_7763 : s ^ 10000 = T ^ (1 / 10 : ℝ) := by rw [b.local_growth_norm_rpow]; norm_num
  have h_le_7609 : 2 * K ≤ Θ := by nlinarith [b.quadratic_le_constant, b.truncated_cubic_coefficient_le, b.theta_lower_bound, b.one_le_parameter_1]
  have h_le_2213 : 2 * K * T⁻¹ ≤ T ^ (1 / 10 : ℝ) * T⁻¹ :=
    mul_le_mul_of_nonneg_right (by linarith) h_loc_20126
  have ten_101 : T ^ (-(9 / 10 : ℝ)) = T ^ (1 / 10 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add adj_101]; norm_num
  have eK : K * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (7 / 5 * h * ρ)) =
      K * Real.sqrt (rr + 1) * o + K * T⁻¹ + K * (1 / (7 / 5 * h * ρ)) := by ring
  have common_divisor_coordinates : K * (T⁻¹ / 2) = K * T⁻¹ / 2 := by ring
  have h_le_7543 : 0 ≤ K * T⁻¹ := mul_nonneg hK0 h_loc_20126
  rw [ten_101]
  linarith

theorem two_div_product_le_inv {a ρ : ℝ} (ha : a = 7 / 5 * h) (h_le_5827 : 1 ≤ ρ) : 2 / (a * ρ) ≤ T⁻¹ := by
  subst ha
  have hT := b.hundred_le_thirtieth_power
  have adj_101 := b.scale_pos
  have polynomial_relation_iff : T ^ 2 ≤ T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_loc_18083 : 100 * T ≤ h := by linarith [b.scale_pow_le_2, mul_le_mul_of_nonneg_right hT adj_101.le]
  have h_le_2139 : h * 1 ≤ h * ρ := mul_le_mul_of_nonneg_left h_le_5827 (by linarith)
  have hpos : 0 < 7 / 5 * h * ρ := by nlinarith
  have hinv : 1 / (7 / 5 * h * ρ) ≤ 1 / (2 * T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h_loc_15051 : 1 / (2 * T) = T⁻¹ / 2 := by ring
  calc 2 / (7 / 5 * h * ρ) = 2 * (1 / (7 / 5 * h * ρ)) := by ring
    _ ≤ 2 * (T⁻¹ / 2) := by linarith
    _ = T⁻¹ := by ring

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.RealLogarithm_3.Base
