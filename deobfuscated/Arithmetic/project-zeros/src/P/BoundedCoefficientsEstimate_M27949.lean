module
public import P.ScaleErrorLeFourthPow_M42569

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.RealLogarithm_3.Base

variable {T h Y h_arg_11094 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y h_arg_11094 Θ η s c K n)
include b

theorem bounded_coefficients_estimate {C₄ field_condition_of_matrix_valuation differential_control_of_integrality r rr o : ℝ} (h_loc_13704 : |C₄| ≤ K) (h_loc_102 : Θ ^ 100 * field_condition_of_matrix_valuation ≤ η) (h_le_5977 : differential_control_of_integrality ≤ field_condition_of_matrix_valuation) (h_arg_10315 : 0 ≤ differential_control_of_integrality)
    (hr0 : 0 ≤ r) (hr : r ≤ n) (h_lt_1281 : 0 ≤ rr) (h_loc_5812 : rr ≤ h_arg_11094) (h_le_1001 : 0 ≤ o) (h_le_8337 : o ≤ T ^ (-(1 / 2 : ℝ))) :
    C₄ * differential_control_of_integrality + C₄ * η * Real.sqrt (r * h_arg_11094) + C₄ * Real.sqrt (rr + 1) * o + C₄ * T⁻¹ +
        C₄ * (rr + 1) * (T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
          Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ))) ≤ Real.sqrt η := by
  have hT := b.scale_pos
  have pol_110 : (1 : ℝ) ≤ T := by linarith [b.hundred_le_thirtieth_power]
  have hK := b.one_le_parameter_1
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hΘ := b.hundred_le_theta
  have h_mem_2028 := b.hundred_le
  have h_le_881 := b.theta_lower_bound
  have hCK : C₄ ≤ K := (le_abs_self C₄).trans h_loc_13704
  have h_le_3152 : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have h_ne_zero_861 : 0 ≤ T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hT.le _
  have t1 : C₄ * differential_control_of_integrality ≤ Real.sqrt η / 100 :=
    (mul_le_mul_of_nonneg_right hCK h_arg_10315).trans (b.mul_error_le_sqrt h_loc_102 h_le_5977 h_arg_10315)
  have hsr : Real.sqrt (r * h_arg_11094) ≤ h_arg_11094 := by
    rw [Real.sqrt_le_left (by linarith)]
    have h_loc_3961 : r ≤ h_arg_11094 := hr.trans b.scale_error_le_fourth_pow
    nlinarith
  have t2 : C₄ * η * Real.sqrt (r * h_arg_11094) ≤ Real.sqrt η / 100 := by
    have h1 : C₄ * η ≤ K * η := mul_le_mul_of_nonneg_right hCK b.inv_sq_pos.le
    have h2 : C₄ * η * Real.sqrt (r * h_arg_11094) ≤ K * η * h_arg_11094 :=
      mul_le_mul h1 hsr (Real.sqrt_nonneg _) (mul_nonneg hK0 b.inv_sq_pos.le)
    exact h2.trans b.scaled_error_le_sqrt_div
  have matrix_submodule_bound_combined : C₄ * Real.sqrt (rr + 1) * o ≤ Real.sqrt η / 100 := by
    have hs1 : Real.sqrt (rr + 1) ≤ rr + 1 := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h1 : C₄ * Real.sqrt (rr + 1) ≤ K * Real.sqrt (rr + 1) :=
      mul_le_mul_of_nonneg_right hCK (Real.sqrt_nonneg _)
    have h2 : C₄ * Real.sqrt (rr + 1) * o ≤ K * Real.sqrt (rr + 1) * T ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul h1 h_le_8337 h_le_1001 (mul_nonneg hK0 (Real.sqrt_nonneg _))
    have rea_104 : rr + 1 ≤ Θ ^ 2 := by nlinarith
    have hx : K * Real.sqrt (rr + 1) ≤ K * Θ ^ 2 := mul_le_mul_of_nonneg_left (hs1.trans rea_104) hK0
    exact h2.trans (b.inverse_sqrt_error_bound hx)
  have integral_base_of_positive_level : C₄ * T⁻¹ ≤ Real.sqrt η / 100 := by
    have h1 : C₄ * T⁻¹ ≤ K * T ^ (-(1 / 2 : ℝ)) := mul_le_mul hCK b.inv_le_rpow_neg_half (inv_nonneg.2 hT.le) hK0
    have hx : K ≤ K * Θ ^ 2 := le_mul_of_one_le_right hK0 (one_le_pow₀ (by linarith))
    exact h1.trans (b.inverse_sqrt_error_bound hx)
  have h_loc_784 : (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) = T ^ (-(9 / 4 : ℝ)) := by
    rw [← Real.rpow_mul hT.le]; norm_num
  have complex_linear_part_basis : T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ) = T ^ (-(2999 / 1000 : ℝ)) := by
    rw [← Real.rpow_add hT]; norm_num
  have p1 : T ^ (-(9 / 4 : ℝ)) ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have p2 : T ^ (-(2999 / 1000 : ℝ)) ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have e2 : T ^ (-2 : ℝ) = T ^ (-1 : ℝ) * T ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hT]; norm_num
  have hm0 : 0 ≤ T ^ (-1 : ℝ) := Real.rpow_nonneg hT.le _
  have hsq : Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ)) ≤
      2 * T ^ (-1 : ℝ) := by
    rw [h_loc_784, complex_linear_part_basis]
    calc Real.sqrt (3 * T ^ (-(9 / 4 : ℝ)) + T ^ (-(2999 / 1000 : ℝ)))
        ≤ Real.sqrt ((2 * T ^ (-1 : ℝ)) * (2 * T ^ (-1 : ℝ))) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * T ^ (-1 : ℝ) := Real.sqrt_mul_self (mul_nonneg (by norm_num) hm0)
  have h_loc_12028 : T ^ (1 / 100 : ℝ) * (2 * T ^ (-1 : ℝ)) = 2 * T ^ (-(99 / 100 : ℝ)) := by
    rw [mul_left_comm, ← Real.rpow_add hT]; norm_num
  have projection_eq_of_bracket_eq_zero : T ^ (-(99 / 100 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hb : T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
      Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ)) ≤
      3 * T ^ (-(1 / 2 : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hT.le (1 / 100 : ℝ))
    linarith
  have analytic_polynomial_condition_of_special_linear : 0 ≤ T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
      Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ)) :=
    add_nonneg h_ne_zero_861 (mul_nonneg (Real.rpow_nonneg hT.le _) (Real.sqrt_nonneg _))
  have valuation_of_lie_reduction_1 : C₄ * (rr + 1) * (T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
      Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ))) ≤
      Real.sqrt η / 100 := by
    have h1 : C₄ * (rr + 1) ≤ K * (rr + 1) := mul_le_mul_of_nonneg_right hCK (by linarith)
    have h2 := mul_le_mul h1 hb analytic_polynomial_condition_of_special_linear (mul_nonneg hK0 (by linarith))
    have h3 : (rr + 1) * 3 ≤ Θ ^ 2 := by nlinarith
    have hx : K * (rr + 1) * 3 ≤ K * Θ ^ 2 := by
      calc K * (rr + 1) * 3 = K * ((rr + 1) * 3) := by ring
        _ ≤ K * Θ ^ 2 := mul_le_mul_of_nonneg_left h3 hK0
    calc _ ≤ K * (rr + 1) * (3 * T ^ (-(1 / 2 : ℝ))) := h2
      _ = K * (rr + 1) * 3 * T ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ Real.sqrt η / 100 := b.inverse_sqrt_error_bound hx
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.RealLogarithm_3.Base
