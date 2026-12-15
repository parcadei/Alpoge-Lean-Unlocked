module
public import P.ScaleErrorLeFourthPow_M42569

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.RealLogarithm_3.Base

variable {T h Y h_arg_11094 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y h_arg_11094 Θ η s c K n)
include b

theorem log_term_add_twice_radius_le {C₂ rr : ℝ} (hC₂ : |C₂| ≤ K) (h_loc_5812 : rr ≤ h_arg_11094) : C₂ * Real.log T + 2 * rr ≤ 3 * Θ := by
  have hL := b.one_le_log_scale
  have h1 : C₂ * Real.log T ≤ K * Real.log T :=
    mul_le_mul_of_nonneg_right ((le_abs_self C₂).trans hC₂) (by linarith)
  have h2 := b.mul_log_le_index
  have h3 := b.scale_error_le_fourth_pow
  have h4 := b.theta_lower_bound
  linarith

theorem logarithmic_parameter_bound_2 {C₂ field_condition_of_matrix_valuation h_loc_14860 r rr o : ℝ} (hC₂ : |C₂| ≤ K) (h_loc_102 : Θ ^ 100 * field_condition_of_matrix_valuation ≤ η) (h_loc_18332 : h_loc_14860 ≤ field_condition_of_matrix_valuation) (h_arg_8140 : 0 ≤ h_loc_14860)
    (hr0 : 0 ≤ r) (hr : r ≤ n) (h_lt_1281 : 0 ≤ rr) (h_loc_5812 : rr ≤ h_arg_11094) (h_le_1001 : 0 ≤ o) (h_le_8337 : o ≤ T ^ (-(1 / 2 : ℝ))) :
    C₂ * h_loc_14860 + C₂ * η * Real.sqrt (r * h_arg_11094) + C₂ * Real.sqrt (rr + 1) * o + C₂ * T⁻¹ ≤ Real.sqrt η := by
  have hCK : C₂ ≤ K := (le_abs_self C₂).trans hC₂
  have hK1 := b.one_le_parameter_1
  have h_mem_2028 := b.hundred_le
  have h_le_881 := b.theta_lower_bound
  have hη := b.inv_sq_pos
  have hT := b.scale_pos
  have t1 : C₂ * h_loc_14860 ≤ Real.sqrt η / 100 :=
    (mul_le_mul_of_nonneg_right hCK h_arg_8140).trans (b.mul_error_le_sqrt h_loc_102 h_loc_18332 h_arg_8140)
  have h_le_7972 : Real.sqrt (r * h_arg_11094) ≤ h_arg_11094 := by
    rw [Real.sqrt_le_left (by linarith)]
    have : r ≤ h_arg_11094 := hr.trans b.scale_error_le_fourth_pow
    nlinarith
  have t2 : C₂ * η * Real.sqrt (r * h_arg_11094) ≤ Real.sqrt η / 100 := by
    have hs0 : 0 ≤ Real.sqrt (r * h_arg_11094) := Real.sqrt_nonneg _
    calc C₂ * η * Real.sqrt (r * h_arg_11094) ≤ K * η * Real.sqrt (r * h_arg_11094) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hη.le) hs0
      _ ≤ K * η * h_arg_11094 := mul_le_mul_of_nonneg_left h_le_7972 (by positivity)
      _ ≤ Real.sqrt η / 100 := b.scaled_error_le_sqrt_div
  have h_mem_894 : 0 ≤ T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hT.le _
  have h_le_7863 : Real.sqrt (rr + 1) ≤ Θ := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have matrix_submodule_bound_combined : C₂ * Real.sqrt (rr + 1) * o ≤ Real.sqrt η / 100 := by
    have hs0 : 0 ≤ Real.sqrt (rr + 1) := Real.sqrt_nonneg _
    have hx : K * Real.sqrt (rr + 1) ≤ K * Θ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      nlinarith
    calc C₂ * Real.sqrt (rr + 1) * o ≤ K * Real.sqrt (rr + 1) * o :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hs0) h_le_1001
      _ ≤ K * Real.sqrt (rr + 1) * T ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h_le_8337 (by positivity)
      _ ≤ Real.sqrt η / 100 := b.inverse_sqrt_error_bound hx
  have integral_base_of_positive_level : C₂ * T⁻¹ ≤ Real.sqrt η / 100 := by
    have hx : K ≤ K * Θ ^ 2 := by
      have : (1 : ℝ) ≤ Θ ^ 2 := one_le_pow₀ (by linarith)
      nlinarith
    calc C₂ * T⁻¹ ≤ K * T⁻¹ := mul_le_mul_of_nonneg_right hCK (inv_nonneg.mpr hT.le)
      _ ≤ K * T ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left b.inv_le_rpow_neg_half (by linarith)
      _ ≤ Real.sqrt η / 100 := b.inverse_sqrt_error_bound hx
  have : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.RealLogarithm_3.Base
