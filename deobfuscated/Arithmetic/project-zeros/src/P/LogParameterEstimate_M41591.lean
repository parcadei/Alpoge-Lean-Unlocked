module
public import P.ScaleErrorLeFourthPow_M42569

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.RealLogarithm_3.Base

variable {T h Y h_arg_11094 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y h_arg_11094 Θ η s c K n)
include b

set_option maxHeartbeats 400000 in
theorem log_parameter_estimate {C₃ field_condition_of_matrix_valuation h_loc_14860 r rr o a ρ ε m C : ℝ} (h_loc_13037 : |C₃| ≤ K) (h_loc_102 : Θ ^ 100 * field_condition_of_matrix_valuation ≤ η) (h_loc_18332 : h_loc_14860 ≤ field_condition_of_matrix_valuation)
    (h_arg_8140 : 0 ≤ h_loc_14860) (hr0 : 0 ≤ r) (hr : r ≤ n) (h_lt_1281 : 0 ≤ rr) (h_loc_5812 : rr ≤ h_arg_11094) (h_le_1001 : 0 ≤ o)
    (h_le_8337 : o ≤ T ^ (-(1 / 2 : ℝ))) (ha : a = 7 / 5 * h) (h_le_5827 : 1 ≤ ρ) (hε : 0 ≤ ε) (hm : 1 ≤ m) (hC : |C₃| ≤ C) :
    (C₃ * (ε + 2 / T) + C₃ * h_loc_14860 + C₃ * η * Real.sqrt (r * h_arg_11094) + C₃ * Real.sqrt (rr + 1) * o + C₃ * T⁻¹) * m +
        C₃ * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + h_loc_14860) ≤ (C * ε + Real.sqrt η) * m := by
  have hK' : C₃ ≤ K := (le_abs_self C₃).trans h_loc_13037
  have h_mem_1968 : C₃ ≤ C := (le_abs_self C₃).trans hC
  have key : ∀ x : ℝ, 0 ≤ x → C₃ * x ≤ K * x := fun x hx => mul_le_mul_of_nonneg_right hK' hx
  have hK1 := b.one_le_parameter_1
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hΘ := b.hundred_le_theta
  have h_mem_2028 := b.hundred_le
  have h_le_881 := b.theta_lower_bound
  have hT := b.scale_pos
  have h_loc_21124 := b.inv_le_rpow_neg_half
  have adj_101 : 0 ≤ T⁻¹ := inv_nonneg.mpr hT.le
  have hη := b.inv_sq_pos
  have tan_101 : 0 ≤ Real.sqrt (rr + 1) := Real.sqrt_nonneg _
  have hq : Real.sqrt (rr + 1) ≤ Θ + 1 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith only [h_loc_5812, h_le_881, hΘ, h_lt_1281]
  have h_le_1350 : 2 * (Θ + 1) ≤ Θ ^ 2 := by nlinarith only [hΘ]
  have h_le_7632 : K ≤ K * Θ ^ 2 := le_mul_of_one_le_right hK0 (by nlinarith only [hΘ])
  have t1 : C₃ * (ε + 2 / T) ≤ C * ε + Real.sqrt η / 100 := by
    have h2 : C₃ * (2 / T) ≤ Real.sqrt η / 100 := by
      have h1 : C₃ * (2 / T) ≤ (2 * K) * T ^ (-(1 / 2 : ℝ)) := by
        calc C₃ * (2 / T) ≤ K * (2 / T) := key _ (div_nonneg (by norm_num) hT.le)
          _ = (2 * K) * T⁻¹ := by ring
          _ ≤ (2 * K) * T ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h_loc_21124 (by linarith)
      exact h1.trans (b.inverse_sqrt_error_bound (by linarith only [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ Θ ^ 2 by nlinarith only [hΘ]) hK0]))
    rw [mul_add]; linarith only [h2, mul_le_mul_of_nonneg_right h_mem_1968 hε]
  have cartan_sum_bracket_generators : C₃ * h_loc_14860 ≤ Real.sqrt η / 100 := (key h_loc_14860 h_arg_8140).trans (b.mul_error_le_sqrt h_loc_102 h_loc_18332 h_arg_8140)
  have matrix_submodule_bound_combined : C₃ * η * Real.sqrt (r * h_arg_11094) ≤ Real.sqrt η / 100 := by
    have hs : Real.sqrt (r * h_arg_11094) ≤ h_arg_11094 := by
      have h_loc_3961 : r ≤ h_arg_11094 := hr.trans b.scale_error_le_fourth_pow
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith only [mul_le_mul_of_nonneg_right h_loc_3961 (by linarith : (0 : ℝ) ≤ h_arg_11094)]
    calc C₃ * η * Real.sqrt (r * h_arg_11094) = C₃ * (η * Real.sqrt (r * h_arg_11094)) := by ring
      _ ≤ K * (η * Real.sqrt (r * h_arg_11094)) := key _ (mul_nonneg hη.le (Real.sqrt_nonneg _))
      _ ≤ K * (η * h_arg_11094) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left   hs hη.le) hK0
      _ = K * η * h_arg_11094 := by ring
      _ ≤ Real.sqrt η / 100 := b.scaled_error_le_sqrt_div
  have integral_base_of_positive_level : C₃ * Real.sqrt (rr + 1) * o ≤ Real.sqrt η / 100 := by
    calc C₃ * Real.sqrt (rr + 1) * o = C₃ * (Real.sqrt (rr + 1) * o) := by ring
      _ ≤ K * (Real.sqrt (rr + 1) * o) := key _ (mul_nonneg tan_101 h_le_1001)
      _ = (K * Real.sqrt (rr + 1)) * o := by ring
      _ ≤ (K * Real.sqrt (rr + 1)) * T ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h_le_8337 (mul_nonneg hK0 tan_101)
      _ ≤ Real.sqrt η / 100 :=
          b.inverse_sqrt_error_bound (mul_le_mul_of_nonneg_left (hq.trans (by linarith)) hK0)
  have valuation_of_lie_reduction_1 : C₃ * T⁻¹ ≤ Real.sqrt η / 100 := by
    calc C₃ * T⁻¹ ≤ K * T⁻¹ := key _ adj_101
      _ ≤ K * T ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h_loc_21124 hK0
      _ ≤ Real.sqrt η / 100 := b.inverse_sqrt_error_bound h_le_7632
  have h_le_4414 : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have hA : C₃ * (ε + 2 / T) + C₃ * h_loc_14860 + C₃ * η * Real.sqrt (r * h_arg_11094) + C₃ * Real.sqrt (rr + 1) * o + C₃ * T⁻¹ ≤
      C * ε + Real.sqrt η / 2 := by linarith only [t1, cartan_sum_bracket_generators, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1, h_le_4414]
  have h_loc_21011 : T ≤ a * ρ := by
    rw [ha]
    have h1 := b.one_le_height_2
    linarith only [b.scale_le_height, h1, mul_le_mul_of_nonneg_left h_le_5827 (by linarith : (0 : ℝ) ≤ h)]
  have h_lt_938 : 0 < a * ρ := lt_of_lt_of_le hT h_loc_21011
  have hinv : 1 / (a * ρ) ≤ T⁻¹ := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le hT h_loc_21011
  have h_loc_24386 : 0 ≤ Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + h_loc_14860 :=
    add_nonneg (add_nonneg (mul_nonneg tan_101 (add_nonneg h_le_1001 adj_101)) (one_div_nonneg.mpr h_lt_938.le)) h_arg_8140
  have hB : C₃ * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + h_loc_14860) ≤ Real.sqrt η / 2 := by
    have s1 : K * (Real.sqrt (rr + 1) * (o + T⁻¹)) ≤ Real.sqrt η / 100 := by
      calc K * (Real.sqrt (rr + 1) * (o + T⁻¹)) ≤ K * (Real.sqrt (rr + 1) * (2 * T ^ (-(1 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) tan_101) hK0
        _ = (2 * K * Real.sqrt (rr + 1)) * T ^ (-(1 / 2 : ℝ)) := by ring
        _ ≤ Real.sqrt η / 100 := b.inverse_sqrt_error_bound (by
            linarith only [mul_le_mul_of_nonneg_left (show 2 * Real.sqrt (rr + 1) ≤ Θ ^ 2 by linarith only [hq, h_le_1350]) hK0])
    have s2 : K * (1 / (a * ρ)) ≤ Real.sqrt η / 100 :=
      (mul_le_mul_of_nonneg_left hinv hK0).trans
        ((mul_le_mul_of_nonneg_left h_loc_21124 hK0).trans (b.inverse_sqrt_error_bound h_le_7632))
    have mul_vec_eq_zero_of_det_ne_zero : K * h_loc_14860 ≤ Real.sqrt η / 100 := b.mul_error_le_sqrt h_loc_102 h_loc_18332 h_arg_8140
    calc C₃ * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + h_loc_14860)
        ≤ K * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + h_loc_14860) := key _ h_loc_24386
      _ = K * (Real.sqrt (rr + 1) * (o + T⁻¹)) + K * (1 / (a * ρ)) + K * h_loc_14860 := by ring
      _ ≤ Real.sqrt η / 2 := by linarith only [s1, s2, mul_vec_eq_zero_of_det_ne_zero, h_le_4414]
  have hm0 : 0 ≤ m := by linarith
  calc _ ≤ (C * ε + Real.sqrt η / 2) * m + Real.sqrt η / 2 * m :=
        add_le_add (mul_le_mul_of_nonneg_right hA hm0)
          (hB.trans (le_mul_of_one_le_right (by linarith) hm))
    _ = (C * ε + Real.sqrt η) * m := by ring

theorem mul_pow_le_of_log_bound {τ : ℝ} {E : ℕ} (hτ : h⁻¹ ≤ τ) (hlo : 3 * (n : ℝ) * Real.log Y ≤ E * Real.log 2) :
    10 * Y ^ n * T ≤ τ * (2 : ℝ) ^ E := by
  have hh := b.one_le_height_2
  have log_height_linear_family : 0 < h := by linarith
  have hT := b.hundred_le_thirtieth_power
  have h_loc_16353 := b.scale_product_pos_1
  have h_mem_1528 : 0 < Y := lt_of_lt_of_le h_loc_16353 b.height_mul_time_le
  have hlo_156 : (10 : ℝ) ≤ h * T := by nlinarith
  have h_loc_2689 := b.log_mul_le_log
  have level_ne_one : 1 ≤ Real.log (h * T) := b.one_le_log_scale.trans b.scaled_log_sq_le
  have h_le_7488 : Real.log 10 ≤ Real.log (h * T) := Real.log_le_log (by norm_num) hlo_156
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast b.measure_eq_of_bound
  have h2n : 2 * Real.log Y ≤ n * Real.log Y := mul_le_mul_of_nonneg_right hn2 (by linarith)
  have hP0 : 0 < 10 * (h * T) * Y ^ n := by positivity
  have hP : 10 * (h * T) * Y ^ n ≤ (2 : ℝ) ^ E := by
    rw [← Real.log_le_log_iff hP0 (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) h_loc_16353.ne', Real.log_pow, Real.log_pow]
    linarith only [hlo, h2n, h_le_7488, h_loc_2689, level_ne_one]
  have e : 10 * Y ^ n * T = (10 * (h * T) * Y ^ n) * h⁻¹ := by
    rw [show 10 * (h * T) * Y ^ n * h⁻¹ = 10 * Y ^ n * T * (h * h⁻¹) by ring, mul_inv_cancel₀ log_height_linear_family.ne', mul_one]
  rw [e, mul_comm τ]
  exact mul_le_mul hP hτ (inv_nonneg.mpr log_height_linear_family.le) (by positivity)

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.RealLogarithm_3.Base
