import P.ArithmeticVectorSubgroup_M13966

namespace w_arith.FixedDegree_1
open NumberField Module

private lemma log_abs_number_field_discr_nonneg_1 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

private lemma logarithmic_parameter_bound {n : ℕ} (hn : 0 < n) :
    Real.log (2 * n * n * 2 ^ n) ≤ 2 * n + 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have h2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_le_4945 : Real.log n ≤ n / 2 - 1 + Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / 2 by positivity)
    rw [Real.log_div hn'.ne' (by norm_num)] at h
    linarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.log (2 * n * n * 2 ^ n) = Real.log 2 + Real.log n + Real.log n + n * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hn'.ne',
      Real.log_mul (by norm_num) hn'.ne', Real.log_pow]
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
  nlinarith

theorem log_discr_estimate_of_field_height : absolute_value_product_condition_6 := by
  intro F _ _ n m hn hnm
  set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with h_arg_11332
  set number_field_log_bound : ℝ := Real.log |(NumberField.discr F : ℝ)| with h_le_8600
  have hd : (1 : ℝ) ≤ d := by
    have : 0 < finrank ℚ F := finrank_pos
    rw [h_arg_11332]; exact_mod_cast this
  have h_le_6383 : 0 ≤ Real.log d := Real.log_nonneg hd
  have hD : 0 ≤ number_field_log_bound := log_abs_number_field_discr_nonneg_1 F
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have height_bound_scaled_monomial := logarithmic_parameter_bound hn
  have hK : (n : ℝ) * Real.log (2 * n * n * 2 ^ n) ≤ 2 * ((m : ℝ) + 1) ^ 2 := by
    have : (n : ℝ) * Real.log (2 * n * n * 2 ^ n) ≤ n * (2 * n + 1) :=
      mul_le_mul_of_nonneg_left height_bound_scaled_monomial (by linarith)
    nlinarith
  have hA : (n : ℝ) / 2 * number_field_log_bound ≤ 2 * ((m : ℝ) + 1) ^ 2 * number_field_log_bound :=
    mul_le_mul_of_nonneg_right (by nlinarith) hD
  have hB : d * ((n : ℝ) * Real.log (2 * n * n * 2 ^ n)) ≤ d * (2 * ((m : ℝ) + 1) ^ 2) :=
    mul_le_mul_of_nonneg_left hK (by linarith)
  have hC : 0 ≤ 2 * ((m : ℝ) + 1) ^ 2 * (d * Real.log d) := by positivity
  have hrhs : d * (2 * ((m : ℝ) + 1) ^ 2 * w_arith.AllDegreesForm_1.logarithmic_field_height F) =
      d * (2 * ((m : ℝ) + 1) ^ 2) + 2 * ((m : ℝ) + 1) ^ 2 * (d * Real.log d) +
        2 * ((m : ℝ) + 1) ^ 2 * number_field_log_bound := by
    simp only [w_arith.AllDegreesForm_1.logarithmic_field_height, w_arith.AllDegreesForm_1.log_discriminant]
    rw [← h_arg_11332, ← h_le_8600]
    field_simp
  rw [hrhs]
  linarith

end w_arith.FixedDegree_1
