module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.RealLog_1

theorem log_error_absorption {a G r ρ : ℝ} (ha : 10 ^ 5 ≤ a) (hG : a ^ 1000 ≤ G) (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (hra : r + ρ ≤ a) :
    a ^ 10 * G + 20 * (r + ρ + 1) * a * (1 + Real.log (a / (2 * a ^ 10 * G)⁻¹)) + r + 1 ≤ 2 * a ^ 10 * G := by
  have harnack_imaginary_part : 1 ≤ a := le_trans (by norm_num) ha
  have ha0 : 0 < a := by linarith
  have ten_101 : a ≤ a ^ 1000 := le_self_pow₀ harnack_imaginary_part (by norm_num)
  have continuous_matrix_eq : 1 ≤ G := le_trans (le_trans harnack_imaginary_part ten_101) hG
  have hne_106 : 0 < G := by linarith
  have h_le_6587 : (0 : ℝ) < a ^ 20 := by positivity
  have exh_100 : Real.log (a / (2 * a ^ 10 * G)⁻¹) = Real.log 2 + 11 * Real.log a + Real.log G := by
    rw [div_inv_eq_mul]
    have e : a * (2 * a ^ 10 * G) = 2 * a ^ 11 * G := by ring
    rw [e, Real.log_mul (by positivity) hne_106.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    ring
  have exc_100 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hla : Real.log a ≤ a := (Real.log_le_sub_one_of_pos ha0).trans (by linarith)
  have h_ne_zero_358 : 0 ≤ Real.log a := Real.log_nonneg harnack_imaginary_part
  have h_loc_18329 : Real.log G ≤ G / a ^ 20 + 20 * a := by
    have e : Real.log G = Real.log (G / a ^ 20) + 20 * Real.log a := by
      rw [Real.log_div hne_106.ne' h_le_6587.ne', Real.log_pow]
      push_cast
      ring
    have h1 := Real.log_le_sub_one_of_pos (div_pos hne_106 h_le_6587)
    rw [e]
    linarith
  have h_le_7738 : 0 ≤ Real.log G := Real.log_nonneg continuous_matrix_eq
  set L := 1 + Real.log (a / (2 * a ^ 10 * G)⁻¹) with hL
  have h_lt_325 : 0 ≤ L := by
    rw [hL, exh_100]
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have h_ne_zero_1086 : L ≤ 2 + 31 * a + G / a ^ 20 := by
    rw [hL, exh_100]
    linarith
  have hK : 20 * (r + ρ + 1) * a ≤ 40 * a ^ 2 := by nlinarith
  have s1 : 20 * (r + ρ + 1) * a * L ≤ 40 * a ^ 2 * L := mul_le_mul_of_nonneg_right hK h_lt_325
  have s2 : 40 * a ^ 2 * L ≤ 40 * a ^ 2 * (2 + 31 * a + G / a ^ 20) :=
    mul_le_mul_of_nonneg_left h_ne_zero_1086 (by positivity)
  have mul_vec_eq_zero_of_det_ne_zero : 40 * a ^ 2 * (G / a ^ 20) ≤ G := by
    have e : 40 * a ^ 2 * (G / a ^ 20) = (40 / a ^ 18) * G := by
      field_simp
    rw [e]
    have h_le_5742 : 40 ≤ a ^ 18 := le_trans (by linarith) (le_self_pow₀ harnack_imaginary_part (by norm_num))
    have hq : 40 / a ^ 18 ≤ 1 := (div_le_one (by positivity)).2 h_le_5742
    exact mul_le_of_le_one_left hne_106.le hq
  have determinant_product_equations_of_pos : 40 * a ^ 2 * (2 + 31 * a) + a + 1 ≤ a ^ 4 := by
    have h3 : 0 ≤ a ^ 3 := by positivity
    have finite_prime_condition_of_max_valuation_diff : a ^ 4 = a * a ^ 3 := by ring
    have analytic_germ_condition_holds : a ≤ a ^ 3 := le_self_pow₀ harnack_imaginary_part (by norm_num)
    have polynomial_differentiation : a ^ 2 ≤ a ^ 3 := pow_le_pow_right₀ harnack_imaginary_part (by norm_num)
    have h_le_4535 : 1322 * a ^ 3 ≤ a * a ^ 3 := mul_le_mul_of_nonneg_right (by linarith) h3
    nlinarith
  have det_102 : a ^ 4 ≤ G := le_trans (pow_le_pow_right₀ harnack_imaginary_part (by norm_num)) hG
  have dominates_ackermann_of_graded_generators : 2 * G ≤ a ^ 10 * G := by
    have : (2 : ℝ) ≤ a ^ 10 := le_trans (by linarith) (le_self_pow₀ harnack_imaginary_part (by norm_num))
    exact mul_le_mul_of_nonneg_right this hne_106.le
  have e2 : 40 * a ^ 2 * (2 + 31 * a + G / a ^ 20) = 40 * a ^ 2 * (2 + 31 * a) + 40 * a ^ 2 * (G / a ^ 20) := by
    ring
  linarith

end ExtendedRiemannHypothesis_1.complex_period_condition.RealLog_1
