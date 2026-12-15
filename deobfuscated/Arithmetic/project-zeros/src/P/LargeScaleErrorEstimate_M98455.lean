module
public import P.LogMulLeOfFactorialBound_M96641

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate.RealGrowth_1

theorem large_scale_error_estimate {N L n q z ε o h_le_7708 : ℝ} (hN : 1 ≤ N) (hL : 1 ≤ L) (hn : 2 ≤ n) (hnq : n ≤ q) (h_loc_8439 : 0 ≤ z)
    (hz : z ≤ q) (hε0 : 0 ≤ ε) (hε : ε ≤ 2) (h_le_1001 : 0 ≤ o) (ho : o ≤ 1) (h_loc_4601 : 1000 ≤ h_le_7708)
    (hnn : 10 ^ 5 * q * h_le_7708 ^ 2 ≤ n ^ 2) :
    10 * Real.sqrt N * (ε * Real.sqrt L + Real.sqrt (L * (n + 1)) + o + 1) * h_le_7708 +
        100 * Real.sqrt (N * L * z) * h_le_7708 ≤ n * Real.sqrt (N * L) := by
  have h_lt_325 : (0 : ℝ) ≤ L := by linarith
  have lie_103 : (0 : ℝ) ≤ N := by linarith
  have form_nonneg_of_mem : (0 : ℝ) < n := by linarith
  have h_ne_zero_849 : (0 : ℝ) ≤ h_le_7708 := by linarith
  have harnack_imaginary_part : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN
  have hb1 : (1 : ℝ) ≤ Real.sqrt L := Real.one_le_sqrt.mpr hL
  rw [Real.sqrt_mul h_lt_325 (n + 1), Real.sqrt_mul (mul_nonneg lie_103 h_lt_325) z, Real.sqrt_mul lie_103 L]
  set a := Real.sqrt N
  set b := Real.sqrt L
  set s := Real.sqrt (n + 1)
  set t := Real.sqrt z
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have exc_101 : 0 ≤ t := Real.sqrt_nonneg _
  have hu0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
  have det_eq_weight_two_minor : s ^ 2 = n + 1 := Real.sq_sqrt (by linarith)
  have hu2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt (by linarith)
  have htu : t ≤ Real.sqrt q := Real.sqrt_le_sqrt hz
  have h_le_8809 : 10 ^ 5 * n * h_le_7708 ^ 2 ≤ n ^ 2 := by nlinarith [sq_nonneg h_le_7708]
  have hlq : 10 ^ 5 * h_le_7708 ^ 2 ≤ n := by nlinarith
  have hl : h_le_7708 ≤ n / 10 ^ 8 := by nlinarith
  have hu : Real.sqrt q * h_le_7708 ≤ n / 316 := by
    have h1 : (Real.sqrt q * h_le_7708) ^ 2 ≤ (n / 316) ^ 2 := by
      rw [mul_pow, hu2]
      nlinarith
    nlinarith [mul_nonneg hu0 h_ne_zero_849]
  have hs : s * h_le_7708 ≤ n / 200 := by
    have h1 : (s * h_le_7708) ^ 2 ≤ (n / 200) ^ 2 := by
      rw [mul_pow, det_eq_weight_two_minor]
      nlinarith [sq_nonneg h_le_7708]
    nlinarith [mul_nonneg hs0 h_ne_zero_849]
  have ht : t * h_le_7708 ≤ Real.sqrt q * h_le_7708 := mul_le_mul_of_nonneg_right htu h_ne_zero_849
  have inner : 40 * h_le_7708 + 10 * (s * h_le_7708) + 100 * (t * h_le_7708) ≤ n := by linarith
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := by linarith
  have e1 : ε * b * h_le_7708 ≤ 2 * b * h_le_7708 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε analytic_polynomial_condition_of_special_linear) h_ne_zero_849
  have e2 : (o + 1) * h_le_7708 ≤ 2 * b * h_le_7708 :=
    mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_849
  have spe_100 := mul_le_mul_of_nonneg_left inner analytic_polynomial_condition_of_special_linear
  have h_mem_1320 : 10 * (ε * b + b * s + o + 1) * h_le_7708 + 100 * (b * t) * h_le_7708 ≤ n * b := by nlinarith
  calc 10 * a * (ε * b + b * s + o + 1) * h_le_7708 + 100 * (a * b * t) * h_le_7708
      = a * (10 * (ε * b + b * s + o + 1) * h_le_7708 + 100 * (b * t) * h_le_7708) := by ring
    _ ≤ a * (n * b) := mul_le_mul_of_nonneg_left h_mem_1320 (by linarith)
    _ = n * (a * b) := by ring

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate.RealGrowth_1
