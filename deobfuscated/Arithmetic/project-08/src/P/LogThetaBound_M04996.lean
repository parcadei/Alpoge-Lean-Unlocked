module
public import P.LocalLogBounds_M04352

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.LogarithmicPolynomialBound

open Real

namespace coefficients_in_intermediate_field

theorem log_theta_bound (p T : ℕ) (hp : 1 ≤ p) (hT : 1 ≤ T) (h_mem_894 : T ≤ p ^ 2) :
    Real.log (7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T) ≤ 19 * T * (1 + Real.log p) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h_loc_4645 : (T : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast h_mem_894
  have lp : 0 ≤ Real.log p := Real.log_nonneg hp'
  have h_le_7708 : Real.log T ≤ 2 * Real.log p := by
    have h2 := Real.log_le_log (by linarith) h_loc_4645
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  have base_le_threshold : Real.log 7 ≤ 6 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 by norm_num)
    linarith
  have h_le_3310 : Real.log 14 ≤ 13 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 14 by norm_num)
    linarith
  have hpos : (0 : ℝ) < p := by linarith
  have h_loc_18580 : (0 : ℝ) < T := by linarith
  have hL : Real.log (7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T) =
      Real.log 7 + 10 * Real.log p + T * (Real.log 14 + 2 * Real.log T) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  rw [hL]
  nlinarith [mul_le_mul_of_nonneg_left h_le_7708 h_loc_18580.le, mul_le_mul_of_nonneg_left h_le_3310 h_loc_18580.le,
    mul_le_mul_of_nonneg_left hT' lp]

end coefficients_in_intermediate_field

theorem coefficients_mem_intermediate_field : coefficients_in_intermediate_field := by
  intro d p T h hp hT h_mem_894 hh
  have hL := coefficients_in_intermediate_field.log_theta_bound p T hp hT h_mem_894
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have lp : 0 ≤ Real.log p := Real.log_nonneg hp'
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hS : eval_weighted_homogeneous_scale d h p = 10 ^ 8 + 10 ^ 4 * d * (h + Real.log p + 1) := rfl
  set S := eval_weighted_homogeneous_scale d h p
  set x : ℝ := d * (1 + Real.log p) with hx
  have hx0 : 0 ≤ x := by positivity
  have hxS : 10 ^ 4 * x ≤ S := by
    rw [hS, hx]
    nlinarith [mul_nonneg hd hh]
  have valuation_extension_6 : 10 ^ 8 ≤ S := by
    rw [hS]
    have : 0 ≤ (d : ℝ) * (h + Real.log p + 1) := by positivity
    linarith
  have h_le_6417 : (d : ℝ) * Real.log (7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T) ≤ 19 * T * x := by
    rw [hx]
    nlinarith [mul_le_mul_of_nonneg_left hL hd]
  have h_loc_8028 : (T : ℝ) * (10 ^ 4 * x) ≤ T * S := mul_le_mul_of_nonneg_left hxS (by linarith)
  have hST : S * (T + 3) ≤ S * (4 * T) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_le_6750 : 10 ^ 8 * (S * T) ≤ S * (S * T) :=
    mul_le_mul_of_nonneg_right valuation_extension_6 (by nlinarith)
  nlinarith

end Corollaries_1.zilber_pink_conjecture_1.LogarithmicPolynomialBound
