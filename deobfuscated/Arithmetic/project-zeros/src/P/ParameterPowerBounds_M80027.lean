module

public import Mathlib

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.FiniteMeasureAverage

theorem parameter_power_bounds {T e finite_place_sum Hc coefficient_condition_2 : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he : e * T ^ 20 ≤ 1)
    (hs : finite_place_sum ≤ 2 * T) (hc : Hc ≤ 2 * T) (hg : coefficient_condition_2 ≤ 2 * T) :
    1 / T + 2 * (50 * e) +
        √(2 * (2 * T ^ 3 * ((T ^ 10)⁻¹ + 50 * e * √finite_place_sum) + T / (2 * T ^ 3) + 50 * e * (1 + T ^ 3) * √T +
          50 * e * √Hc)) +
        √(2 * ((T ^ 10)⁻¹ + 50 * e * √coefficient_condition_2) + 2 * (100 * e * T)) ≤ 10 / T := by
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  have hsq : ∀ {h : ℝ}, h ≤ 2 * T → √h ≤ T := by
    intro h hh
    calc √h ≤ √(T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = T := Real.sqrt_sq adj_101.le
  have s1 := hsq hs
  have s2 := hsq hc
  have mul_vec_eq_zero_of_det_ne_zero := hsq hg
  have h_loc_15320 : √T ≤ T := hsq (by linarith)
  have s1' := Real.sqrt_nonneg finite_place_sum
  have s2' := Real.sqrt_nonneg Hc
  have h_le_3643 := Real.sqrt_nonneg coefficient_condition_2
  have h_loc_6879 := Real.sqrt_nonneg T
  have h_le_6690 : (1000 : ℝ) ≤ T ^ 14 := by
    calc (1000 : ℝ) ≤ 100 ^ 14 := by norm_num
      _ ≤ T ^ 14 := pow_le_pow_left₀ (by norm_num) hT 14
  have abv_100 : e * T ^ 6 ≤ 1 / 1000 := by
    have matrix_submodule_eq : 0 ≤ e * T ^ 6 := by positivity
    have : e * T ^ 6 * T ^ 14 ≤ 1 := by rw [mul_assoc, ← pow_add]; exact he
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have continuous_matrix_eq_2 : (1000 : ℝ) ≤ T ^ 5 := by
    calc (1000 : ℝ) ≤ 100 ^ 5 := by norm_num
      _ ≤ T ^ 5 := pow_le_pow_left₀ (by norm_num) hT 5
  have ho : (T ^ 10)⁻¹ * T ^ 5 ≤ 1 / 1000 := by
    rw [show (T ^ 10)⁻¹ * T ^ 5 = (T ^ 5)⁻¹ by field_simp]
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) continuous_matrix_eq_2
  have h_loc_17390 : (T ^ 10)⁻¹ * T ^ 2 ≤ (T ^ 10)⁻¹ * T ^ 5 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num)) (by positivity)
  have combined_bound_eq : T ^ 3 ≤ T ^ 6 := pow_le_pow_right₀ pol_110 (by norm_num)
  have h_le_8034 : T ≤ T ^ 6 := by simpa using pow_le_pow_right₀ pol_110 (show 1 ≤ 6 by norm_num)
  have h_loc_22317 : e * T ^ 3 ≤ e * T ^ 6 := mul_le_mul_of_nonneg_left combined_bound_eq he0
  have h_loc_25174 : e * T ≤ e * T ^ 6 := mul_le_mul_of_nonneg_left h_le_8034 he0
  have t2 : T ^ 3 * (e * √finite_place_sum) * T ^ 2 ≤ e * T ^ 6 := by
    have : T ^ 3 * (e * √finite_place_sum) * T ^ 2 = (e * T ^ 5) * √finite_place_sum := by ring
    rw [this]
    calc (e * T ^ 5) * √finite_place_sum ≤ (e * T ^ 5) * T := mul_le_mul_of_nonneg_left s1 (by positivity)
      _ = e * T ^ 6 := by ring
  have matrix_submodule_bound_combined : e * (1 + T ^ 3) * √T * T ^ 2 ≤ 2 * (e * T ^ 6) := by
    have a1 : 1 + T ^ 3 ≤ 2 * T ^ 3 := by nlinarith [pow_le_pow_right₀ pol_110 (show 0 ≤ 3 by norm_num)]
    calc e * (1 + T ^ 3) * √T * T ^ 2 ≤ e * (2 * T ^ 3) * T * T ^ 2 := by gcongr
      _ = 2 * (e * T ^ 6) := by ring
  have integral_base_of_positive_level : e * √Hc * T ^ 2 ≤ e * T ^ 3 := by
    calc e * √Hc * T ^ 2 ≤ e * T * T ^ 2 := by gcongr
      _ = e * T ^ 3 := by ring
  have valuation_of_lie_reduction_1 : e * √coefficient_condition_2 * T ^ 2 ≤ e * T ^ 3 := by
    calc e * √coefficient_condition_2 * T ^ 2 ≤ e * T * T ^ 2 := by gcongr
      _ = e * T ^ 3 := by ring
  have h_loc_19293 : T / (2 * T ^ 3) * T ^ 2 = 1 / 2 := by field_simp
  have hA : 2 * (2 * T ^ 3 * ((T ^ 10)⁻¹ + 50 * e * √finite_place_sum) + T / (2 * T ^ 3) + 50 * e * (1 + T ^ 3) * √T +
      50 * e * √Hc) ≤ (2 / T) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    have ex : 2 * (2 * T ^ 3 * ((T ^ 10)⁻¹ + 50 * e * √finite_place_sum) + T / (2 * T ^ 3) + 50 * e * (1 + T ^ 3) * √T +
        50 * e * √Hc) * T ^ 2 = 4 * ((T ^ 10)⁻¹ * T ^ 5) + 200 * (T ^ 3 * (e * √finite_place_sum) * T ^ 2) +
        2 * (T / (2 * T ^ 3) * T ^ 2) + 100 * (e * (1 + T ^ 3) * √T * T ^ 2) + 100 * (e * √Hc * T ^ 2) := by ring
    rw [ex]
    linarith
  have hB : 2 * ((T ^ 10)⁻¹ + 50 * e * √coefficient_condition_2) + 2 * (100 * e * T) ≤ (1 / T) ^ 2 := by
    rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
    have ex : (2 * ((T ^ 10)⁻¹ + 50 * e * √coefficient_condition_2) + 2 * (100 * e * T)) * T ^ 2 =
        2 * ((T ^ 10)⁻¹ * T ^ 2) + 100 * (e * √coefficient_condition_2 * T ^ 2) + 200 * (e * T ^ 3) := by ring
    rw [ex]
    linarith
  have valuation_algebra_map := (Real.sqrt_le_sqrt hA).trans_eq (Real.sqrt_sq (by positivity))
  have degree_weight_3 := (Real.sqrt_le_sqrt hB).trans_eq (Real.sqrt_sq (by positivity))
  have h_le_4378 : 2 * (50 * e) ≤ 1 / T := by
    rw [le_div_iff₀ adj_101]; linarith
  have : 1 / T + 1 / T + 2 / T + 1 / T ≤ 10 / T := by
    have e1 : 1 / T + 1 / T + 2 / T + 1 / T = 5 / T := by ring
    rw [e1]
    exact div_le_div_of_nonneg_right (by norm_num) adj_101.le
  linarith

end ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.FiniteMeasureAverage
