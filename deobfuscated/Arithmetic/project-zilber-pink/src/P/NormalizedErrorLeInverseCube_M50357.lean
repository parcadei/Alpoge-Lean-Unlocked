module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace com_125.Field.Quantitative_1.subspace_bound_condition.RealSequenceBounds

theorem normalized_error_le_inverse_cube {T β fin_100 k : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (h_measurable_7 : β ≤ fin_100) (hk : 0 < k) :
    4 * T ^ (-9 : ℤ) + √(2 * (k * fin_100 * (β * T ^ 2) * (6 * (4 * T ^ (-9 : ℤ)) * √T + T ^ (-8 : ℤ))) / k) / fin_100 ≤
      9 * T ^ (-3 : ℤ) := by
  have adj_101 : 0 < T := by linarith
  have h_ne_zero_861 : 0 < fin_100 := by linarith
  have h_ne_zero_1056 : 0 ≤ β := by linarith
  set y := T⁻¹ with hy
  have hy0 : 0 < y := inv_pos.mpr adj_101
  have h_loc_2078 : T * y = 1 := mul_inv_cancel₀ adj_101.ne'
  have hy1 : y ≤ 1 := by rw [hy]; exact inv_le_one_of_one_le₀ (by linarith)
  have field_condition_of_matrix_valuation : T ^ (-9 : ℤ) = y ^ 9 := by rw [zpow_neg, zpow_ofNat, hy, inv_pow]
  have differential_control_of_integrality : T ^ (-8 : ℤ) = y ^ 8 := by rw [zpow_neg, zpow_ofNat, hy, inv_pow]
  have spe_100 : T ^ (-3 : ℤ) = y ^ 3 := by rw [zpow_neg, zpow_ofNat, hy, inv_pow]
  rw [field_condition_of_matrix_valuation, differential_control_of_integrality, spe_100]
  have hss : √T * √T = T := Real.mul_self_sqrt adj_101.le
  have hs : 10 ≤ √T := by
    have h := Real.sqrt_le_sqrt (show (10 : ℝ) ^ 2 ≤ T by linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have h_loc_10153 : √T * y * √T = 1 := by rw [mul_right_comm, hss, h_loc_2078]
  have h_loc_3143 : 0 ≤ √T * y := mul_nonneg (Real.sqrt_nonneg _) hy0.le
  have hsy : √T * y ≤ 1 / 10 := by
    have h := mul_le_mul_of_nonneg_left hs h_loc_3143
    linarith
  have combine_arithmetic_bounds : 2 * (k * fin_100 * (β * T ^ 2) * (6 * (4 * y ^ 9) * √T + y ^ 8)) / k =
      2 * fin_100 * β * ((T * y) ^ 2 * (24 * (√T * y) * y ^ 6 + y ^ 6)) := by
    rw [div_eq_iff hk.ne']; ring
  rw [combine_arithmetic_bounds, h_loc_2078, one_pow, one_mul]
  have h_ne_zero_1100 : 0 < y ^ 6 := pow_pos hy0 6
  have h1 : 24 * (√T * y) * y ^ 6 + y ^ 6 ≤ 4 * y ^ 6 := by nlinarith
  have h2 : 2 * fin_100 * β * (24 * (√T * y) * y ^ 6 + y ^ 6) ≤ 2 * fin_100 * β * (4 * y ^ 6) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : 2 * fin_100 * β * (4 * y ^ 6) ≤ (3 * fin_100 * y ^ 3) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg h_ne_zero_861.le h_ne_zero_1100.le) (sub_nonneg.2 h_measurable_7),
      mul_nonneg (mul_nonneg h_ne_zero_861.le h_ne_zero_1100.le) h_ne_zero_1056]
  have h4 : √(2 * fin_100 * β * (24 * (√T * y) * y ^ 6 + y ^ 6)) ≤ 3 * fin_100 * y ^ 3 := by
    calc _ ≤ √((3 * fin_100 * y ^ 3) ^ 2) := Real.sqrt_le_sqrt (h2.trans h3)
      _ = 3 * fin_100 * y ^ 3 := Real.sqrt_sq (by positivity)
  have h5 : √(2 * fin_100 * β * (24 * (√T * y) * y ^ 6 + y ^ 6)) / fin_100 ≤ 3 * y ^ 3 := by
    rw [div_le_iff₀ h_ne_zero_861]; linarith
  have abv_100 : y ^ 9 ≤ y ^ 3 := pow_le_pow_of_le_one hy0.le hy1 (by norm_num)
  have h7 : 0 ≤ y ^ 3 := pow_nonneg hy0.le 3
  linarith

theorem small_parameter_scale_estimate {reindexed_coordinate_locus T β ε t nz global_measure_bound h_loc_4098 o₂ uniform_polynomial_criterion_bind h_arg_8756 Q h_arg_3435 o₁ g : ℝ} (hT : 100 ≤ reindexed_coordinate_locus) (h_loc_10516 : T = reindexed_coordinate_locus ^ 30) (hβ : 1 ≤ β)
    (hε : β / (2 * reindexed_coordinate_locus) ≤ ε) (exc_101 : 0 ≤ t) (ht : t ≤ β * reindexed_coordinate_locus ^ 3) (h_loc_8439 : 0 ≤ nz) (hz : nz ≤ β * reindexed_coordinate_locus ^ 4)
    (h_loc_3015 : 0 ≤ global_measure_bound) (hΦ : global_measure_bound ≤ reindexed_coordinate_locus ^ 3) (h_loc_968 : 0 ≤ h_loc_4098) (hω : h_loc_4098 ≤ 2 * reindexed_coordinate_locus ^ 3) (h_le_8684 : 0 ≤ o₂)
    (ho₂ : o₂ ≤ 9 * T ^ (-3 : ℤ)) (h_arg_6612 : 0 ≤ uniform_polynomial_criterion_bind) (h_le_5231 : uniform_polynomial_criterion_bind ≤ reindexed_coordinate_locus ^ (-145 : ℤ)) (h_ne_zero_368 : 0 ≤ Q) (hQ : Q ≤ 3 * reindexed_coordinate_locus ^ 3)
    (hlo_200 : 0 ≤ h_arg_8756) (hl : h_arg_8756 ≤ 3 * β * reindexed_coordinate_locus ^ 3) (h_loc_22671 : h_arg_3435 = 20 * β * T ^ (-20 : ℤ)) (h_le_7030 : 0 ≤ o₁)
    (ho₁ : o₁ ≤ (global_measure_bound + 1) * T ^ (-8 : ℤ)) (hg0 : 0 ≤ g)
    (hg : g ≤ h_arg_8756 * uniform_polynomial_criterion_bind + Q * (20 * β * T ^ (-20 : ℤ)) + β * (global_measure_bound + 1) * T ^ (-8 : ℤ) + nz * (4 * T ^ (-9 : ℤ))) :
    t * uniform_polynomial_criterion_bind - -h_arg_3435 + o₂ * (nz + ε * global_measure_bound) + h_loc_4098 * √(ε ^ 2 * o₁ + 2 * ε * g) ≤ ε * reindexed_coordinate_locus ^ (-31 : ℤ) := by
  subst h_loc_10516 h_loc_22671
  have adj_101 : 0 < reindexed_coordinate_locus := by linarith
  have h_ne_zero_1056 : 0 ≤ β := by linarith
  have hε0 : 0 < ε := lt_of_lt_of_le (div_pos (by linarith) (by positivity)) hε
  have h_le_7267 : β ≤ ε * (2 * reindexed_coordinate_locus) := (div_le_iff₀ (by positivity)).mp hε
  set x := reindexed_coordinate_locus⁻¹ with hx
  have hx0 : 0 < x := inv_pos.mpr adj_101
  have h_loc_8028 : reindexed_coordinate_locus * x = 1 := mul_inv_cancel₀ adj_101.ne'
  have hx1 : x ≤ 1 / 100 := by rw [hx, one_div]; exact inv_anti₀ (by norm_num) hT
  have h_le_8727 : x ≤ 1 := by linarith
  have hxp : ∀ n : ℕ, 0 ≤ x ^ n := fun n => pow_nonneg hx0.le n
  have h_mem_894 : ∀ n : ℕ, 0 ≤ reindexed_coordinate_locus ^ n := fun n => pow_nonneg adj_101.le n
  have red : ∀ k m : ℕ, reindexed_coordinate_locus ^ k * x ^ (k + m) = x ^ m := fun k m => by
    rw [pow_add, ← mul_assoc, ← mul_pow, h_loc_8028, one_pow, one_mul]
  have small : ∀ m : ℕ, x ^ (m + 1) ≤ 1 / 100 := fun m =>
    (pow_le_of_le_one hx0.le h_le_8727 (Nat.succ_ne_zero m)).trans hx1
  have h_loc_3228 : ∀ a m : ℕ, x ^ (a + (m + 1)) ≤ x ^ a / 100 := fun a m => by
    rw [pow_add]; have h := mul_le_mul_of_nonneg_left (small m) (hxp a); linarith
  have spe_100 : (reindexed_coordinate_locus ^ 30) ^ (-3 : ℤ) = x ^ 90 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have differential_control_of_integrality : (reindexed_coordinate_locus ^ 30) ^ (-8 : ℤ) = x ^ 240 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have field_condition_of_matrix_valuation : (reindexed_coordinate_locus ^ 30) ^ (-9 : ℤ) = x ^ 270 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have frame_endpoint_sub_ne_zero : (reindexed_coordinate_locus ^ 30) ^ (-20 : ℤ) = x ^ 600 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have h_loc_21086 : reindexed_coordinate_locus ^ (-145 : ℤ) = x ^ 145 := by rw [zpow_neg, zpow_ofNat, hx, inv_pow]
  have h_loc_14526 : reindexed_coordinate_locus ^ (-31 : ℤ) = x ^ 31 := by rw [zpow_neg, zpow_ofNat, hx, inv_pow]
  rw [spe_100] at ho₂
  rw [differential_control_of_integrality] at ho₁
  rw [differential_control_of_integrality, field_condition_of_matrix_valuation, frame_endpoint_sub_ne_zero] at hg
  rw [h_loc_21086] at h_le_5231
  rw [frame_endpoint_sub_ne_zero, h_loc_14526]
  have pol_110 : 1 ≤ reindexed_coordinate_locus ^ 3 := one_le_pow₀ (by linarith)
  have h_le_1160 : global_measure_bound + 1 ≤ 2 * reindexed_coordinate_locus ^ 3 := by linarith
  have hA : t * uniform_polynomial_criterion_bind ≤ 2 * ε * x ^ 141 :=
    calc t * uniform_polynomial_criterion_bind ≤ (β * reindexed_coordinate_locus ^ 3) * x ^ 145 := mul_le_mul ht h_le_5231 h_arg_6612 (mul_nonneg h_ne_zero_1056 (h_mem_894 3))
      _ ≤ (ε * (2 * reindexed_coordinate_locus) * reindexed_coordinate_locus ^ 3) * x ^ 145 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_le_7267 (h_mem_894 3)) (hxp 145)
      _ = 2 * ε * (reindexed_coordinate_locus ^ 4 * x ^ (4 + 141)) := by ring
      _ = 2 * ε * x ^ 141 := by rw [red]
  have hB : 20 * β * x ^ 600 ≤ 40 * ε * x ^ 599 :=
    calc 20 * β * x ^ 600 ≤ 20 * (ε * (2 * reindexed_coordinate_locus)) * x ^ 600 :=
        mul_le_mul_of_nonneg_right (by linarith) (hxp 600)
      _ = 40 * ε * (reindexed_coordinate_locus ^ 1 * x ^ (1 + 599)) := by ring
      _ = 40 * ε * x ^ 599 := by rw [red]
  have hnz : nz ≤ ε * (2 * reindexed_coordinate_locus) * reindexed_coordinate_locus ^ 4 := hz.trans (mul_le_mul_of_nonneg_right h_le_7267 (h_mem_894 4))
  have h_le_4092 : ε * global_measure_bound ≤ ε * reindexed_coordinate_locus ^ 3 := mul_le_mul_of_nonneg_left hΦ hε0.le
  have hC : o₂ * (nz + ε * global_measure_bound) ≤ 18 * ε * x ^ 85 + 9 * ε * x ^ 87 :=
    calc o₂ * (nz + ε * global_measure_bound) ≤ (9 * x ^ 90) * (ε * (2 * reindexed_coordinate_locus) * reindexed_coordinate_locus ^ 4 + ε * reindexed_coordinate_locus ^ 3) :=
        mul_le_mul ho₂ (by linarith) (add_nonneg h_loc_8439 (mul_nonneg hε0.le h_loc_3015))
          (mul_nonneg (by norm_num) (hxp 90))
      _ = 18 * ε * (reindexed_coordinate_locus ^ 5 * x ^ (5 + 85)) + 9 * ε * (reindexed_coordinate_locus ^ 3 * x ^ (3 + 87)) := by ring
      _ = 18 * ε * x ^ 85 + 9 * ε * x ^ 87 := by rw [red, red]
  have g1 : h_arg_8756 * uniform_polynomial_criterion_bind ≤ 3 * β * x ^ 142 :=
    calc h_arg_8756 * uniform_polynomial_criterion_bind ≤ (3 * β * reindexed_coordinate_locus ^ 3) * x ^ 145 :=
        mul_le_mul hl h_le_5231 h_arg_6612 (mul_nonneg (mul_nonneg (by norm_num) h_ne_zero_1056) (h_mem_894 3))
      _ = 3 * β * (reindexed_coordinate_locus ^ 3 * x ^ (3 + 142)) := by ring
      _ = 3 * β * x ^ 142 := by rw [red]
  have g2 : Q * (20 * β * x ^ 600) ≤ 60 * β * x ^ 597 :=
    calc Q * (20 * β * x ^ 600) ≤ (3 * reindexed_coordinate_locus ^ 3) * (20 * β * x ^ 600) :=
        mul_le_mul_of_nonneg_right hQ (mul_nonneg (mul_nonneg (by norm_num) h_ne_zero_1056) (hxp 600))
      _ = 60 * β * (reindexed_coordinate_locus ^ 3 * x ^ (3 + 597)) := by ring
      _ = 60 * β * x ^ 597 := by rw [red]
  have lift_compatibility_of_intertwining : β * (global_measure_bound + 1) * x ^ 240 ≤ 2 * β * x ^ 237 :=
    calc β * (global_measure_bound + 1) * x ^ 240 ≤ β * (2 * reindexed_coordinate_locus ^ 3) * x ^ 240 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_1160 h_ne_zero_1056) (hxp 240)
      _ = 2 * β * (reindexed_coordinate_locus ^ 3 * x ^ (3 + 237)) := by ring
      _ = 2 * β * x ^ 237 := by rw [red]
  have level_subgroup_of_matrix_and_polynomial : nz * (4 * x ^ 270) ≤ 4 * β * x ^ 266 :=
    calc nz * (4 * x ^ 270) ≤ (β * reindexed_coordinate_locus ^ 4) * (4 * x ^ 270) :=
        mul_le_mul_of_nonneg_right hz (mul_nonneg (by norm_num) (hxp 270))
      _ = 4 * β * (reindexed_coordinate_locus ^ 4 * x ^ (4 + 266)) := by ring
      _ = 4 * β * x ^ 266 := by rw [red]
  have s1 := h_loc_3228 142 454
  have s2 := h_loc_3228 142 94
  have mul_vec_eq_zero_of_det_ne_zero := h_loc_3228 142 123
  simp only [Nat.reduceAdd] at s1 s2 mul_vec_eq_zero_of_det_ne_zero
  have hgb : g ≤ 4 * β * x ^ 142 := by
    have shifted_commutator_sandwich_eq_zero := mul_le_mul_of_nonneg_left s1 h_ne_zero_1056
    have mul_106 := mul_le_mul_of_nonneg_left s2 h_ne_zero_1056
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := mul_le_mul_of_nonneg_left mul_vec_eq_zero_of_det_ne_zero h_ne_zero_1056
    linarith
  have h_loc_14646 : o₁ ≤ 2 * x ^ 237 :=
    ho₁.trans (calc (global_measure_bound + 1) * x ^ 240 ≤ (2 * reindexed_coordinate_locus ^ 3) * x ^ 240 := mul_le_mul_of_nonneg_right h_le_1160 (hxp 240)
      _ = 2 * (reindexed_coordinate_locus ^ 3 * x ^ (3 + 237)) := by ring
      _ = 2 * x ^ 237 := by rw [red])
  have h_loc_13781 : reindexed_coordinate_locus * x ^ 142 = x ^ 141 := by simpa using red 1 141
  have bracket_quadratic_form_le : ε ^ 2 * o₁ ≤ ε ^ 2 * (2 * x ^ 237) := mul_le_mul_of_nonneg_left h_loc_14646 (sq_nonneg ε)
  have definable_formula_exists_arrays : 2 * ε * g ≤ 2 * ε * (4 * β * x ^ 142) := mul_le_mul_of_nonneg_left hgb (by linarith)
  have eva_104 : ε * (β * x ^ 142) ≤ ε * (ε * (2 * reindexed_coordinate_locus) * x ^ 142) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_le_7267 (hxp 142)) hε0.le
  have definable_exists_finite_coefficient_data : ε * (ε * (2 * reindexed_coordinate_locus) * x ^ 142) = 2 * ε ^ 2 * x ^ 141 := by rw [← h_loc_13781]; ring
  have determinant_product_equations_of_pos := h_loc_3228 140 96
  have det_102 := h_loc_3228 140 0
  simp only [Nat.reduceAdd] at determinant_product_equations_of_pos det_102
  have normal_level_polynomial_bound := mul_le_mul_of_nonneg_left determinant_product_equations_of_pos (sq_nonneg ε)
  have definable_determinant_product_equations := mul_le_mul_of_nonneg_left det_102 (sq_nonneg ε)
  have hsq : (5 * ε * x ^ 70) ^ 2 = 25 * ε ^ 2 * x ^ 140 := by ring
  have h_loc_15742 : 0 ≤ ε ^ 2 * x ^ 140 := mul_nonneg (sq_nonneg ε) (hxp 140)
  have combine_arithmetic_bounds : ε ^ 2 * o₁ + 2 * ε * g ≤ (5 * ε * x ^ 70) ^ 2 := by
    rw [hsq]; linarith only [bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound, definable_determinant_product_equations, h_loc_15742]
  have h_loc_24654 : √(ε ^ 2 * o₁ + 2 * ε * g) ≤ 5 * ε * x ^ 70 :=
    calc _ ≤ √((5 * ε * x ^ 70) ^ 2) := Real.sqrt_le_sqrt combine_arithmetic_bounds
      _ = 5 * ε * x ^ 70 := Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) hε0.le) (hxp 70))
  have hD : h_loc_4098 * √(ε ^ 2 * o₁ + 2 * ε * g) ≤ 10 * ε * x ^ 67 :=
    calc h_loc_4098 * √(ε ^ 2 * o₁ + 2 * ε * g) ≤ (2 * reindexed_coordinate_locus ^ 3) * (5 * ε * x ^ 70) :=
        mul_le_mul hω h_loc_24654 (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (h_mem_894 3))
      _ = 10 * ε * (reindexed_coordinate_locus ^ 3 * x ^ (3 + 67)) := by ring
      _ = 10 * ε * x ^ 67 := by rw [red]
  have f1 := mul_le_mul_of_nonneg_left (h_loc_3228 31 109) hε0.le
  have f2 := mul_le_mul_of_nonneg_left (h_loc_3228 31 567) hε0.le
  have map_ring_bifiltration_exp_mul_exp := mul_le_mul_of_nonneg_left (h_loc_3228 31 53) hε0.le
  have lie_bracket_matrix_intertwine := mul_le_mul_of_nonneg_left (h_loc_3228 31 55) hε0.le
  have bracket_eq_zero_of_fixed := mul_le_mul_of_nonneg_left (h_loc_3228 31 35) hε0.le
  simp only [Nat.reduceAdd] at f1 f2 map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine bracket_eq_zero_of_fixed
  have h_le_3495 : 0 ≤ ε * x ^ 31 := mul_nonneg hε0.le (hxp 31)
  linarith

end com_125.Field.Quantitative_1.subspace_bound_condition.RealSequenceBounds
