module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace com_125.Field.Quantitative_1.subspace_bound_condition.SubspaceParameters

set_option maxHeartbeats 800000 in
theorem parameter_product_estimate {measure_eq_2 T β fin_100 k ε t lo uniform_polynomial_criterion_bind ny h_loc_20774 h_loc_4098 Or : ℝ} (hT : 100 ≤ measure_eq_2) (h_loc_17865 : T = measure_eq_2 ^ 30)
    (hβ : 0 < β) (h_measurable_7 : β ≤ fin_100) (hk : 0 ≤ k)
    (hOr : Or = k * fin_100 * (β * T ^ 2) * (6 * (4 * T ^ (-9 : ℤ)) * √T + T ^ (-8 : ℤ)))
    (hε : β / (2 * measure_eq_2) ≤ ε) (h_lt_435 : ε ≤ β) (exc_101 : 0 ≤ t) (ht : t ≤ β * measure_eq_2 ^ 3) (hle_130 : 0 ≤ lo)
    (hlo : lo ≤ β * measure_eq_2 ^ 3) (h_arg_6612 : 0 ≤ uniform_polynomial_criterion_bind) (h_le_5231 : uniform_polynomial_criterion_bind ≤ measure_eq_2 ^ (-145 : ℤ)) (hy0 : 0 ≤ ny)
    (hy : ny ^ 2 ≤ measure_eq_2 ^ 6) (hF0 : 0 ≤ h_loc_20774) (hF : h_loc_20774 ^ 2 ≤ measure_eq_2) (h_loc_968 : 0 ≤ h_loc_4098) (hω : h_loc_4098 ^ 2 ≤ measure_eq_2 ^ 6 + 1) :
    t * uniform_polynomial_criterion_bind + 20 * β * T ^ (-20 : ℤ) + 4 * T ^ (-9 : ℤ) * (t * h_loc_20774 + ε * ny) +
      h_loc_4098 * √(ε ^ 2 * ((ny + 1) * T ^ (-8 : ℤ)) + 2 * ε * (20 * β * T ^ (-20 : ℤ) + Or / (k * fin_100) + lo * uniform_polynomial_criterion_bind +
        β * (ny + 1) * T ^ (-8 : ℤ) + β * Or / (k * fin_100 ^ 2) + t * h_loc_20774 * (4 * T ^ (-9 : ℤ) + √(2 * Or / k) / fin_100))) ≤
      ε * measure_eq_2 ^ (-31 : ℤ) := by
  have hu : 0 < measure_eq_2 := by linarith
  have h_le_7560 : 0 < fin_100 := by linarith
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  set v := measure_eq_2⁻¹ with wed_100
  have height_cons_one_le_sum : 0 < v := inv_pos.mpr hu
  have huv : measure_eq_2 * v = 1 := mul_inv_cancel₀ hu.ne'
  have hv1 : v ≤ 1 / 100 := by
    rw [wed_100, inv_le_comm₀ hu (by norm_num)]
    norm_num
    linarith
  have r : ∀ m n : ℕ, measure_eq_2 ^ m * v ^ (m + n) = v ^ n := fun m n => by
    rw [pow_add, ← mul_assoc, ← mul_pow, huv, one_pow, one_mul]
  have homogeneous_eval_ne_zero_and_place : ∀ m n : ℕ, m ≤ n → v ^ n ≤ v ^ m := fun m n h =>
    pow_le_pow_of_le_one height_cons_one_le_sum.le (by linarith) h
  have hz : ∀ n : ℕ, measure_eq_2 ^ (-(n : ℤ)) = v ^ n := fun n => by
    rw [zpow_neg, zpow_natCast, wed_100, inv_pow]
  have h_loc_6865 : ∀ n : ℕ, T ^ (-(n : ℤ)) = v ^ (30 * n) := fun n => by
    rw [h_loc_17865, zpow_neg, zpow_natCast, ← pow_mul, wed_100, inv_pow]
  have h_loc_20097 : T ^ (-8 : ℤ) = v ^ 240 := by
    rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) by norm_num, h_loc_6865]
  have h_le_889 : T ^ (-9 : ℤ) = v ^ 270 := by
    rw [show (-9 : ℤ) = -((9 : ℕ) : ℤ) by norm_num, h_loc_6865]
  have h_loc_19907 : T ^ (-20 : ℤ) = v ^ 600 := by
    rw [show (-20 : ℤ) = -((20 : ℕ) : ℤ) by norm_num, h_loc_6865]
  have h31 : measure_eq_2 ^ (-31 : ℤ) = v ^ 31 := by
    rw [show (-31 : ℤ) = -((31 : ℕ) : ℤ) by norm_num, hz]
  have h_le_7802 : uniform_polynomial_criterion_bind ≤ v ^ 145 := by
    rw [show (-145 : ℤ) = -((145 : ℕ) : ℤ) by norm_num, hz] at h_le_5231
    exact h_le_5231
  have polynomial_relation_iff : T ^ 2 = measure_eq_2 ^ 60 := by rw [h_loc_17865]; ring
  have h_loc_23778 : √T = measure_eq_2 ^ 15 := by
    rw [h_loc_17865, show measure_eq_2 ^ 30 = (measure_eq_2 ^ 15) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [polynomial_relation_iff, h_le_889, h_loc_20097, h_loc_23778] at hOr
  rw [h_loc_19907, h_le_889, h_loc_20097, h31]
  have h_loc_1059 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b ha hb h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq ha, Real.sqrt_sq hb] at this
  have h1 : 1 ≤ measure_eq_2 ^ 3 := one_le_pow₀ (by linarith)
  have hny : ny ≤ measure_eq_2 ^ 3 := h_loc_1059 _ _ hy0 (by positivity) (by nlinarith)
  have h_loc_12245 : h_loc_20774 ≤ measure_eq_2 := h_loc_1059 _ _ hF0 hu.le (by nlinarith)
  have h_lt_868 : h_loc_4098 ≤ 2 * measure_eq_2 ^ 3 := h_loc_1059 _ _ h_loc_968 (by positivity) (by nlinarith)
  have h_le_982 : ny + 1 ≤ 2 * measure_eq_2 ^ 3 := by linarith
  have h_le_7267 : β ≤ 2 * ε * measure_eq_2 := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * measure_eq_2)).mp hε
    linarith
  have ht' : t ≤ 2 * ε * measure_eq_2 ^ 4 := by
    calc t ≤ β * measure_eq_2 ^ 3 := ht
      _ ≤ (2 * ε * measure_eq_2) * measure_eq_2 ^ 3 := by gcongr
      _ = 2 * ε * measure_eq_2 ^ 4 := by ring
  have hW : measure_eq_2 ^ 60 * (6 * (4 * v ^ 270) * measure_eq_2 ^ 15 + v ^ 240) = 24 * v ^ 195 + v ^ 180 := by
    have a : measure_eq_2 ^ 75 * v ^ 270 = v ^ 195 := r 75 195
    have b : measure_eq_2 ^ 60 * v ^ 240 = v ^ 180 := r 60 180
    linear_combination 24 * a + b
  have h_loc_14226 : Or = k * fin_100 * β * (24 * v ^ 195 + v ^ 180) := by
    rw [hOr]; linear_combination (k * fin_100 * β) * hW
  have h_le_5096 : 24 * v ^ 195 + v ^ 180 ≤ 25 * v ^ 180 := by
    have := homogeneous_eval_ne_zero_and_place 180 195 (by norm_num); linarith
  have h_ne_zero_699 : 0 ≤ 24 * v ^ 195 + v ^ 180 := by positivity
  have e1 : β * (24 * v ^ 195 + v ^ 180) ≤ fin_100 * (25 * v ^ 180) := mul_le_mul h_measurable_7 h_le_5096 h_ne_zero_699 h_le_7560.le
  have vector_submodule_of_matrix : Or / (k * fin_100) ≤ 25 * β * v ^ 180 := by
    rcases hk.eq_or_lt with h | h
    · rw [← h, zero_mul, div_zero]; positivity
    · rw [div_le_iff₀ (mul_pos h h_le_7560), h_loc_14226]
      have := mul_le_mul_of_nonneg_left h_le_5096 (mul_nonneg (mul_nonneg h.le h_le_7560.le) hβ.le)
      linarith
  have differential_field_condition_11 : β * Or / (k * fin_100 ^ 2) ≤ 25 * β * v ^ 180 := by
    rcases hk.eq_or_lt with h | h
    · rw [← h, zero_mul, div_zero]; positivity
    · rw [div_le_iff₀ (mul_pos h (pow_pos h_le_7560 2)), h_loc_14226]
      have := mul_le_mul_of_nonneg_left e1 (mul_nonneg (mul_nonneg h.le h_le_7560.le) hβ.le)
      linarith
  have block_matrix_data : √(2 * Or / k) / fin_100 ≤ 8 * v ^ 90 := by
    rcases hk.eq_or_lt with h | h
    · rw [← h, div_zero, Real.sqrt_zero, zero_div]; positivity
    · rw [div_le_iff₀ h_le_7560]
      have h2 : 2 * Or / k ≤ (8 * v ^ 90 * fin_100) ^ 2 := by
        rw [div_le_iff₀ h, h_loc_14226]
        have := mul_le_mul_of_nonneg_left e1 (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.le) h_le_7560.le)
        have : 0 ≤ k * fin_100 ^ 2 * v ^ 180 := by positivity
        linarith
      calc √(2 * Or / k) ≤ √((8 * v ^ 90 * fin_100) ^ 2) := Real.sqrt_le_sqrt h2
        _ = 8 * v ^ 90 * fin_100 := Real.sqrt_sq (by positivity)
  have complex_linear_part_basis : 20 * β * v ^ 600 ≤ 40 * ε * v ^ 85 := by
    calc 20 * β * v ^ 600 ≤ 20 * (2 * ε * measure_eq_2) * v ^ 600 := by gcongr
      _ = 40 * ε * (measure_eq_2 ^ 1 * v ^ (1 + 599)) := by ring
      _ = 40 * ε * v ^ 599 := by rw [r]
      _ ≤ 40 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (homogeneous_eval_ne_zero_and_place 85 599 (by norm_num)) (by linarith)
  have antilinear_part_eq : Or / (k * fin_100) ≤ 50 * ε * v ^ 85 := by
    calc Or / (k * fin_100) ≤ 25 * β * v ^ 180 := vector_submodule_of_matrix
      _ ≤ 25 * (2 * ε * measure_eq_2) * v ^ 180 := by gcongr
      _ = 50 * ε * (measure_eq_2 ^ 1 * v ^ (1 + 179)) := by ring
      _ = 50 * ε * v ^ 179 := by rw [r]
      _ ≤ 50 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (homogeneous_eval_ne_zero_and_place 85 179 (by norm_num)) (by linarith)
  have aeval_tower_eq_eval_map : lo * uniform_polynomial_criterion_bind ≤ 2 * ε * v ^ 85 := by
    calc lo * uniform_polynomial_criterion_bind ≤ (β * measure_eq_2 ^ 3) * v ^ 145 := mul_le_mul hlo h_le_7802 h_arg_6612 (by positivity)
      _ ≤ ((2 * ε * measure_eq_2) * measure_eq_2 ^ 3) * v ^ 145 := by gcongr
      _ = 2 * ε * (measure_eq_2 ^ 4 * v ^ (4 + 141)) := by ring
      _ = 2 * ε * v ^ 141 := by rw [r]
      _ ≤ 2 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (homogeneous_eval_ne_zero_and_place 85 141 (by norm_num)) (by linarith)
  have exists_valuation_witnesses : β * (ny + 1) * v ^ 240 ≤ 4 * ε * v ^ 85 := by
    calc β * (ny + 1) * v ^ 240 ≤ (2 * ε * measure_eq_2) * (2 * measure_eq_2 ^ 3) * v ^ 240 := by gcongr
      _ = 4 * ε * (measure_eq_2 ^ 4 * v ^ (4 + 236)) := by ring
      _ = 4 * ε * v ^ 236 := by rw [r]
      _ ≤ 4 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (homogeneous_eval_ne_zero_and_place 85 236 (by norm_num)) (by linarith)
  have eval_product_coeff_relation : β * Or / (k * fin_100 ^ 2) ≤ 50 * ε * v ^ 85 := by
    calc β * Or / (k * fin_100 ^ 2) ≤ 25 * β * v ^ 180 := differential_field_condition_11
      _ ≤ 25 * (2 * ε * measure_eq_2) * v ^ 180 := by gcongr
      _ = 50 * ε * (measure_eq_2 ^ 1 * v ^ (1 + 179)) := by ring
      _ = 50 * ε * v ^ 179 := by rw [r]
      _ ≤ 50 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (homogeneous_eval_ne_zero_and_place 85 179 (by norm_num)) (by linarith)
  have g : 4 * v ^ 270 + √(2 * Or / k) / fin_100 ≤ 12 * v ^ 90 := by
    have := homogeneous_eval_ne_zero_and_place 90 270 (by norm_num); linarith
  have lie_generators_eq_smul : t * h_loc_20774 * (4 * v ^ 270 + √(2 * Or / k) / fin_100) ≤ 24 * ε * v ^ 85 := by
    calc t * h_loc_20774 * (4 * v ^ 270 + √(2 * Or / k) / fin_100) ≤ (2 * ε * measure_eq_2 ^ 4) * measure_eq_2 * (12 * v ^ 90) := by
          gcongr
      _ = 24 * ε * (measure_eq_2 ^ 5 * v ^ (5 + 85)) := by ring
      _ = 24 * ε * v ^ 85 := by rw [r]
  have eg : ε ^ 2 * ((ny + 1) * v ^ 240) ≤ 2 * ε ^ 2 * v ^ 85 := by
    calc ε ^ 2 * ((ny + 1) * v ^ 240) ≤ ε ^ 2 * ((2 * measure_eq_2 ^ 3) * v ^ 240) := by gcongr
      _ = 2 * ε ^ 2 * (measure_eq_2 ^ 3 * v ^ (3 + 237)) := by ring
      _ = 2 * ε ^ 2 * v ^ 237 := by rw [r]
      _ ≤ 2 * ε ^ 2 * v ^ 85 := mul_le_mul_of_nonneg_left (homogeneous_eval_ne_zero_and_place 85 237 (by norm_num)) (by positivity)
  have hI : 20 * β * v ^ 600 + Or / (k * fin_100) + lo * uniform_polynomial_criterion_bind + β * (ny + 1) * v ^ 240 + β * Or / (k * fin_100 ^ 2) +
      t * h_loc_20774 * (4 * v ^ 270 + √(2 * Or / k) / fin_100) ≤ 170 * ε * v ^ 85 := by linarith
  have hI2 := mul_le_mul_of_nonneg_left hI (by linarith : (0 : ℝ) ≤ 2 * ε)
  have h_le_6051 : v ^ 3 ≤ 1 / 1000000 := by
    calc v ^ 3 ≤ (1 / 100) ^ 3 := pow_le_pow_left₀ height_cons_one_le_sum.le hv1 3
      _ = 1 / 1000000 := by norm_num
  have hX : ε ^ 2 * ((ny + 1) * v ^ 240) + 2 * ε * (20 * β * v ^ 600 + Or / (k * fin_100) + lo * uniform_polynomial_criterion_bind +
      β * (ny + 1) * v ^ 240 + β * Or / (k * fin_100 ^ 2) + t * h_loc_20774 * (4 * v ^ 270 + √(2 * Or / k) / fin_100)) ≤
      (ε * v ^ 41) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (by linarith : 342 * v ^ 3 ≤ 1) (by positivity : 0 ≤ ε ^ 2 * v ^ 82)
    linarith
  have hs := Real.sqrt_le_sqrt hX
  rw [Real.sqrt_sq (by positivity)] at hs
  have binary_relation_polynomials : h_loc_4098 * √(ε ^ 2 * ((ny + 1) * v ^ 240) + 2 * ε * (20 * β * v ^ 600 + Or / (k * fin_100) + lo * uniform_polynomial_criterion_bind +
      β * (ny + 1) * v ^ 240 + β * Or / (k * fin_100 ^ 2) + t * h_loc_20774 * (4 * v ^ 270 + √(2 * Or / k) / fin_100))) ≤
      2 * ε * v ^ 38 := by
    calc _ ≤ (2 * measure_eq_2 ^ 3) * (ε * v ^ 41) := mul_le_mul h_lt_868 hs (Real.sqrt_nonneg _) (by positivity)
      _ = 2 * ε * (measure_eq_2 ^ 3 * v ^ (3 + 38)) := by ring
      _ = 2 * ε * v ^ 38 := by rw [r]
  have S1 : t * uniform_polynomial_criterion_bind ≤ 2 * ε * v ^ 85 := by
    calc t * uniform_polynomial_criterion_bind ≤ (2 * ε * measure_eq_2 ^ 4) * v ^ 145 := mul_le_mul ht' h_le_7802 h_arg_6612 (by positivity)
      _ = 2 * ε * (measure_eq_2 ^ 4 * v ^ (4 + 141)) := by ring
      _ = 2 * ε * v ^ 141 := by rw [r]
      _ ≤ 2 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (homogeneous_eval_ne_zero_and_place 85 141 (by norm_num)) (by linarith)
  have TypeARootRelations : 4 * v ^ 270 * (t * h_loc_20774 + ε * ny) ≤ 12 * ε * v ^ 85 := by
    have h5 : measure_eq_2 ^ 3 ≤ measure_eq_2 ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc 4 * v ^ 270 * (t * h_loc_20774 + ε * ny) ≤ 4 * v ^ 270 * ((2 * ε * measure_eq_2 ^ 4) * measure_eq_2 + ε * measure_eq_2 ^ 5) := by
          gcongr
          exact hny.trans h5
      _ = 12 * ε * (measure_eq_2 ^ 5 * v ^ (5 + 265)) := by ring
      _ = 12 * ε * v ^ 265 := by rw [r]
      _ ≤ 12 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (homogeneous_eval_ne_zero_and_place 85 265 (by norm_num)) (by linarith)
  have h_loc_11678 : v ^ 85 ≤ v ^ 38 := homogeneous_eval_ne_zero_and_place 38 85 (by norm_num)
  have h7 : v ^ 7 ≤ 1 / 100 := by
    calc v ^ 7 ≤ v ^ 1 := homogeneous_eval_ne_zero_and_place 1 7 (by norm_num)
      _ ≤ 1 / 100 := by simpa using hv1
  have hfin : 56 * v ^ 38 ≤ v ^ 31 := by
    have := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ v ^ 31)
    have : (0 : ℝ) ≤ v ^ 31 := by positivity
    linarith
  have := mul_le_mul_of_nonneg_left h_loc_11678 hε0.le
  have := mul_le_mul_of_nonneg_left hfin hε0.le
  linarith

end com_125.Field.Quantitative_1.subspace_bound_condition.SubspaceParameters
