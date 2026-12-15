module

public import Mathlib

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.ExponentialEstimates_1

theorem valuation_derivation_change_le (prime_weight_condition_4 : ℝ) {k local_pair_relation a H : ℕ} (hk : 1 ≤ k) (hlo_118 : 1 ≤ local_pair_relation) (ha : 1 ≤ a) (hH : 1 ≤ H) {SL : ℝ}
    (special_linear : SL ≤ k * (k * Real.log (2 * H))) :
    (k * (2 * local_pair_relation : ℕ) ^ 2 * Real.log 4 + prime_weight_condition_4 * (k * (2 * local_pair_relation) : ℕ) * Real.log (2 * (k * (2 * local_pair_relation) : ℕ))) +
        Real.log a * (k * local_pair_relation) + 2 * (2 * local_pair_relation : ℕ) * SL +
        2 * Real.log (Real.exp 1 * k) * ((2 * local_pair_relation : ℕ) * ((k * (2 * local_pair_relation)) : ℕ)) ≤
      (max prime_weight_condition_4 0 + 5) * k * (2 * local_pair_relation : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
        (max prime_weight_condition_4 0 + 5) * k ^ 2 * (2 * local_pair_relation : ℕ) * Real.log (2 * a * H * k * (2 * local_pair_relation : ℕ)) := by
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by linarith
  have h_le_389 : (2 : ℝ) ≤ ((2 * local_pair_relation : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * local_pair_relation)
  have h_loc_23131 : (local_pair_relation : ℝ) ≤ ((2 * local_pair_relation : ℕ) : ℝ) := by exact_mod_cast (by omega : local_pair_relation ≤ 2 * local_pair_relation)
  have h_loc_409 : (0 : ℝ) ≤ local_pair_relation := by positivity
  have h_le_7275 : (((k * (2 * local_pair_relation)) : ℕ) : ℝ) = k * ((2 * local_pair_relation : ℕ) : ℝ) := by push_cast; ring
  have harnack_imaginary_part : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hle_101 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  set R : ℝ := ((2 * local_pair_relation : ℕ) : ℝ) with hR
  set L1 := Real.log (Real.exp 1 * k) with h_arg_3623
  set L2 := Real.log (2 * a * H * k * R) with h_arg_10057
  have h_loc_23798 : (1 : ℝ) ≤ k * R := one_le_mul_of_one_le_of_one_le val_151 (by linarith)
  have h_loc_23399 : (1 : ℝ) ≤ H * (k * R) := one_le_mul_of_one_le_of_one_le hle_101 h_loc_23798
  have h_loc_15676 : 2 * a * H * k * R = 2 * a * (H * (k * R)) := by ring
  have h_le_2529 : Real.log a ≤ L2 := Real.log_le_log (by linarith) (by rw [h_loc_15676]; nlinarith)
  have h_le_2309 : Real.log (2 * H) ≤ L2 := by
    refine Real.log_le_log (by linarith) ?_
    have : 2 * a * H * k * R = (2 * H) * (a * (k * R)) := by ring
    rw [this]
    have h1 : (1 : ℝ) ≤ a * (k * R) := one_le_mul_of_one_le_of_one_le harnack_imaginary_part h_loc_23798
    nlinarith
  have h_le_7840 : Real.log (2 * (k * R)) ≤ L2 := by
    refine Real.log_le_log (by linarith) ?_
    have : 2 * a * H * k * R = (2 * (k * R)) * (a * H) := by ring
    rw [this]
    have h1 : (1 : ℝ) ≤ a * H := one_le_mul_of_one_le_of_one_le harnack_imaginary_part hle_101
    nlinarith
  have h_le_5084 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hL2 : 0 ≤ L2 := h_le_5084.trans h_le_2309
  have h_ne_zero_180 : 0 ≤ Real.log (2 * (k * R)) := Real.log_nonneg (by linarith)
  have coefficient_norm_4 : 1 ≤ L1 := by
    rw [h_arg_3623, Real.log_mul (Real.exp_pos 1).ne' matrix_comparison_of_local_data.ne', Real.log_exp]
    linarith [Real.log_nonneg val_151]
  have h_le_4077 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  rw [h_le_7275]
  have e2 : 2 * L1 * (R * (k * R)) = 2 * (k * R ^ 2 * L1) := by ring
  rw [e2]
  have g1 : k * R ^ 2 * Real.log 4 ≤ 3 * (k * R ^ 2 * L1) := by
    have := mul_le_mul_of_nonneg_left (h_le_4077.trans (by linarith : (3 : ℝ) ≤ 3 * L1))
      (by positivity : (0 : ℝ) ≤ k * R ^ 2)
    linarith
  have h_le_515 : (k : ℝ) * R ≤ k ^ 2 * R := by
    have h : (k : ℝ) ≤ k ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_right matrix_comparison_of_local_data.le val_151
    exact mul_le_mul_of_nonneg_right h (by linarith)
  have hx0 : 0 ≤ k * R * Real.log (2 * (k * R)) := mul_nonneg (by positivity) h_ne_zero_180
  have hx1 : k * R * Real.log (2 * (k * R)) ≤ k ^ 2 * R * L2 := by
    have h1 := mul_le_mul_of_nonneg_left h_le_7840 (by positivity : (0 : ℝ) ≤ k * R)
    have h2 := mul_le_mul_of_nonneg_right h_le_515 hL2
    linarith
  have g2 : prime_weight_condition_4 * (k * R) * Real.log (2 * (k * R)) ≤ max prime_weight_condition_4 0 * (k ^ 2 * R * L2) := by
    have h3 := mul_le_mul_of_nonneg_right (le_max_left prime_weight_condition_4 0) hx0
    have h4 := mul_le_mul_of_nonneg_left hx1 (le_max_right prime_weight_condition_4 0)
    linarith
  have lift_compatibility_of_intertwining : Real.log a * (k * local_pair_relation) ≤ k ^ 2 * R * L2 := by
    have h1 : (k : ℝ) * local_pair_relation ≤ k ^ 2 * R := (mul_le_mul_of_nonneg_left h_loc_23131 matrix_comparison_of_local_data.le).trans h_le_515
    have := mul_le_mul h_le_2529 h1 (by positivity) hL2
    linarith
  have level_subgroup_of_matrix_and_polynomial : 2 * R * SL ≤ 2 * (k ^ 2 * R * L2) := by
    have h1 : SL ≤ k ^ 2 * L2 := by
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_le_2309 matrix_comparison_of_local_data.le) matrix_comparison_of_local_data.le
      have e : (k : ℝ) * (k * L2) = k ^ 2 * L2 := by ring
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * R)
    linarith
  have polynomial_bound_of_joint_filtration : 0 ≤ max prime_weight_condition_4 0 * (k * R ^ 2 * L1) := mul_nonneg (le_max_right _ _) (by positivity)
  have determinant_bounds_of_local_subgroups : 0 ≤ k ^ 2 * R * L2 := mul_nonneg (by positivity) hL2
  linarith

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.ExponentialEstimates_1
