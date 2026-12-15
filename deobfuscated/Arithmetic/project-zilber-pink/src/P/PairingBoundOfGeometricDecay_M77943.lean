import Mathlib
import P.ExistsChartForParameterFiber_M36307

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ContinuousDifferentiability_1.K

open Metric Set Module

noncomputable section

namespace continuous_derivative_bound_3

open mutual_dependence_and_separation_1

theorem imaginary_part_div_six (z : ℂ) : (z / 6).im = z.im / 6 := by simp

theorem norm_product_sixth_power (z : ℂ) : ‖EllipticFunctionArithmetic.eval_product_coeff_relation z‖ = ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ^ 6 := by
  rw [norm_q_param_1, norm_q_param_1, ← Real.exp_nat_mul, imaginary_part_div_six]
  congr 1
  push_cast
  ring

theorem norm_eval_div_six_le {z : ℂ} (h : 12 ≤ z.im) : ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ≤ 1 / 10 ^ 5 := by
  rw [norm_q_param_1, Real.exp_neg, inv_eq_one_div, imaginary_part_div_six]
  apply one_div_le_one_div_of_le (by norm_num)
  have e1 : Real.exp 12 ≤ Real.exp (2 * Real.pi * (z.im / 6)) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
  have e2 : (27 / 10 : ℝ) ^ 12 ≤ Real.exp 1 ^ 12 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 12
  rw [Real.exp_one_pow] at e2
  have spe_100 : ((12 : ℕ) : ℝ) = 12 := by norm_num
  rw [spe_100] at e2
  have finite_prime_condition_of_max_valuation_diff : (10 : ℝ) ^ 5 ≤ (27 / 10) ^ 12 := by norm_num
  linarith

theorem specialized_y_eq_d {z : ℂ} (h : 12 ≤ z.im) : z.im * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ≤ 1 / 72 := by
  have frame_residual : (0 : ℝ) ≤ z.im := by linarith
  have e1 : ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ≤ Real.exp (-z.im) := by
    rw [norm_q_param_1, imaginary_part_div_six]
    exact Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
  have e2 := Real.pow_div_factorial_le_exp z.im frame_residual 4
  have f : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [f] at e2
  have spe_100 : Real.exp (-z.im) * Real.exp z.im = 1 := by rw [← Real.exp_add]; simp
  have p := Real.exp_pos (-z.im)
  have k : z.im ^ 4 * Real.exp (-z.im) ≤ 24 := by
    have a := mul_le_mul_of_nonneg_left e2 p.le
    have b : z.im ^ 4 * Real.exp (-z.im) = 24 * (Real.exp (-z.im) * (z.im ^ 4 / 24)) := by ring
    rw [b]
    nlinarith
  have h_le_4472 : (1728 : ℝ) ≤ z.im ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 12) h 3
    norm_num at this
    linarith
  have mul_106 : z.im * Real.exp (-z.im) ≤ 1 / 72 := by
    have a := mul_le_mul_of_nonneg_left h_le_4472 (mul_nonneg frame_residual p.le)
    nlinarith
  have := mul_le_mul_of_nonneg_left e1 frame_residual
  linarith

theorem pairing_bound_of_geometric_decay (h0 : complex_block_matrix) {z : ℂ} (h : 12 ≤ z.im) :
    ‖component_mul_projection_apply z - 1‖ ≤ 120 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ^ 6 ∧ ‖complex_auxiliary_function_1 z - 1‖ ≤ 1200 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ^ 6 ∧
    ‖projection_relations_vanish z - 1‖ ≤ 2520 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ^ 6 ∧ 9 / 10 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ≤ ‖complex_transform z‖ ∧
    ‖complex_transform z‖ ≤ 11 / 10 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ∧ ‖complex_transform z / EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6) - 1‖ ≤ 10 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ^ 6 := by
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul⟩ := h0.2 z (by linarith)
  rw [norm_product_sixth_power] at a1 a2 a3 le_one_sub_inv_mul
  have inverse_matrix_relations := norm_nonneg (EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6))
  have q : 10 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ^ 6 ≤ 1 / 10 := by
    have := pow_le_pow_left₀ inverse_matrix_relations (norm_eval_div_six_le h) 6
    norm_num at this
    linarith
  have t0 : EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have eval_sum_smul_basis : ‖complex_transform z‖ = ‖complex_transform z / EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ := by
    rw [← norm_mul, div_mul_cancel₀ _ t0]
  have evr_100 := norm_le_one_add_of_sub le_one_sub_inv_mul
  have blm_100 := one_sub_le_norm_1 le_one_sub_inv_mul
  refine ⟨a1, a2, a3, ?_, ?_, le_one_sub_inv_mul⟩
  · rw [eval_sum_smul_basis]; exact mul_le_mul_of_nonneg_right (by linarith) inverse_matrix_relations
  · rw [eval_sum_smul_basis]; exact mul_le_mul_of_nonneg_right (by linarith) inverse_matrix_relations

theorem elliptic_product_pow_bound {z : ℂ} (h : 12 ≤ z.im) : ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ^ 6 ≤ 1 / 10 ^ 30 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_eval_div_six_le h) 6
  norm_num at this ⊢
  linarith

def normalized_coordinate_ratio (z : ℂ) : ℂ := prod_ratio_le_of_pointwise_le z * EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6) ^ 2

theorem weighted_transform_of_iteration (z : ℂ) : HasDerivAt (fun w => EllipticFunctionArithmetic.eval_product_coeff_relation (w / 6)) (EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6) * (complex_normalization_constant / 6)) z := by
  have k : HasDerivAt (fun w => EllipticFunctionArithmetic.eval_product_coeff_relation (w / 6)) (Complex.exp (complex_normalization_constant * (z / 6)) * (complex_normalization_constant * (1 / 6))) z :=
    (((hasDerivAt_id z).div_const (6 : ℂ)).const_mul complex_normalization_constant).cexp
  exact k.congr_deriv (by rw [show Complex.exp (complex_normalization_constant * (z / 6)) = EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6) from rfl]; ring)

theorem coordinate_ratio_close_to_one (h0 : complex_block_matrix) {z : ℂ} (h : 12 ≤ z.im) : ‖normalized_coordinate_ratio z - 1‖ ≤ 1 / 100 := by
  obtain ⟨-, a2, -, s1, -, le_one_sub_inv_mul⟩ := pairing_bound_of_geometric_decay h0 h
  have q := elliptic_product_pow_bound h
  have t0 : EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have decode_assignment : 0 < ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ := norm_pos_iff.2 t0
  have s0 : complex_transform z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) s1)
  set s := complex_transform z / EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6) with hs
  have sl := one_sub_le_norm_1 le_one_sub_inv_mul
  have sh := norm_le_one_add_of_sub le_one_sub_inv_mul
  have h_ne_zero_585 : s ≠ 0 := div_ne_zero s0 t0
  have e : normalized_coordinate_ratio z - 1 = (complex_auxiliary_function_1 z - 1 - (s - 1) * (s + 1)) / s ^ 2 := by
    simp only [normalized_coordinate_ratio, prod_ratio_le_of_pointwise_le, hs]
    field_simp
    ring
  rw [e, norm_div, norm_pow]
  have n1 : ‖s + 1‖ ≤ 3 := by
    have := norm_add_le (s - 1) 2
    rw [show s - 1 + 2 = s + 1 by ring] at this
    simp only [Complex.norm_ofNat] at this
    linarith
  have power_growth_estimate_of_le_pow : ‖complex_auxiliary_function_1 z - 1 - (s - 1) * (s + 1)‖ ≤ 1230 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ^ 6 := by
    have := norm_sub_le (complex_auxiliary_function_1 z - 1) ((s - 1) * (s + 1))
    rw [norm_mul] at this
    nlinarith [norm_nonneg (s - 1), norm_nonneg (s + 1)]
  have polynomial_bound_by_sixth_power : (81 / 100 : ℝ) ≤ ‖s‖ ^ 2 := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem complex_transform_product_relation (h0 : complex_block_matrix) {z : ℂ} (hz : z ∈ EllipticFunctionArithmetic.matrix_point_compatibility) :
    HasDerivAt normalized_coordinate_ratio (complex_normalization_constant / 3 * EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6) ^ 2 * (prod_ratio_le_of_pointwise_le z - complex_transform z * lift_compatibility_of_intertwining z)) z := by
  obtain ⟨-, -, -, -, -, d2, -⟩ := h0.1 z hz
  have k := d2.mul ((weighted_transform_of_iteration z).pow 2)
  refine k.congr_deriv ?_
  simp only [Nat.cast_ofNat, Pi.pow_apply]
  ring

theorem complex_transform_error_bound (h0 : complex_block_matrix) {z : ℂ} (h : 12 ≤ z.im) :
    ‖complex_normalization_constant / 3 * EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6) ^ 2 * (prod_ratio_le_of_pointwise_le z - complex_transform z * lift_compatibility_of_intertwining z)‖ ≤ 1 / 10 ^ 20 := by
  obtain ⟨-, a2, a3, s1, -, le_one_sub_inv_mul⟩ := pairing_bound_of_geometric_decay h0 h
  have q := elliptic_product_pow_bound h
  have t0 : EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have decode_assignment : 0 < ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ := norm_pos_iff.2 t0
  have s0 : complex_transform z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) s1)
  set s := complex_transform z / EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6) with hs
  have sl := one_sub_le_norm_1 le_one_sub_inv_mul
  have h_ne_zero_585 : s ≠ 0 := div_ne_zero s0 t0
  have e : complex_normalization_constant / 3 * EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6) ^ 2 * (prod_ratio_le_of_pointwise_le z - complex_transform z * lift_compatibility_of_intertwining z) = complex_normalization_constant / 3 * ((complex_auxiliary_function_1 z - 1) - (projection_relations_vanish z - 1)) / s ^ 2 := by
    simp only [prod_ratio_le_of_pointwise_le, lift_compatibility_of_intertwining, hs]
    field_simp
    ring
  rw [e, norm_div, norm_mul, norm_pow, norm_div]
  simp only [Complex.norm_ofNat]
  have power_growth_estimate_of_le_pow : ‖(complex_auxiliary_function_1 z - 1) - (projection_relations_vanish z - 1)‖ ≤ 3720 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ^ 6 :=
    (norm_sub_le _ _).trans (by linarith)
  have polynomial_bound_by_sixth_power : (81 / 100 : ℝ) ≤ ‖s‖ ^ 2 := by nlinarith
  have t := norm_normalization_constant_le_seven
  rw [div_le_iff₀ (by linarith)]
  have := mul_le_mul t power_growth_estimate_of_le_pow (norm_nonneg _) (by linarith [norm_nonneg complex_normalization_constant])
  nlinarith [norm_nonneg ((complex_auxiliary_function_1 z - 1) - (projection_relations_vanish z - 1))]

end continuous_derivative_bound_3

end

end ContinuousDifferentiability_1.K
