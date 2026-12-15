import Mathlib
import P.ExistsNormalizedMomentDerivative_M72874

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ContinuousDifferentiability_1.K

open Metric Set Module

noncomputable section

namespace continuous_derivative_bound_3

open mutual_dependence_and_separation_1

theorem complex_period_components (e : ℂ) : (-(complex_normalization_constant / 3) * e).im = -(2 * Real.pi / 3) * e.re ∧
    (-(complex_normalization_constant / 3) * e).re = 2 * Real.pi / 3 * e.im ∧ (complex_normalization_constant / 6 * e).im = Real.pi / 3 * e.re := by
  simp only [complex_normalization_constant]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> first | ring1 | (ring_nf; simp)

theorem hom_100 (h0 : complex_block_matrix) {z : ℂ} (h : 12 ≤ z.im) :
    complex_transform z ≠ 0 ∧ complex_auxiliary_function_1 z ≠ 0 ∧ prod_ratio_le_of_pointwise_le z ≠ 0 ∧ prod_ratio_le_of_pointwise_le z * dou_100 z = 1 ∧ complex_transform z * lift_compatibility_of_intertwining z * dou_100 z = projection_relations_vanish z / complex_auxiliary_function_1 z ∧
    9 / 10 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ≤ ‖complex_transform z‖ ∧ ‖complex_transform z‖ ≤ 11 / 10 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ∧
    4 / 5 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ^ 2 ≤ ‖dou_100 z‖ ∧ ‖dou_100 z‖ ≤ 13 / 10 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ^ 2 ∧
    ‖component_mul_projection_apply z - 1‖ ≤ 120 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ^ 6 ∧ ‖projection_relations_vanish z / complex_auxiliary_function_1 z - 1‖ ≤ 3800 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ^ 6 ∧
    ‖complex_transform z * (commute_or_bounded_common_multiple z - lift_compatibility_of_intertwining z * dou_100 z)‖ ≤ 4000 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ^ 6 := by
  obtain ⟨a1, a2, a3, s1, s2, -⟩ := pairing_bound_of_geometric_decay h0 h
  have q := elliptic_product_pow_bound h
  set E := ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ with hE
  have inverse_matrix_relations : 0 < E := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have s0 : complex_transform z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) s1)
  have entry_condition : 0 ≤ E ^ 6 := by positivity
  have ql := one_sub_le_norm_1 a2
  have exists_ring_realization_of_stabilizer := norm_le_one_add_of_sub a2
  have h_loc_17374 : 99 / 100 ≤ ‖complex_auxiliary_function_1 z‖ := by linarith
  have h_le_543 : ‖complex_auxiliary_function_1 z‖ ≤ 101 / 100 := by linarith
  have padic_valuation_scale : 0 < ‖complex_auxiliary_function_1 z‖ := by linarith
  have q0 : complex_auxiliary_function_1 z ≠ 0 := norm_pos_iff.1 padic_valuation_scale
  have symmetric_shear_conjugation : prod_ratio_le_of_pointwise_le z ≠ 0 := div_ne_zero q0 (pow_ne_zero 2 s0)
  have hc : prod_ratio_le_of_pointwise_le z * dou_100 z = 1 := mul_inv_cancel₀ symmetric_shear_conjugation
  have pairing_condition_of_abs_det_le : dou_100 z = complex_transform z ^ 2 / complex_auxiliary_function_1 z := by simp only [dou_100, prod_ratio_le_of_pointwise_le, inv_div]
  have hsg : complex_transform z * lift_compatibility_of_intertwining z * dou_100 z = projection_relations_vanish z / complex_auxiliary_function_1 z := by
    rw [pairing_condition_of_abs_det_le]
    simp only [lift_compatibility_of_intertwining]
    field_simp
  have nz : ‖dou_100 z‖ = ‖complex_transform z‖ ^ 2 / ‖complex_auxiliary_function_1 z‖ := by rw [pairing_condition_of_abs_det_le, norm_div, norm_pow]
  have d : ‖projection_relations_vanish z / complex_auxiliary_function_1 z - 1‖ ≤ 3800 * E ^ 6 := by
    have e1 : projection_relations_vanish z / complex_auxiliary_function_1 z - 1 = ((projection_relations_vanish z - 1) - (complex_auxiliary_function_1 z - 1)) / complex_auxiliary_function_1 z := by field_simp; ring
    rw [e1, norm_div, div_le_iff₀ padic_valuation_scale]
    have := norm_sub_le (projection_relations_vanish z - 1) (complex_auxiliary_function_1 z - 1)
    have := mul_le_mul_of_nonneg_left h_loc_17374 (by positivity : (0 : ℝ) ≤ 3800 * E ^ 6)
    linarith
  have hP : complex_transform z * (commute_or_bounded_common_multiple z - lift_compatibility_of_intertwining z * dou_100 z) = component_mul_projection_apply z - projection_relations_vanish z / complex_auxiliary_function_1 z := by
    rw [mul_sub, ← mul_assoc, hsg]
    simp only [commute_or_bounded_common_multiple]
    field_simp
  have sl2 := pow_le_pow_left₀ (by positivity) s1 2
  have monomial_product_adds_weights := pow_le_pow_left₀ (by positivity) s2 2
  rw [mul_pow] at sl2 monomial_product_adds_weights
  norm_num at sl2 monomial_product_adds_weights
  refine ⟨s0, q0, symmetric_shear_conjugation, hc, hsg, s1, s2, ?_, ?_, a1, d, ?_⟩
  · rw [nz, le_div_iff₀ padic_valuation_scale]
    have := mul_le_mul_of_nonneg_left h_le_543 (by positivity : (0 : ℝ) ≤ 4 / 5 * E ^ 2)
    linarith
  · rw [nz, div_le_iff₀ padic_valuation_scale]
    have := mul_le_mul_of_nonneg_left h_loc_17374 (by positivity : (0 : ℝ) ≤ 13 / 10 * E ^ 2)
    linarith
  · rw [hP]
    have := norm_sub_le (component_mul_projection_apply z - 1) (projection_relations_vanish z / complex_auxiliary_function_1 z - 1)
    rw [show component_mul_projection_apply z - 1 - (projection_relations_vanish z / complex_auxiliary_function_1 z - 1) = component_mul_projection_apply z - projection_relations_vanish z / complex_auxiliary_function_1 z by ring] at this
    linarith

end continuous_derivative_bound_3

end

end ContinuousDifferentiability_1.K
