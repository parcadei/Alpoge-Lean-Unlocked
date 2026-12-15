import Mathlib
import P.HomogeneousVanishingBound_M68294

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ContinuousDifferentiability_1.K

open Metric Set Module

noncomputable section

namespace continuous_derivative_bound_3

open mutual_dependence_and_separation_1

theorem cusp_norm_bounds (h0 : complex_block_matrix) {z : ℂ} (h1 : 12 ≤ z.im) :
    0 < ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ∧ ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ≤ 1 / 10 ^ 5 ∧ z.im * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ≤ 1 / 72 ∧
    16 / 25 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ^ 4 ≤ ‖dou_100 z‖ ^ 2 ∧ ‖dou_100 z‖ ^ 2 ≤ 169 / 100 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ^ 4 ∧
    ‖dou_100 z‖ ^ 2 ≤ 1 ∧ ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ^ 6 ≤ 1 / 10 ^ 9 * ‖dou_100 z‖ ^ 2 ∧
    ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ^ 6 ≤ 1 / 10 ^ 5 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ^ 5 ∧ ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ^ 2 ≤ 1 / 10 ^ 10 ∧
    ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ^ 4 ≤ 1 / 10 ^ 20 := by
  obtain ⟨-, -, -, -, -, -, -, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, -⟩ := hom_100 h0 h1
  have adjoin_complex_parameters := norm_eval_div_six_le h1
  have specialized_y_eq_d := specialized_y_eq_d h1
  set E := ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ with hE
  have inverse_matrix_relations : 0 < E := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have E2 : E ^ 2 ≤ 1 / 10 ^ 10 := by
    have := pow_le_pow_left₀ inverse_matrix_relations.le adjoin_complex_parameters 2
    norm_num at this ⊢
    linarith
  have finitary_prime_condition : E ^ 4 ≤ 1 / 10 ^ 20 := by
    have := pow_le_pow_left₀ inverse_matrix_relations.le adjoin_complex_parameters 4
    norm_num at this ⊢
    linarith
  have padic_value_prime_zpow : 16 / 25 * E ^ 4 ≤ ‖dou_100 z‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) map_zeta_ratio_inv_action 2
    rw [mul_pow, ← pow_mul] at this
    norm_num at this ⊢
    linarith
  have arithmetic_lie_lift : ‖dou_100 z‖ ^ 2 ≤ 169 / 100 * E ^ 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) determinant_product_equations_of_fintype 2
    rw [mul_pow, ← pow_mul] at this
    norm_num at this ⊢
    linarith
  have FilteredSectionBounds : E ^ 6 ≤ 1 / 10 ^ 9 * ‖dou_100 z‖ ^ 2 := by
    have eval_zero_combination_eq_sq : E ^ 6 = E ^ 2 * E ^ 4 := by ring
    have k := mul_le_mul_of_nonneg_right E2 (by positivity : (0 : ℝ) ≤ E ^ 4)
    have h_le_5600 : 0 ≤ E ^ 4 := by positivity
    linarith
  have h_le_6921 : E ^ 6 ≤ 1 / 10 ^ 5 * E ^ 5 := by
    have eval_zero_combination_eq_sq : E ^ 6 = E * E ^ 5 := by ring
    have := mul_le_mul_of_nonneg_right adjoin_complex_parameters (by positivity : (0 : ℝ) ≤ E ^ 5)
    linarith
  exact ⟨inverse_matrix_relations, adjoin_complex_parameters, specialized_y_eq_d, padic_value_prime_zpow, arithmetic_lie_lift, by linarith, FilteredSectionBounds, h_le_6921, E2, finitary_prime_condition⟩

theorem norm_sub_real_le_one_add_im (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) : ‖z - (a : ℂ)‖ ≤ 1 + z.im := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  rw [abs_of_pos (show 0 < z.im by linarith)]
  linarith

theorem double_pair_transform_quarter_bound (h0 : complex_block_matrix) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖(commute_or_bounded_common_multiple z - lift_compatibility_of_intertwining z * dou_100 z) * (prod_ratio_le_of_pointwise_le z * prod_ratio_le_of_pointwise_le z)‖ < 1 ∧ ‖(z - a) * complex_transform z * (dou_100 z * dou_100 z)‖ ≤ 1 / 4 := by
  obtain ⟨s0, q0, symmetric_shear_conjugation, hc, hsg, s1, s2, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, a1, dl, pb⟩ := hom_100 h0 h1
  obtain ⟨inverse_matrix_relations, adjoin_complex_parameters, specialized_y_eq_d, padic_value_prime_zpow, arithmetic_lie_lift, n1, FilteredSectionBounds, h_le_6921, E2, finitary_prime_condition⟩ := cusp_norm_bounds h0 h1
  have analytic_action_of_algebraic_data := norm_sub_real_le_one_add_im a h1 h2
  set E := ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ with hE
  have n0 : 0 ≤ ‖dou_100 z‖ ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have p1 : ‖(commute_or_bounded_common_multiple z - lift_compatibility_of_intertwining z * dou_100 z) * (prod_ratio_le_of_pointwise_le z * prod_ratio_le_of_pointwise_le z)‖ * (‖complex_transform z‖ * ‖dou_100 z‖ ^ 2) =
        ‖complex_transform z * (commute_or_bounded_common_multiple z - lift_compatibility_of_intertwining z * dou_100 z)‖ := by
      rw [← norm_pow, ← norm_mul, ← norm_mul]
      congr 1
      linear_combination (complex_transform z * (commute_or_bounded_common_multiple z - lift_compatibility_of_intertwining z * dou_100 z) * (prod_ratio_le_of_pointwise_le z * dou_100 z + 1)) * hc
    have m1 : 576 / 1000 * E ^ 5 ≤ ‖complex_transform z‖ * ‖dou_100 z‖ ^ 2 := by
      have := mul_le_mul s1 padic_value_prime_zpow (by positivity) (norm_nonneg _)
      have integral_polynomial_hypothesis_of_aux_conditions : 9 / 10 * E * (16 / 25 * E ^ 4) = 576 / 1000 * E ^ 5 := by ring
      linarith
    have integral_polynomial_hypothesis : 0 < E ^ 5 := by positivity
    by_contra k
    push Not at k
    have := mul_le_mul_of_nonneg_right k (by positivity : (0 : ℝ) ≤ ‖complex_transform z‖ * ‖dou_100 z‖ ^ 2)
    linarith
  · have p2 : ‖(z - a) * complex_transform z * (dou_100 z * dou_100 z)‖ = ‖z - (a : ℂ)‖ * ‖complex_transform z‖ * ‖dou_100 z‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, sq]
    rw [p2]
    have shifted_commutator_sandwich_eq_zero : ‖z - (a : ℂ)‖ * ‖complex_transform z‖ ≤ (1 + z.im) * (11 / 10 * E) :=
      mul_le_mul analytic_action_of_algebraic_data s2 (norm_nonneg _) (by linarith)
    have mul_106 : (1 + z.im) * (11 / 10 * E) ≤ 1 := by nlinarith
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := mul_le_mul (shifted_commutator_sandwich_eq_zero.trans mul_106) (arithmetic_lie_lift.trans (show 169 / 100 * E ^ 4 ≤ 1 / 4 by linarith)) n0
      (by norm_num)
    linarith

theorem norm_correction_le_tenth (h0 : complex_block_matrix) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖complex_transform z * dou_100 z ^ 2 * (1 + (z - a) * complex_normalization_constant * (component_mul_projection_apply z / 6 + 2 / 3 * (projection_relations_vanish z / complex_auxiliary_function_1 z)))‖ ≤ ‖dou_100 z‖ ^ 2 / 10 := by
  obtain ⟨s0, q0, symmetric_shear_conjugation, hc, hsg, s1, s2, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, a1, dl, pb⟩ := hom_100 h0 h1
  obtain ⟨inverse_matrix_relations, adjoin_complex_parameters, specialized_y_eq_d, padic_value_prime_zpow, arithmetic_lie_lift, n1, FilteredSectionBounds, h_le_6921, E2, finitary_prime_condition⟩ := cusp_norm_bounds h0 h1
  have analytic_action_of_algebraic_data := norm_sub_real_le_one_add_im a h1 h2
  set E := ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ with hE
  have n0 : 0 ≤ ‖dou_100 z‖ ^ 2 := by positivity
  have prime_condition_of_torsion_uniformization := norm_normalization_constant_le_seven
  have SmoothMaps : E ^ 6 ≤ 1 / 10 ^ 9 := by nlinarith
  have m : ‖component_mul_projection_apply z / 6 + 2 / 3 * (projection_relations_vanish z / complex_auxiliary_function_1 z)‖ ≤ 5 / 6 + 1 / 10 ^ 6 := by
    refine (norm_add_le _ _).trans ?_
    have k : ‖2 / 3 * (projection_relations_vanish z / complex_auxiliary_function_1 z)‖ = 2 / 3 * ‖projection_relations_vanish z / complex_auxiliary_function_1 z‖ := by
      rw [norm_mul]
      simp only [norm_div, Complex.norm_ofNat]
    rw [k, norm_div]
    simp only [Complex.norm_ofNat]
    have p1 := norm_le_one_add_of_sub a1
    have p2 := norm_le_one_add_of_sub dl
    linarith
  have vector_submodule_of_matrix : ‖1 + (z - a) * complex_normalization_constant * (component_mul_projection_apply z / 6 + 2 / 3 * (projection_relations_vanish z / complex_auxiliary_function_1 z))‖ ≤ 1 + (1 + z.im) * (584 / 100) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_mul]
    have k := mul_le_mul (mul_le_mul analytic_action_of_algebraic_data prime_condition_of_torsion_uniformization (norm_nonneg _) (by linarith)) m (norm_nonneg _) (by positivity)
    have mul_106 : (1 + z.im) * 7 * (5 / 6 + 1 / 10 ^ 6) ≤ (1 + z.im) * (584 / 100) := by nlinarith
    linarith
  rw [norm_mul, norm_mul, norm_pow]
  have shifted_commutator_sandwich_eq_zero := mul_le_mul s2 vector_submodule_of_matrix (norm_nonneg _) (by positivity)
  have mul_106 : 11 / 10 * E * (1 + (1 + z.im) * (584 / 100)) ≤ 1 / 10 := by nlinarith
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := mul_le_mul_of_nonneg_left (shifted_commutator_sandwich_eq_zero.trans mul_106) n0
  linarith

end continuous_derivative_bound_3

end

end ContinuousDifferentiability_1.K
