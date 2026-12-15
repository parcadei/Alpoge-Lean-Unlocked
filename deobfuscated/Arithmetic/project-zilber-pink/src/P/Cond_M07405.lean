import Mathlib
import P.CuspNormBounds_M60793

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ContinuousDifferentiability_1.K

open Metric Set Module

noncomputable section

namespace continuous_derivative_bound_3

open mutual_dependence_and_separation_1

theorem norm_bound_high_imaginary (h0 : complex_block_matrix) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖complex_transform z * (commute_or_bounded_common_multiple z - lift_compatibility_of_intertwining z * dou_100 z) + (z - a) * complex_normalization_constant * complex_transform z ^ 2 *
      ((commute_or_bounded_common_multiple z - lift_compatibility_of_intertwining z * dou_100 z) ^ 2 / 12 + 720 * dou_100 z ^ 2)‖ ≤ ‖dou_100 z‖ ^ 2 / 1000 := by
  obtain ⟨s0, q0, symmetric_shear_conjugation, hc, hsg, s1, s2, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, a1, dl, pb⟩ := hom_100 h0 h1
  obtain ⟨inverse_matrix_relations, adjoin_complex_parameters, specialized_y_eq_d, padic_value_prime_zpow, arithmetic_lie_lift, n1, FilteredSectionBounds, h_le_6921, E2, finitary_prime_condition⟩ := cusp_norm_bounds h0 h1
  have analytic_action_of_algebraic_data := norm_sub_real_le_one_add_im a h1 h2
  have e2 : complex_transform z * (commute_or_bounded_common_multiple z - lift_compatibility_of_intertwining z * dou_100 z) + (z - a) * complex_normalization_constant * complex_transform z ^ 2 *
      ((commute_or_bounded_common_multiple z - lift_compatibility_of_intertwining z * dou_100 z) ^ 2 / 12 + 720 * dou_100 z ^ 2) = complex_transform z * (commute_or_bounded_common_multiple z - lift_compatibility_of_intertwining z * dou_100 z) +
      (z - a) * complex_normalization_constant * ((complex_transform z * (commute_or_bounded_common_multiple z - lift_compatibility_of_intertwining z * dou_100 z)) ^ 2 / 12 + 720 * (complex_transform z * dou_100 z) ^ 2) := by ring
  rw [e2]
  set P := complex_transform z * (commute_or_bounded_common_multiple z - lift_compatibility_of_intertwining z * dou_100 z) with hP
  set E := ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ with hE
  set n := ‖dou_100 z‖ ^ 2 with hn
  have n0 : 0 ≤ n := by positivity
  have prime_condition_of_torsion_uniformization := norm_normalization_constant_le_seven
  have integral_polynomial_hypothesis : 0 ≤ E ^ 5 := by positivity
  have pp : ‖P‖ ≤ E ^ 5 := by linarith
  have pp2 : ‖P‖ ^ 2 ≤ E ^ 10 := by
    have := pow_le_pow_left₀ (norm_nonneg _) pp 2
    rw [← pow_mul] at this
    exact this
  have frame_sub_ne_zero : E ^ 10 ≤ E ^ 2 * n := by
    have shifted_commutator_sandwich_eq_zero := mul_le_mul_of_nonneg_left finitary_prime_condition (by positivity : (0 : ℝ) ≤ E ^ 6)
    have mul_106 := mul_le_mul_of_nonneg_left padic_value_prime_zpow (by positivity : (0 : ℝ) ≤ E ^ 2)
    have x1 : E ^ 10 = E ^ 6 * E ^ 4 := by ring
    have deformed_anticommutator : E ^ 2 * (16 / 25 * E ^ 4) = 16 / 25 * E ^ 6 := by ring
    have E6 : 0 ≤ E ^ 6 := by positivity
    linarith
  have root_system_finite_index_span : ‖complex_transform z‖ ^ 2 * n ≤ 121 / 100 * E ^ 2 * n := by
    have := pow_le_pow_left₀ (norm_nonneg _) s2 2
    have k := mul_le_mul_of_nonneg_right this n0
    rw [mul_pow] at k
    norm_num at k ⊢
    linarith
  have ist_101 : ‖P ^ 2 / 12 + 720 * (complex_transform z * dou_100 z) ^ 2‖ ≤ 873 * E ^ 2 * n := by
    refine (norm_add_le _ _).trans ?_
    have k : ‖720 * (complex_transform z * dou_100 z) ^ 2‖ = 720 * (‖complex_transform z‖ ^ 2 * n) := by
      rw [norm_mul, norm_pow, norm_mul, mul_pow, hn]
      simp
    rw [k, norm_div, norm_pow]
    simp only [Complex.norm_ofNat]
    have h_le_1520 : 0 ≤ E ^ 2 * n := by positivity
    linarith
  have twm_100 : (1 + z.im) * E ^ 2 ≤ 14 / 10 ^ 8 := by
    have x : (1 + z.im) * E ^ 2 = E * E + (z.im * E) * E := by ring
    have shifted_commutator_sandwich_eq_zero := mul_le_mul_of_nonneg_right adjoin_complex_parameters inverse_matrix_relations.le
    have mul_106 := mul_le_mul specialized_y_eq_d adjoin_complex_parameters inverse_matrix_relations.le (by norm_num)
    linarith
  have k := mul_le_mul (mul_le_mul analytic_action_of_algebraic_data prime_condition_of_torsion_uniformization (norm_nonneg _) (by linarith)) ist_101 (norm_nonneg _) (by positivity)
  have connected_invariant_open_comparison : (1 + z.im) * 7 * (873 * E ^ 2 * n) ≤ 6111 * (14 / 10 ^ 8) * n := by
    have x : (1 + z.im) * 7 * (873 * E ^ 2 * n) = 6111 * ((1 + z.im) * E ^ 2) * n := by ring
    rw [x]
    exact mul_le_mul_of_nonneg_right (by linarith) n0
  have card_orthogonal_set_le : ‖P + (z - a) * complex_normalization_constant * (P ^ 2 / 12 + 720 * (complex_transform z * dou_100 z) ^ 2)‖ ≤
      ‖P‖ + ‖z - (a : ℂ)‖ * ‖complex_normalization_constant‖ * ‖P ^ 2 / 12 + 720 * (complex_transform z * dou_100 z) ^ 2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul ((z - (a : ℂ)) * complex_normalization_constant), norm_mul (z - (a : ℂ)) complex_normalization_constant]
  linarith

theorem elliptic_real_part_estimate (h0 : complex_block_matrix) {z : ℂ} (h1 : 12 ≤ z.im) (e : ℂ) :
    |(complex_normalization_constant * component_mul_projection_apply z / 6 * e).im| ≤ 105 / 100 * |e.re| + 140 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ^ 6 * ‖e‖ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, a1, -, -⟩ := hom_100 h0 h1
  have e1 : complex_normalization_constant * component_mul_projection_apply z / 6 * e = complex_normalization_constant / 6 * e + complex_normalization_constant * (component_mul_projection_apply z - 1) / 6 * e := by ring
  rw [e1, Complex.add_im]
  refine (abs_add_le _ _).trans ?_
  rw [(complex_period_components e).2.2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 3)]
  have mul_106 : |(complex_normalization_constant * (component_mul_projection_apply z - 1) / 6 * e).im| ≤ ‖complex_normalization_constant‖ * ‖component_mul_projection_apply z - 1‖ / 6 * ‖e‖ := by
    refine (Complex.abs_im_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_div, norm_mul]
    simp
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ‖complex_normalization_constant‖ * ‖component_mul_projection_apply z - 1‖ ≤ 7 * (120 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ^ 6) :=
    mul_le_mul norm_normalization_constant_le_seven a1 (norm_nonneg _) (by norm_num)
  have scaled_product_le_scaled_sq := mul_le_mul_of_nonneg_right ad_mul_vec_eq_inclusion_mul_ad_mul_projection (norm_nonneg e)
  have p : Real.pi / 3 ≤ 105 / 100 := by linarith [Real.pi_lt_d2]
  have connected_invariant_open_comparison := mul_le_mul_of_nonneg_right p (abs_nonneg e.re)
  linarith

theorem elliptic_real_imaginary_estimates (h0 : complex_block_matrix) {z : ℂ} (h1 : 12 ≤ z.im) (e : ℂ) :
    2 * |e.re| ≤ |(complex_normalization_constant * complex_transform z * (-lift_compatibility_of_intertwining z / 3) * e * dou_100 z).im| +
        7 / 3 * (3800 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ^ 6) * ‖e‖ ∧
      2 * |e.im| ≤ |(complex_normalization_constant * complex_transform z * (-lift_compatibility_of_intertwining z / 3) * e * dou_100 z).re| +
        7 / 3 * (3800 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ^ 6) * ‖e‖ := by
  obtain ⟨-, -, -, -, hsg, -, -, -, -, -, dl, -⟩ := hom_100 h0 h1
  have hX : complex_normalization_constant * complex_transform z * (-lift_compatibility_of_intertwining z / 3) * e * dou_100 z =
      -(complex_normalization_constant / 3) * e + -(complex_normalization_constant / 3) * ((projection_relations_vanish z / complex_auxiliary_function_1 z - 1) * e) := by
    linear_combination (-(complex_normalization_constant / 3) * e) * hsg
  rw [hX]
  set u := -(complex_normalization_constant / 3) * ((projection_relations_vanish z / complex_auxiliary_function_1 z - 1) * e) with hu
  have err : ‖u‖ ≤ 7 / 3 * (3800 * ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ ^ 6) * ‖e‖ := by
    rw [hu, norm_mul, norm_mul, norm_neg, norm_div]
    simp only [Complex.norm_ofNat]
    have shifted_commutator_sandwich_eq_zero := mul_le_mul norm_normalization_constant_le_seven dl (norm_nonneg _) (by norm_num)
    have mul_106 := mul_le_mul_of_nonneg_right shifted_commutator_sandwich_eq_zero (norm_nonneg e)
    linarith
  have p2 : 2 ≤ 2 * Real.pi / 3 := by linarith [Real.pi_gt_three]
  constructor
  · have k : -(2 * Real.pi / 3) * e.re = (-(complex_normalization_constant / 3) * e + u).im + -u.im := by
      rw [Complex.add_im, (complex_period_components e).1]
      ring
    have mul_106 : |-(2 * Real.pi / 3) * e.re| ≤ |(-(complex_normalization_constant / 3) * e + u).im| + |u.im| := by
      rw [k]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / 3)] at mul_106
    have := mul_le_mul_of_nonneg_right p2 (abs_nonneg e.re)
    have := (Complex.abs_im_le_norm u).trans err
    linarith
  · have k : 2 * Real.pi / 3 * e.im = (-(complex_normalization_constant / 3) * e + u).re + -u.re := by
      rw [Complex.add_re, (complex_period_components e).2.1]
      ring
    have mul_106 : |2 * Real.pi / 3 * e.im| ≤ |(-(complex_normalization_constant / 3) * e + u).re| + |u.re| := by
      rw [k]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / 3)] at mul_106
    have := mul_le_mul_of_nonneg_right p2 (abs_nonneg e.im)
    have := (Complex.abs_re_le_norm u).trans err
    linarith

theorem cond_1 (h0 : complex_block_matrix) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖(commute_or_bounded_common_multiple z - lift_compatibility_of_intertwining z * dou_100 z) * (prod_ratio_le_of_pointwise_le z * prod_ratio_le_of_pointwise_le z)‖ < 1 ∧ ‖(z - a) * complex_transform z * (dou_100 z * dou_100 z)‖ ≤ 1 / 4 ∧
    ∀ e : ℂ, |(complex_normalization_constant * component_mul_projection_apply z / 6 * e).im| +
      4 * (‖deriv (fun w => (w - a) * complex_transform w * (dou_100 w * dou_100 w)) z‖ +
        ‖deriv (fun w => (w - a) * complex_transform w * (commute_or_bounded_common_multiple w - lift_compatibility_of_intertwining w * dou_100 w)) z‖) * ‖e‖ ≤
      2 * |(complex_normalization_constant * complex_transform z * (-lift_compatibility_of_intertwining z / 3) * e * dou_100 z).im| +
        2 * ‖dou_100 z‖ ^ 2 * |(complex_normalization_constant * complex_transform z * (-lift_compatibility_of_intertwining z / 3) * e * dou_100 z).re| := by
  obtain ⟨c1, c2⟩ := double_pair_transform_quarter_bound h0 a h1 h2
  refine ⟨c1, c2, fun e => ?_⟩
  obtain ⟨-, -, symmetric_shear_conjugation, -⟩ := hom_100 h0 h1
  obtain ⟨-, -, -, -, -, n1, FilteredSectionBounds, -⟩ := cusp_norm_bounds h0 h1
  have hz : z ∈ EllipticFunctionArithmetic.matrix_point_compatibility := show 0 < z.im by linarith
  rw [(exists_normalized_moment_derivative h0 (a : ℂ) hz symmetric_shear_conjugation).deriv, (has_deriv_at_linear_mul_difference h0 (a : ℂ) hz symmetric_shear_conjugation).deriv]
  have evr_100 := norm_correction_le_tenth h0 a h1 h2
  have blm_100 := norm_bound_high_imaginary h0 a h1 h2
  have bL := elliptic_real_part_estimate h0 h1 e
  obtain ⟨hermitian_pairing_eq_twice_norm_sq, real_coordinates⟩ := elliptic_real_imaginary_estimates h0 h1 e
  set E := ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖ with hE
  set n := ‖dou_100 z‖ ^ 2 with hn
  set transfer_of_algebraic_independent_images := 7 / 3 * (3800 * E ^ 6) with h_le_515
  have is_compatible_lie_extension : 0 ≤ ‖e‖ := norm_nonneg _
  have hAB : ‖e‖ ≤ |e.re| + |e.im| := Complex.norm_le_abs_re_add_abs_im e
  have n0 : 0 ≤ n := by positivity
  have tensor_filtration_det_ne_zero : 0 ≤ transfer_of_algebraic_independent_images := by positivity
  have local_test_mul_left : n * transfer_of_algebraic_independent_images ≤ transfer_of_algebraic_independent_images := mul_le_of_le_one_left tensor_filtration_det_ne_zero n1
  have hc : 140 * E ^ 6 + 4 * (n / 10 + n / 1000) + 2 * transfer_of_algebraic_independent_images + 2 * (n * transfer_of_algebraic_independent_images) ≤ 41 / 100 * n := by
    rw [h_le_515] at local_test_mul_left ⊢
    linarith
  have hle_103 := mul_le_mul hc hAB is_compatible_lie_extension (by positivity)
  have hnA : n * |e.re| ≤ |e.re| := mul_le_of_le_one_left (abs_nonneg _) n1
  have hnB : 0 ≤ n * |e.im| := by positivity
  have hd := mul_le_mul_of_nonneg_right (add_le_add evr_100 blm_100) is_compatible_lie_extension
  have x1 := mul_le_mul_of_nonneg_left real_coordinates (by positivity : (0 : ℝ) ≤ 2 * n)
  have exists_preimage_of_mem_degree_zero := abs_nonneg e.re
  linarith

end continuous_derivative_bound_3

end

end ContinuousDifferentiability_1.K
