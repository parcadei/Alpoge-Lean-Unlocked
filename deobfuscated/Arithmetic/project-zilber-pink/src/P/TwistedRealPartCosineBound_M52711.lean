import Mathlib
import P.Cond_M07405

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ContinuousDifferentiability_1.K

open Metric Set Module

noncomputable section

namespace continuous_derivative_bound_3

open mutual_dependence_and_separation_1

theorem normalized_ratio_shift (z : ℂ) (a : ℝ) :
    prod_ratio_le_of_pointwise_le z * Complex.exp (complex_normalization_constant * a / 3) = normalized_coordinate_ratio z * Complex.exp (complex_normalization_constant * (a - z) / 3) := by
  have x1 : EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6) ^ 2 = Complex.exp (complex_normalization_constant * z / 3) := by
    show Complex.exp (2 * Real.pi * Complex.I * (z / 6)) ^ 2 = Complex.exp (complex_normalization_constant * z / 3)
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [complex_normalization_constant]
    push_cast
    ring
  simp only [normalized_coordinate_ratio]
  rw [x1, mul_assoc, ← Complex.exp_add]
  congr 2
  ring

theorem imaginary_normalized_difference (z : ℂ) (a : ℝ) : (complex_normalization_constant * ((a : ℂ) - z) / 3).re = 2 * Real.pi * z.im / 3 ∧
    (complex_normalization_constant * ((a : ℂ) - z) / 3).im = 2 * Real.pi * (a - z.re) / 3 := by
  simp only [complex_normalization_constant]
  constructor <;> simp

theorem twisted_real_part_cosine_bound (h0 : complex_block_matrix) (a : ℝ) {z : ℂ} (h : 12 ≤ z.im) :
    |(prod_ratio_le_of_pointwise_le z * Complex.exp (complex_normalization_constant * a / 3)).re -
        Real.exp (2 * Real.pi * z.im / 3) * Real.cos (2 * Real.pi * (a - z.re) / 3)| ≤
      Real.exp (2 * Real.pi * z.im / 3) / 100 ∧
    ‖prod_ratio_le_of_pointwise_le z * Complex.exp (complex_normalization_constant * a / 3)‖ ≤ 101 / 100 * Real.exp (2 * Real.pi * z.im / 3) := by
  have p := coordinate_ratio_close_to_one h0 h
  obtain ⟨tez_100, twm_100⟩ := imaginary_normalized_difference z a
  rw [normalized_ratio_shift]
  set w := Complex.exp (complex_normalization_constant * ((a : ℂ) - z) / 3) with hw
  have nhds_within_eq_of_generation_bounds : ‖w‖ = Real.exp (2 * Real.pi * z.im / 3) := by rw [hw, Complex.norm_exp, tez_100]
  have signed_coordinate_entry_1 : w.re = Real.exp (2 * Real.pi * z.im / 3) * Real.cos (2 * Real.pi * (a - z.re) / 3) := by
    rw [hw, Complex.exp_re, tez_100, twm_100]
  have e : normalized_coordinate_ratio z * w = w + (normalized_coordinate_ratio z - 1) * w := by ring
  constructor
  · rw [e, Complex.add_re, signed_coordinate_entry_1, add_sub_cancel_left]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, nhds_within_eq_of_generation_bounds]
    have := mul_le_mul_of_nonneg_right p (Real.exp_pos (2 * Real.pi * z.im / 3)).le
    linarith
  · rw [norm_mul, nhds_within_eq_of_generation_bounds]
    have := norm_le_one_add_of_sub p
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

theorem exp_real_part_lower_estimate (h0 : complex_block_matrix) (a : ℝ) {z : ℂ} (hx : |z.re - a| ≤ 1 / 8) (hy : 20 ≤ z.im) :
    0 < (prod_ratio_le_of_pointwise_le z * Complex.exp (complex_normalization_constant * a / 3)).re - 2 * Real.exp (8 * Real.pi) := by
  obtain ⟨k, -⟩ := twisted_real_part_cosine_bound h0 a (show 12 ≤ z.im by linarith)
  set R := Real.exp (2 * Real.pi * z.im / 3) with hR
  set θ := 2 * Real.pi * (a - z.re) / 3 with hθ
  have projection_eq_of_bracket_eq_zero := Real.pi_gt_three
  have transpose_mul_form_eq_form_mul := Real.pi_lt_d2
  have t2 : θ ^ 2 ≤ 1 / 10 := by
    have shifted_commutator_sandwich_eq_zero : |a - z.re| ≤ 1 / 8 := by rw [abs_sub_comm]; exact hx
    have mul_106 : θ ^ 2 = (2 * Real.pi / 3) ^ 2 * (a - z.re) ^ 2 := by rw [hθ]; ring
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (a - z.re) ^ 2 ≤ 1 / 64 := by
      have := sq_le_sq' (abs_le.1 shifted_commutator_sandwich_eq_zero).1 (abs_le.1 shifted_commutator_sandwich_eq_zero).2
      linarith
    have scaled_product_le_scaled_sq : (2 * Real.pi / 3) ^ 2 ≤ 5 := by nlinarith
    rw [mul_106]
    nlinarith
  have c : 1 / 2 ≤ Real.cos θ := by
    have := Real.one_sub_sq_div_two_le_cos (x := θ)
    linarith
  have local_pair_relation : 0 < R := Real.exp_pos _
  have maximal_valuation_difference : 17 * Real.exp (8 * Real.pi) ≤ R := by
    have a1 : 8 * Real.pi + 16 ≤ 2 * Real.pi * z.im / 3 := by nlinarith
    have a2 := Real.exp_le_exp.2 a1
    rw [Real.exp_add] at a2
    have a3 : (17 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
    have le_one_sub_inv_mul := mul_le_mul_of_nonneg_left a3 (Real.exp_pos (8 * Real.pi)).le
    rw [← hR] at a2
    linarith
  have mul_106 := (abs_le.1 k).1
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := mul_le_mul_of_nonneg_left c local_pair_relation.le
  have differential_control_of_integrality := Real.exp_pos (8 * Real.pi)
  linarith

theorem cos_third_turn_of_abs_one (t : ℝ) (ht : |t| = 1) : Real.cos (2 * Real.pi * t / 3) = -1 / 2 := by
  have c : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  rcases abs_eq (zero_le_one) |>.1 ht with h | h
  · rw [h, mul_one]; exact c
  · rw [h, show 2 * Real.pi * -1 / 3 = -(2 * Real.pi / 3) by ring, Real.cos_neg]; exact c

theorem differential_elimination_bound (h0 : complex_block_matrix) (a : ℝ) {z : ℂ} (hx : |z.re - a| ≤ 1) (hy : 12 ≤ z.im)
    (hp : 0 < (prod_ratio_le_of_pointwise_le z * Complex.exp (complex_normalization_constant * a / 3)).re - 2 * Real.exp (8 * Real.pi)) :
    |z.re - a| < 1 ∧ 12 < z.im := by
  obtain ⟨k, norm_lt_one_of_trace_bounds⟩ := twisted_real_part_cosine_bound h0 a hy
  have differential_control_of_integrality := Real.exp_pos (8 * Real.pi)
  have local_pair_relation := Real.exp_pos (2 * Real.pi * z.im / 3)
  constructor
  · by_contra q
    have bracket_quadratic_form_le : |a - z.re| = 1 := by rw [abs_sub_comm]; linarith
    rw [cos_third_turn_of_abs_one _ bracket_quadratic_form_le] at k
    have := (abs_le.1 k).2
    linarith
  · by_contra q
    have bracket_quadratic_form_le : z.im = 12 := by linarith
    have mul_106 := (Complex.re_le_norm _).trans norm_lt_one_of_trace_bounds
    rw [bracket_quadratic_form_le, show 2 * Real.pi * 12 / 3 = 8 * Real.pi by ring] at mul_106
    linarith

theorem complex_norm_square_expansion (h0 : complex_block_matrix) {z : ℂ} (h : 12 ≤ z.im) :
    z.im ≤ (prod_ratio_le_of_pointwise_le z).re * (prod_ratio_le_of_pointwise_le z).re + (prod_ratio_le_of_pointwise_le z).im * (prod_ratio_le_of_pointwise_le z).im := by
  obtain ⟨-, -, -, hc, -, -, -, -, determinant_product_equations_of_fintype, -⟩ := hom_100 h0 h
  obtain ⟨inverse_matrix_relations, adjoin_complex_parameters, specialized_y_eq_d, -⟩ := cusp_norm_bounds h0 h
  have e : (prod_ratio_le_of_pointwise_le z).re * (prod_ratio_le_of_pointwise_le z).re + (prod_ratio_le_of_pointwise_le z).im * (prod_ratio_le_of_pointwise_le z).im = ‖prod_ratio_le_of_pointwise_le z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [e]
  have n1 : ‖prod_ratio_le_of_pointwise_le z‖ * ‖dou_100 z‖ = 1 := by rw [← norm_mul, hc, norm_one]
  set E := ‖EllipticFunctionArithmetic.eval_product_coeff_relation (z / 6)‖
  have unit_equation_ratio_height_le : z.im * ‖dou_100 z‖ ≤ 1 := by
    have shifted_commutator_sandwich_eq_zero := mul_le_mul_of_nonneg_left determinant_product_equations_of_fintype (show (0 : ℝ) ≤ z.im by linarith)
    have mul_106 : z.im * (13 / 10 * E ^ 2) = 13 / 10 * (z.im * E) * E := by ring
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := mul_le_mul specialized_y_eq_d adjoin_complex_parameters inverse_matrix_relations.le (by norm_num)
    nlinarith
  have four_tuple_coordinates : ‖dou_100 z‖ ≤ 1 := by
    have : (1 : ℝ) ≤ z.im := by linarith
    nlinarith [norm_nonneg (dou_100 z)]
  have g1 : 1 ≤ ‖prod_ratio_le_of_pointwise_le z‖ := by nlinarith [norm_nonneg (prod_ratio_le_of_pointwise_le z), norm_nonneg (dou_100 z)]
  have mixed_anticommutator_eq_scaled_delta : z.im ≤ ‖prod_ratio_le_of_pointwise_le z‖ := by nlinarith [norm_nonneg (prod_ratio_le_of_pointwise_le z), norm_nonneg (dou_100 z)]
  nlinarith

end continuous_derivative_bound_3

end

end ContinuousDifferentiability_1.K
