import Mathlib
import P.CoordinateRatioDerivative_M06173

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ContinuousDifferentiability_1.K

open Metric Set Module

noncomputable section

namespace continuous_derivative_bound_3

open mutual_dependence_and_separation_1

theorem fderiv_re_mul_conj {f g : ℂ → ℂ} {f' g' z : ℂ} (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w * (starRingEnd ℂ) (g w)).re) z e =
      (f z * (starRingEnd ℂ) (g' * e) + (starRingEnd ℂ) (g z) * (f' * e)).re := by
  have b := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hg.complexToReal_fderiv
  have k := Complex.reCLM.hasFDerivAt.comp z (hf.complexToReal_fderiv.mul b)
  have e1 : (fun w => (f w * (starRingEnd ℂ) (g w)).re) =
      ⇑Complex.reCLM ∘ (f * ⇑(Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ g) := by
    funext w
    simp
  rw [e1, k.fderiv]
  simp

theorem fderiv_im_mul_conj {f g : ℂ → ℂ} {f' g' z : ℂ} (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w * (starRingEnd ℂ) (g w)).im) z e =
      (f z * (starRingEnd ℂ) (g' * e) + (starRingEnd ℂ) (g z) * (f' * e)).im := by
  have b := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hg.complexToReal_fderiv
  have k := Complex.imCLM.hasFDerivAt.comp z (hf.complexToReal_fderiv.mul b)
  have e1 : (fun w => (f w * (starRingEnd ℂ) (g w)).im) =
      ⇑Complex.imCLM ∘ (f * ⇑(Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ g) := by
    funext w
    simp
  rw [e1, k.fderiv]
  simp

theorem abs_parts_inverse_variation_bound {g c d e : ℂ} (mem_bot_of_is_algebraic : g * c = 1) :
    2 * |(d * e * c).im| ≤ |(g * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (d * e)).re| +
      |(g * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (d * e)).im| := by
  set X := d * e * c
  have k : g * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (d * e) =
      g * (starRingEnd ℂ) c * (X - (starRingEnd ℂ) X) := by
    simp only [X, map_mul, map_neg, map_pow]
    linear_combination (-((starRingEnd ℂ) c * d * e)) * mem_bot_of_is_algebraic
  have n1 : ‖g‖ * ‖c‖ = 1 := by rw [← norm_mul, mem_bot_of_is_algebraic, norm_one]
  have power_growth_estimate_of_le_pow : ‖g * (starRingEnd ℂ) c * (X - (starRingEnd ℂ) X)‖ = 2 * |X.im| := by
    rw [norm_mul, norm_mul, Complex.norm_conj, n1, one_mul, Complex.sub_conj, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
  rw [k, ← power_growth_estimate_of_le_pow]
  exact Complex.norm_le_abs_re_add_abs_im _

theorem real_part_inverse_variation {c d e : ℂ} :
    (c * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (-(d * c ^ 2) * e)).re =
      -2 * ‖c‖ ^ 2 * (d * e * c).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im, pow_two]
  ring

theorem exists_normalized_moment_derivative (h0 : complex_block_matrix) (a : ℂ) {z : ℂ} (hz : z ∈ EllipticFunctionArithmetic.matrix_point_compatibility) (hn : prod_ratio_le_of_pointwise_le z ≠ 0) :
    HasDerivAt (fun w => (w - a) * complex_transform w * (dou_100 w * dou_100 w))
      (complex_transform z * dou_100 z ^ 2 * (1 + (z - a) * complex_normalization_constant * (component_mul_projection_apply z / 6 + 2 / 3 * (projection_relations_vanish z / complex_auxiliary_function_1 z)))) z := by
  obtain ⟨s0, -, -, -, derivative_transformed_section, -, -, -⟩ := h0.1 z hz
  have derivation_eq_on_transcendence_basis := coordinate_ratio_derivative h0 hz hn
  have k := (((hasDerivAt_id' z).sub_const a).fun_mul derivative_transformed_section).fun_mul (derivation_eq_on_transcendence_basis.fun_mul derivation_eq_on_transcendence_basis)
  refine k.congr_deriv ?_
  have q0 : complex_auxiliary_function_1 z ≠ 0 := by
    intro q
    apply hn
    simp [prod_ratio_le_of_pointwise_le, q]
  simp only [dou_100, prod_ratio_le_of_pointwise_le, lift_compatibility_of_intertwining, commute_or_bounded_common_multiple]
  field_simp
  ring

theorem has_deriv_at_linear_mul_difference (h0 : complex_block_matrix) (a : ℂ) {z : ℂ} (hz : z ∈ EllipticFunctionArithmetic.matrix_point_compatibility) (hn : prod_ratio_le_of_pointwise_le z ≠ 0) :
    HasDerivAt (fun w => (w - a) * complex_transform w * (commute_or_bounded_common_multiple w - lift_compatibility_of_intertwining w * dou_100 w))
      (complex_transform z * (commute_or_bounded_common_multiple z - lift_compatibility_of_intertwining z * dou_100 z) + (z - a) * complex_normalization_constant * complex_transform z ^ 2 *
        ((commute_or_bounded_common_multiple z - lift_compatibility_of_intertwining z * dou_100 z) ^ 2 / 12 + 720 * dou_100 z ^ 2)) z := by
  obtain ⟨s0, -, differential_system_splitting, -, derivative_transformed_section, -, d3, bounded_complexity_of_uniform_implication, -⟩ := h0.1 z hz
  have derivation_eq_on_transcendence_basis := coordinate_ratio_derivative h0 hz hn
  have k := (((hasDerivAt_id' z).sub_const a).fun_mul derivative_transformed_section).fun_mul (bounded_complexity_of_uniform_implication.fun_sub (d3.fun_mul derivation_eq_on_transcendence_basis))
  refine k.congr_deriv ?_
  have hc : prod_ratio_le_of_pointwise_le z * dou_100 z = 1 := mul_inv_cancel₀ hn
  linear_combination ((z - a) * complex_normalization_constant * complex_transform z ^ 2 * prod_ratio_le_of_pointwise_le z * (-1 / 3 - 5 * (prod_ratio_le_of_pointwise_le z * dou_100 z - 1) / 12)) * hc +
    ((z - a) * complex_normalization_constant * complex_transform z ^ 2 * (5 / 12) * dou_100 z ^ 2) * differential_system_splitting

end continuous_derivative_bound_3

end

end ContinuousDifferentiability_1.K
