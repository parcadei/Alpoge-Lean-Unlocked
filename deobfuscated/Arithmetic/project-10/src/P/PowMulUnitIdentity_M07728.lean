import P.ShiftedPolynomialRelations_M83255

noncomputable section
namespace w_arith.F
open NumberField Module w_arith.translated_modular_norm MvPolynomial
open Ari_102.Pri_101.PrimeSupport_2 (ex)

namespace ShiftedPolynomialRelations
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : ShiftedPolynomialRelations F r)

theorem presentation_factor_expansion : (R.M₁ : 𝓞 F) = (R.uniform_bound_self_adjoint_integral_matrix : 𝓞 F) ^ r * (R.exists_subst_hom_preserving_constant : 𝓞 F) ^ r * R.nonarchimedean_sum_le_one_mul * R.nb * R.not_countable_image_ball := by
  simp only [M₁]; push_cast; ring

theorem presentation_scale_eq_product : (R.μ : 𝓞 F) = (R.M₀ : 𝓞 F) * R.M₁ := by
  simp only [μ]; push_cast; ring

theorem pow_mul_unit_identity : R.α ^ r * (R.U * R.a₁) = (R.M₁ : 𝓞 F) * R.a := by
  have complex_linear_part_basis : (R.nonarchimedean_sum_le_one_mul : 𝓞 F) * R.a = R.U * R.a₂ := R.complex_linear_part_basis
  have hz : R.ζ ^ r * R.α ^ r = (R.uniform_bound_self_adjoint_integral_matrix : 𝓞 F) ^ r := by rw [← mul_pow, R.eα]
  rw [presentation_factor_expansion]; simp only [a₁]
  linear_combination (R.U * (R.exists_subst_hom_preserving_constant : 𝓞 F) ^ r * R.nb * R.not_countable_image_ball * R.a₂) * hz -
    ((R.uniform_bound_self_adjoint_integral_matrix : 𝓞 F) ^ r * (R.exists_subst_hom_preserving_constant : 𝓞 F) ^ r * R.nb * R.not_countable_image_ball) * complex_linear_part_basis

theorem finite_intersection_property : R.β ^ r * (R.V * R.b₁) = (R.M₁ : 𝓞 F) * (R.c - R.a) := by
  have antilinear_part_eq : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.antilinear_part_eq
  have hx : R.ξ ^ r * R.β ^ r = (R.exists_subst_hom_preserving_constant : 𝓞 F) ^ r := by rw [← mul_pow, R.eβ]
  rw [presentation_factor_expansion]; simp only [b₁]
  linear_combination (R.V * (R.uniform_bound_self_adjoint_integral_matrix : 𝓞 F) ^ r * R.nonarchimedean_sum_le_one_mul * R.not_countable_image_ball * R.b₂) * hx -
    ((R.uniform_bound_self_adjoint_integral_matrix : 𝓞 F) ^ r * (R.exists_subst_hom_preserving_constant : 𝓞 F) ^ r * R.nonarchimedean_sum_le_one_mul * R.not_countable_image_ball) * antilinear_part_eq

theorem weighted_coefficient_identity_1 : R.W * R.c₁ = (R.M₁ : 𝓞 F) * R.c := by
  have aeval_tower_eq_eval_map : (R.not_countable_image_ball : 𝓞 F) * R.c = R.W * R.c₂ := R.aeval_tower_eq_eval_map
  rw [presentation_factor_expansion]; simp only [c₁]
  linear_combination -((R.uniform_bound_self_adjoint_integral_matrix : 𝓞 F) ^ r * (R.exists_subst_hom_preserving_constant : 𝓞 F) ^ r * R.nonarchimedean_sum_le_one_mul * R.nb) * aeval_tower_eq_eval_map

end ShiftedPolynomialRelations

section
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : ShiftedPolynomialRelations F r)

theorem presentation_value_alpha : integral_presentation_values R IntegralLieBracketBasis.exists_bounded_projective_scaling = R.α := rfl
theorem presentation_value_beta : integral_presentation_values R IntegralLieBracketBasis.loc_100 = R.β := rfl
theorem presentation_value_scaled_u : integral_presentation_values R IntegralLieBracketBasis.exists_polynomial_circuit_coefficients = (R.μ : 𝓞 F) * R.U * R.a₁ := rfl
theorem presentation_value_scaled_v : integral_presentation_values R IntegralLieBracketBasis.exi_122 = (R.μ : 𝓞 F) * R.V * R.b₁ := rfl
theorem presentation_value_left : integral_presentation_values R IntegralLieBracketBasis.a = (R.μ : 𝓞 F) * R.M₁ * R.a := rfl
theorem presentation_value_right : integral_presentation_values R IntegralLieBracketBasis.b = (R.μ : 𝓞 F) * R.M₁ * (R.c - R.a) := rfl
theorem presentation_value_c : integral_presentation_values R IntegralLieBracketBasis.c = (R.μ : 𝓞 F) * R.M₁ * R.c := rfl
theorem presentation_value_m : integral_presentation_values R IntegralLieBracketBasis.m = (R.μ : 𝓞 F) ^ 2 := rfl
theorem presentation_value_s : integral_presentation_values R IntegralLieBracketBasis.s = R.t₀ := rfl
theorem presentation_value_t : integral_presentation_values R IntegralLieBracketBasis.t = R.s₀ + R.t₀ := rfl
theorem presentation_value_phi : integral_presentation_values R IntegralLieBracketBasis.exists_bounded_degree_map = R.φ := rfl
theorem presentation_value_q_zero : integral_presentation_values R (IntegralLieBracketBasis.q 0) = R.t' * R.c₁ := rfl
theorem presentation_value_q_one : integral_presentation_values R (IntegralLieBracketBasis.q 1) = R.s' * R.c₁ := rfl
theorem presentation_value_determinant : integral_presentation_values R (IntegralLieBracketBasis.q 2) = R.t' * R.a₁ - R.s' * R.b₁ := rfl

theorem aeval_presentation_eq_u : aeval (integral_presentation_values R) (exists_uniform_valuation_bound_of_is_algebraic r 0) = R.U := by
  simp only [exists_uniform_valuation_bound_of_is_algebraic, map_prod, map_pow, aeval_X]; rfl
theorem aeval_presentation_eq_v : aeval (integral_presentation_values R) (exists_uniform_valuation_bound_of_is_algebraic r 1) = R.V := by
  simp only [exists_uniform_valuation_bound_of_is_algebraic, map_prod, map_pow, aeval_X]; rfl
theorem aeval_presentation_eq_w : aeval (integral_presentation_values R) (exists_uniform_valuation_bound_of_is_algebraic r 2) = R.W := by
  simp only [exists_uniform_valuation_bound_of_is_algebraic, map_prod, map_pow, aeval_X]; rfl
theorem aeval_weighted_expression_eq_phi : aeval (integral_presentation_values R) (local_exponent_sum_sub_correction r) = R.φ := by
  simp only [local_exponent_sum_sub_correction, Fin.prod_univ_three, map_mul, map_prod, map_pow, aeval_X]; rfl

theorem aeval_first_relation_eq_zero : aeval (integral_presentation_values R) (rel r 0) = 0 := by
  have e : rel r 0 = X IntegralLieBracketBasis.exists_polynomial_circuit_coefficients - exists_uniform_valuation_bound_of_is_algebraic r 0 * (exists_uniform_valuation_bound_of_is_algebraic r 2 * X (IntegralLieBracketBasis.q 1) + X IntegralLieBracketBasis.loc_100 ^ r * exists_uniform_valuation_bound_of_is_algebraic r 1 * X (IntegralLieBracketBasis.q 2)) := rfl
  rw [e]
  simp only [map_sub, map_mul, map_add, map_pow, aeval_X, aeval_presentation_eq_u, aeval_presentation_eq_v, aeval_presentation_eq_w, presentation_value_scaled_u, presentation_value_q_one,
    presentation_value_determinant, presentation_value_beta, ShiftedPolynomialRelations.s', ShiftedPolynomialRelations.t']
  linear_combination (R.U * R.a₁) * R.presentation_scale_eq_product - (R.U * R.a₁ * (R.M₁ : 𝓞 F)) * R.leibniz_defect_le_1 -
    (R.U * ((R.s₀ + R.t₀) * R.a₁)) * R.weighted_coefficient_identity_1 + (R.U * ((R.s₀ + R.t₀) * R.a₁) - R.U * R.t₀ * R.a₁) * R.finite_intersection_property

theorem aeval_second_relation_eq_zero : aeval (integral_presentation_values R) (rel r 1) = 0 := by
  have e : rel r 1 = X IntegralLieBracketBasis.exi_122 - exists_uniform_valuation_bound_of_is_algebraic r 1 * (exists_uniform_valuation_bound_of_is_algebraic r 2 * X (IntegralLieBracketBasis.q 0) - X IntegralLieBracketBasis.exists_bounded_projective_scaling ^ r * exists_uniform_valuation_bound_of_is_algebraic r 0 * X (IntegralLieBracketBasis.q 2)) := rfl
  rw [e]
  simp only [map_sub, map_mul, map_add, map_pow, aeval_X, aeval_presentation_eq_u, aeval_presentation_eq_v, aeval_presentation_eq_w, presentation_value_scaled_v, presentation_value_q_zero,
    presentation_value_determinant, presentation_value_alpha, ShiftedPolynomialRelations.s', ShiftedPolynomialRelations.t']
  linear_combination (R.V * R.b₁) * R.presentation_scale_eq_product - (R.V * R.b₁ * (R.M₁ : 𝓞 F)) * R.leibniz_defect_le_1 -
    (R.V * R.t₀ * R.b₁) * R.weighted_coefficient_identity_1 + (R.V * R.t₀ * R.b₁ - R.V * (R.s₀ + R.t₀) * R.b₁) * R.pow_mul_unit_identity

theorem aeval_third_relation_eq_zero : aeval (integral_presentation_values R) (rel r 2) = 0 := by
  have e : rel r 2 = X IntegralLieBracketBasis.a - X IntegralLieBracketBasis.exists_bounded_projective_scaling ^ r * X IntegralLieBracketBasis.exists_polynomial_circuit_coefficients := rfl
  rw [e]
  simp only [map_sub, map_mul, map_pow, aeval_X, presentation_value_left, presentation_value_alpha, presentation_value_scaled_u]
  linear_combination (-(R.μ : 𝓞 F)) * R.pow_mul_unit_identity

theorem aeval_fourth_relation_eq_zero : aeval (integral_presentation_values R) (rel r 3) = 0 := by
  have e : rel r 3 = X IntegralLieBracketBasis.b - X IntegralLieBracketBasis.loc_100 ^ r * X IntegralLieBracketBasis.exi_122 := rfl
  rw [e]
  simp only [map_sub, map_mul, map_pow, aeval_X, presentation_value_right, presentation_value_beta, presentation_value_scaled_v]
  linear_combination (-(R.μ : 𝓞 F)) * R.finite_intersection_property

theorem aeval_fifth_relation_eq_zero : aeval (integral_presentation_values R) (rel r 4) = 0 := by
  have e : rel r 4 = X IntegralLieBracketBasis.c - (X IntegralLieBracketBasis.a + X IntegralLieBracketBasis.b) := rfl
  rw [e]
  simp only [map_sub, map_add, aeval_X, presentation_value_left, presentation_value_right, presentation_value_c]
  ring

theorem aeval_sixth_relation_eq_zero : aeval (integral_presentation_values R) (rel r 5) = 0 := by
  have e : rel r 5 = X IntegralLieBracketBasis.m - (X IntegralLieBracketBasis.s * X IntegralLieBracketBasis.b + X IntegralLieBracketBasis.t * X IntegralLieBracketBasis.a) := rfl
  rw [e]
  simp only [map_sub, map_add, map_mul, aeval_X, presentation_value_m, presentation_value_s, presentation_value_t, presentation_value_left, presentation_value_right]
  linear_combination (R.μ : 𝓞 F) * R.presentation_scale_eq_product - ((R.μ : 𝓞 F) * R.M₁) * R.leibniz_defect_le_1

theorem aeval_seventh_relation_eq_zero : aeval (integral_presentation_values R) (rel r 6) = 0 := by
  have e : rel r 6 = X IntegralLieBracketBasis.exists_bounded_degree_map - local_exponent_sum_sub_correction r := rfl
  rw [e]
  simp only [map_sub, aeval_X, presentation_value_phi, aeval_weighted_expression_eq_phi, sub_self]

end

theorem vanishing_on_prime_power_window : prime_power_window_vanishing := by
  intro F _ _ r R i
  fin_cases i
  exacts [aeval_first_relation_eq_zero R, aeval_second_relation_eq_zero R, aeval_third_relation_eq_zero R, aeval_fourth_relation_eq_zero R, aeval_fifth_relation_eq_zero R, aeval_sixth_relation_eq_zero R, aeval_seventh_relation_eq_zero R]

end w_arith.F
