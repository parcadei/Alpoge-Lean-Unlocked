import P.RankedValueSpace_M16746
import P.ExistsUniversalSupportPolynomial_M69354
import P.DifferentialGeneratingSystem_M02556
set_option autoImplicit false

namespace UniformPoints_1.PolynomialAlgebra_3.Y
open UniformPoints_1.W UniformPoints_1.ValuedPolynomialExtension_1.W

theorem normalized_inverse_shear_conjugation (s : ℕ) : has_normalized_inverse_data 7 300 s (symmetric_shear_conjugation s) := by
  have u : has_normalized_inverse_data 7 189 s (IntegralPolynomialRelations_3.U 9 s) := factor_pos_and_le 9 s
  have d : has_normalized_inverse_data 7 190 s (IntegralPolynomialRelations_3.U 9 s * IntegralPolynomialRelations_3.U 9 s) := .mul u u
  have a : has_normalized_inverse_data 7 193 s (2 * (IntegralPolynomialRelations_3.U 9 s * IntegralPolynomialRelations_3.U 9 s + 1) ^ s) := .mul .exists_exponential_counting_parameters (.pow (.resolution_step_of_smooth d) .measure_singleton_eq_zero)
  have b : has_normalized_inverse_data 7 193 s (s * (IntegralPolynomialRelations_3.U 9 s * IntegralPolynomialRelations_3.U 9 s)) := (has_normalized_inverse_data.mul .measure_singleton_eq_zero d).mono
  have c : has_normalized_inverse_data 7 194 s (2 * s) := .mul .exists_exponential_counting_parameters .measure_singleton_eq_zero
  exact (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (factor_pos_and_le 1 _) (.resolution_step_of_smooth (.add (.add a b) c))).mono
theorem ratio_bound_le_adic_lifting (s : ℕ) : pow_ratio_bounds_of_mul_eq s ≤ AdicFiberLiftingHypotheses 7 (100 ^ 3) s := by
  have a : has_normalized_inverse_data 7 900 s (IntegralPolynomialRelations_3.U 10 (symmetric_shear_conjugation s)) := (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (factor_pos_and_le 10 _) (normalized_inverse_shear_conjugation s)).mono
  have b : has_normalized_inverse_data 7 900 s (IntegralPolynomialRelations_3.U 9 (symmetric_shear_conjugation s)) := (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (factor_pos_and_le 9 _) (normalized_inverse_shear_conjugation s)).mono
  have c : has_normalized_inverse_data 7 901 s (IntegralPolynomialRelations_3.U 27 (symmetric_shear_conjugation s)) := (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (factor_pos_and_le 27 _) (normalized_inverse_shear_conjugation s)).mono
  exact (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (factor_pos_and_le 1 _) (.resolution_step_of_smooth (.add c (.mul a b)))).mono

theorem parabolic_conjugation_integrality (cont_diff_and_polynomial_of_linear_generators : IntegralPolynomialRelations_3.field_valuation_hypothesis) (finite_closure_of_mul_sub_mul : IntegralPolynomialRelations_3.automorphic_norm_condition) (h_arg_4023 : IntegralPolynomialRelations_3.valuation_tuple_number_field_condition_1) : UniformPoints_1.Y.exists_adjoint_weight_projector :=
  ⟨pow_ratio_bounds_of_mul_eq, ratio_bound_le_adic_lifting, fun _ _ _ _ _ _ _ _ _ _ S κ c h _ hq => prime_specialization_of_uniformizer cont_diff_and_polynomial_of_linear_generators finite_closure_of_mul_sub_mul h_arg_4023 S κ c h hq⟩
end UniformPoints_1.PolynomialAlgebra_3.Y
