import P.ExistsRingMapsWithNilpotentImages_M75166
import P.ExplicitGenusBound_M59828
set_option autoImplicit false

namespace ArithmeticPolynomials_5
open w_arith w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.Variants_1 w_arith.Variants_1.PrimeFamilyCompatibility

theorem block_diagonal_adjoint : bombieri_lang_height_conjecture_1 := bombieri_lang_height_conjecture_holds_1
theorem finrank_add_one_of_cyclic_ker : IntegralPolynomialCoordinates.specialization_invariance := IntegralPolynomialCoordinates.arithmetic_integrality_condition_2 FieldPointFunctor.exists_positive_integer_of_no_common_zero
theorem small : IntegralPolynomialCoordinates.reduction_polynomial_relation_condition := RelatedMatrixImages.IntegralPolynomialCoordinates.integral_polynomial_coordinate_condition finrank_add_one_of_cyclic_ker
theorem exponential_integrability_field_condition : EffectiveHeightBounds.exponential_integrability_inequality.section_frame_intermediate_field_condition := EffectiveHeightBounds.exponential_integrability_inequality.intermediate_field_condition_holds_4
theorem exists_s_integer_to_valuation_subring (a : ℕ) : valuation_extension_integrality_condition a (hom_congruence_of_trace_nondegenerate a 2) :=
  have s := DifferentialMatrixModel.bihomogeneous_height_bounds core_criterion_2
  s.factor a _ _ (siegel_generator_step_of_iterate_gap (i := 1) core_criterion_2) (property_of_integral_matrix_witness s a s.root 0) (property_of_integral_matrix_witness s a s.height 0)
theorem exists_factor_cyclic_quotient : FieldPointFunctor.polynomial_log_height_bound fun g => 2 ^ 2 ^ 2 ^ (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1 := ArithmeticPolynomial_2.explicit_genus_bound

end ArithmeticPolynomials_5
