import P.GrowthDualityHypotheses_M50038
import P.HeightBoundOfLogEstimate_M40542
import P.AbsoluteValueExtensionLaws_M34244
import P.AbsoluteValueLinearIndependence_M91750
import P.DerivationComplementOfBracket_M54328
import P.SeminormSliceBoundedBelow_M02659
import P.PadicNormMulLeOne_M98526
import P.FiniteTypeFieldCondition_M09392
import P.ExistsDerivationExtensionToAlgebraicCl_M79550
import P.ExistsHomogeneousRelation_M34213

namespace w_arith.V.number_field_polynomial_2
open w_arith.V.weighted_order_bound w_arith.V.CoprimeSumHypotheses w_arith.Variants_1.PrimeFamilyCompatibility

theorem bound_index : WittHomogeneityHypotheses :=
  have s := DifferentialMatrixModel.bihomogeneous_height_bounds core_criterion_2
  { exists_finsupp_finite_place_exponents := is_surjective_mod_prime.absolute_value_extension_laws
    short := is_surjective_mod_prime.absolute_value_linear_independence is_surjective_mod_prime.absolute_value_independence_theorem is_surjective_mod_prime.absolute_value_independence_condition_holds
    bracket := is_surjective_mod_prime.finite_field_independence
    presentation_relation := is_surjective_mod_prime.valued_independence_hypothesis_holds is_surjective_mod_prime.finite_field_independence
    projection_mul_transport_absorb := FieldExtensionData.finite_type_field_condition
    ext := FieldExtensionData.integral_extension_principle
    closure := bombieri_lang_height_hypothesis.exists_derivation_extension_to_algebraic_closure
    lift := EffectiveHeightBounds.exponential_integrability_inequality.intermediate_field_condition_holds_4
    cut := EffectiveHeightBounds.exponential_integrability_inequality.subfield_descent_1
    power_growth_bound := core_criterion_2
    parameters := fun a => polynomial_estimate_shift s a 0
    factor := fun a => s.factor a _ _ (siegel_generator_step_of_iterate_gap (i := 1) (j := 2) s.exists_bihomogeneous_coordinates) (property_of_integral_matrix_witness s a s.root 0)
      (property_of_integral_matrix_witness s a s.height 0)
    witt_transform_of_linear_independent := One.arithmetic_polynomial_condition_holds_15 }

end w_arith.V.number_field_polynomial_2
