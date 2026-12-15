import P.PropertyOfIntegralMatrixWitness_M40937
import P.IsIntegralOfMemSubalgebra_M75655
import P.MapPowAndAevalOfMapMulRight_M99448
import P.ExistsBoundedLocalIdealExpansion_M22613
import P.EffectiveFormBoundMono_M44083
import P.EffectiveFormBoundMono_M05848
import P.IntegralPolynomialCoordinateCondition_M99353
import P.ExistsIntegralPolynomialRelation_M76214
import P.NumberFieldIntegralEstimate_M36350
import P.NumberFieldIntegralProperty_M34494
import P.MapAevalInt_M15638
import P.IntegralityOfSiegelGeneratorStep_M40949
import P.ExceptionalMono_M67967

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages
open w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses

theorem polynomial_relation_hypotheses : PolynomialRelationHypotheses where
  linear := w_arith.IntegralPolynomialCoordinates.algebraic_integrality
  relation := w_arith.IntegralPolynomialCoordinates.polynomial_size_majorant
  zeros := w_arith.IntegralPolynomialCoordinates.number_field_integrality_condition_holds_4
  rank := w_arith.IntegralPolynomialCoordinates.arithmetic_integrality_condition_2
  small := IntegralPolynomialCoordinates.integral_polynomial_coordinate_condition
  transfer := w_arith.IntegralPolynomialCoordinates.polynomial_core_property
  degree := integral_element_condition_holds_1
  witness := number_field_integral_estimate_2
  bounded_forms := number_field_integral_property
  traces := number_field_finset_condition_3
  analytic_family_specialization_1 := integrality_of_siegel_generator_step
  fields := number_field_integrality_condition_holds_2

theorem minpoly_exponential_bound (s : BihomogeneousHeightBounds) (a : ℕ) (lift : EffectiveHeightBounds.exponential_integrability_inequality.section_frame_intermediate_field_condition)
    (minpoly : Pol_100.siegel_family_integral_extension_condition_1) (place : FieldExtensionData.contraction_absolute_valuation_condition) (projection_mul_transport_absorb : FieldExtensionData.valuation_compatibility_with_absolute_values)
    (ext : FieldExtensionData.absolute_value_valuation_condition_1) : is_arithmetic_degree_bound a (hom_congruence_of_trace_nondegenerate a 9) fun g => 2 ^ hom_congruence_of_trace_nondegenerate a 9 g :=
  exponential_arithmetic_degree_bound s a polynomial_relation_hypotheses lift minpoly place projection_mul_transport_absorb ext

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages
