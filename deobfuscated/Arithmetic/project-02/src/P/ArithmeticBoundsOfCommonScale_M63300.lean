module
public import P.ArithmeticHypotheses_M29925
public import P.NormalLevelIterationBound_M49303
public import P.SemilinearDegreeTransfer_M13087
public import P.HomCongruenceOfTraceNondegenerate_M42915
public import P.GoodReduction_M62853
public import P.ExistsNonzeroMaximalMinor_M05264
public import P.DerivationsCompatibleUnderMap_M74449
public import P.ExistsCenterOfProper_M73950
public import P.SchemeConditionHolds_M88600
public import P.Constants_M59092
public import P.GeometricValuationBound_M68838
public import P.LinearIndependentOfLocalMatrix_M09976
public import P.KerResidueMapEqMaximalIdeal_M72653
public import P.SchemeValuationApproximation_M14478
public import P.AlgebraMapMemOfGeneratorMem_M69506
public import P.AlgebraMapMemOfGeneratorMem_M87852
public import P.AbsoluteValueExtensionLaws_M08817
public import P.RatCastMemAndVal_M19669
public import P.ValuationProductConditionHolds_M05400
public import P.ValEqHomOfMem_M72601
public import P.ResidueCongrMul_M76856
public import P.AuxiliaryProductEstimate_M10514
public import P.FormalSeriesRelationAevalAndValue_M05487
public import P.LtPrimePowerWindow_M72548
public import P.ValuationSupportBound_M57074
public import P.ExceptionalMono_M57179
public import P.LocalValuationConditionHolds_M73044
public import P.ValuationComparisonHolds_M53362
public import P.ExistsTracePolynomial_M00905
public import P.ValuativeIndependence_M91988
public import P.MemOfMemAdjoin_M87209
public import P.FiniteSetBoundReductionHolds_M00280
public import P.PlaceCompatibilityHolds_M83589
public import P.FormalRelationOfSectionGerm_M58586
public import P.DerivationVanishesOfEmptySupport_M80057
public import P.LocalNormBound_M86148
public import P.HomogeneousIdealLinearSpecialization_M69610
public import P.QuadraticFormScaling_M70984
public import P.ValuationProductConditionHolds_M66622
public import P.ValuationReductionCriterion_M21800

@[expose] public section

namespace w_arith.MonotoneChainCompleteness

theorem arithmetic_bounds_of_common_scale : ArithmeticHypotheses where
  ideal_valuation_data := local_bound_holds
  integer_ideal_data := formally_smooth_derivation_extension_holds
  ideal_submodule_data := adic_derivation_extends
  ideal_valuation_relation := good_reduction
  ideal_linear_independence := exists_unit_derivation_minor
  localFrame := local_degree_estimate_1
  centre := valuation_center_exists
  exists_affine_denominator := scheme_condition_holds
  exists_derivation_test_family := exists_affine_generators
  geometric_valuation_condition_7 := geometric_valuation_bound
  scheme_data := finite_place_bound_holds_1
  parameters := ramification_property
  rank := scheme_valuation_approximation
  arithmetic_valuation_data := locally_integral
  number_field_valuation_relation := exists_integral_plucker_multiple
  exists_finsupp_finite_place_exponents := absolute_value_extension_laws_1
  absolute_value_data_1 := extension_height_bound_1
  adelic_height := valuation_product_condition_holds_2
  arithmetic_polynomials := log_height_extension_laws
  arithmetic_finset_data := local_height_estimate_2
  arithmetic_polynomial_data := valuation_height_estimate
  genericPoint := local_valuation_bound_2
  field_matrix := integrality_at_place
  dualBasis := valuation_support_bound
  arithmetic_polynomial_principle_1 := valuation_growth_reduction_holds
  vojta_bounds_diagonal := local_valuation_condition_holds_4
  polynomial_valuation_5 := valuation_comparison_holds_1
  intermediate_polynomial_condition_51 := exists_trace_polynomial
  intermediate_natural_condition := valuative_independence
  atlas := arithmetic_valuation_condition_holds_4
  intermediate_number_field_condition_5 := finite_set_bound_reduction_holds
  number_field_valuation_condition_holds_11 := place_compatibility_holds
  scheme_data_1 := clear_local_denominators
  local_valuation_condition_holds_3 := valuation_extension_condition_holds_5
  number_field_integrality_8 := local_norm_bound_1
  geometric_field_data := local_arithmetic_condition_holds
  placesOver := local_degree
  number_field_finset_data := valuation_product_condition_holds
  number_field_finset_conditions := valuation_reduction_criterion

end w_arith.MonotoneChainCompleteness
