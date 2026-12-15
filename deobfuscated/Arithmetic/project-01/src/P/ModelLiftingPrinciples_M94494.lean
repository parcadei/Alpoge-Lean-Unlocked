import P.CubicSplittingSizeBounds_M19687
import P.LogarithmicBoundData_M65696
import P.ExponentGrowth_M14770
import P.CoreExistenceConditionHolds_M32173
import P.TwentiethRootPow_M91185
import P.PairedIntegralsNonneg_M33512
import P.NnrealLogBound_M14058
import P.ExponentialDecayLeInvSqrt_M22957
import P.NnrealEstimate_M64576
import P.MeasureLinearIndependence_M57653
import P.InvariantSiegelFamilyMonoInP_M17012
import P.NonnegativeHeightBound_M26604
import P.CharZeroCoordinateEstimate_M86881
import P.WeightedIndexSumBound_M63678
import P.CoreConditionHolds_M92170
import P.UniformCriterionRefl_M38696
import P.DistScaledImagesLe_M27258
import P.ConvolutionValuationEq_M78643
import P.ValuationAevalCongr_M55206
import P.UltrascaleBounds_M70733
import P.RelationWeightInl_M04272
import P.CutoffDistLeOfRowBounds_M63929
import P.IntegralMulShiftBound_M52282
import P.CoordinateDataZero_M37402
import P.PrimeParameterAddResidueLe_M59977
import P.SuccessorIndexLeft_M28782
import P.DistScaledLocalImagesLe_M77599
import P.IsUnitPrimeModPrimePow_M22125
import P.MulLogLeQuadratic_M34192
import P.CoreSpecializationHolds_M63502
import P.ScaleSeparationBound_M28604
import P.NormalizedCoordinatesMemAdjoin_M92221
import P.ConvolutionValuationEq_M67123
import P.AdaptedCoefficientsReindex_M91134
import P.AbsGeneratorEvalBound_M10335
import P.ReindexMul_M20422
import P.ResidueFiniteness_M15170
import P.CoreConditionOfPrimeResidues_M21601
import P.CoreEstimate_M93475
import P.RealBoundProperty_M32769
import P.FiniteFamilyWeightBound_M40324
import P.QuarterLeSumWeights_M07313
import P.LatticeInfBound_M75932
import P.MatrixDiffMono_M95452
import P.NormalizedLieRepresentation_M99837
import P.MapPreservesResidualSet_M26004
import P.IterationLinearEstimate_M32902
import P.LeSmulStepZero_M88282
import P.ResidualIdealBoundLeOne_M39350
import P.PrimeLogProductBound_M18205
import P.GeneratorLabelUnique_M36561
import P.ResidualIdealBoundLeOne_M44029
import P.BaseProperty_M54239
import P.LengthLeSumMap_M40036
import P.CoreComparisonForMaskedCoefficients_M15699
import P.ResidueDegreeBound_M50632
import P.AbsLeExpOfLogBound_M70092
import P.FiniteSumEstimate_M34396
import P.AuxiliaryConstantLogBounds_M74452

namespace w_arith.E.RationalUltrascale

theorem model_lifting_principles_1 : ModelLiftingPrinciples where
  log_exp_identity := core_existence_condition_holds
  log_condition_1 := nonnegative_log_property
  log_condition := nonnegative_log_estimate_2
  log_comparison := nnreal_log_bound_1
  log_estimate_3 := nonnegative_logarithm_estimate
  nnreal_estimate := core_assumption_holds
  measure_independence_eq := measure_linear_independence
  log_scale_condition := nonnegative_log_condition
  real_identity := nonnegative_height_bound_1
  logarithmic_bound := logarithmic_coordinate_bound
  log_estimate_4 := nonnegative_real_log_criterion
  finite_set_identity := core_condition_holds_2
  finite_norm_bound_7 := finite_weight_bound
  prime_weight_estimate_2 := rational_place_estimate
  upperBound := core_hypotheses_hold
  matrix_norm_cutoff := core_estimate_holds
  finite_family_eq := finite_relation_bound
  finite_index_identity := finite_family_theorem_2
  finset_card_eq := core_regularity_holds
  fin_spec := core_boundedness_holds
  finset_identity_1 := finite_compatibility
  number_field_valuation_spec_1 := finite_system_estimate
  finset_spec_1 := core_descent_holds
  number_field_prime_criterion_3 := prime_field_core_property
  prime_measure_spec := measure_prime_condition_holds
  nnreal_log_spec := core_existence_holds_1
  nnreal_log_bound := core_specialization_holds
  real_log_identity_1 := log_scale_estimate_2
  number_field_norm_bound_2 := number_field_norm_estimate
  nnreal_log_estimate := nonnegative_log_estimate
  finite_family_bound_11 := nonnegative_weight_theorem
  prime_cardinality_bound_1 := prime_density_of_uniform_core_hypotheses
  logarithmic_comparison := nnreal_log_bound_2
  residue_identity_1 := residue_finiteness_1
  prime_residue_identity := core_condition_of_prime_residues
  nnreal_real_spec := core_estimate_3
  nnreal_coe_relation := real_bound_property
  finite_nnreal_bound := finite_family_weight_bound
  residue_finset_identity := modular_finset_property
  prime_finset_spec := core_extension_holds
  nat_bound_1 := core_arithmetic_condition_holds
  number_field_card_bound_1 := core_compatibility_holds
  real_bound_identity := nonnegative_real_condition_holds
  log_bound_spec := logarithmic_bound_holds
  corner := core_descent_holds_1
  finite_nnreal_condition := finite_weight_estimate
  prime_fintype_spec := prime_bound_holds_1
  congruence := core_conclusion_holds
  liouville := arithmetic_core_property
  reduction := base_property
  natural_number_estimate_2 := finite_nonnegative_bound
  polynomial_parts := core_comparison_for_masked_coefficients
  number_field_finset_spec := core_valuation_condition_holds
  nat_bound := core_height_condition_holds
  finite_set_bound_5 := finite_sum_estimate
  auxiliary_constant_log_bounds := nonnegative_log_estimate_1

theorem prime_list_auxiliary_bound : PrimeListAlgorithms.finite_list_growth_bound auxiliaryConstant_1 := prime_list_of_model_lifting G.exponent_growth logarithmic_bound_data model_lifting_principles_1

theorem auxiliary_constant_spec : packing_function_condition_1 auxiliaryConstant_1 := PrimeListAlgorithms.prime_residue_criterion_14 auxiliaryConstant_1 prime_list_auxiliary_bound

end w_arith.E.RationalUltrascale
