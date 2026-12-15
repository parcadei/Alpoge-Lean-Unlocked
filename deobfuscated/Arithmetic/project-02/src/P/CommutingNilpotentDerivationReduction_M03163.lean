import P.BlockEvaluationBound_M56680
import P.DistLeOfRareResidueError_M40616
import P.ArithmeticNormBoundOfCurveHypotheses_M60692
import P.NumberFieldCoordinateConditions_M79891
import P.SumSmulDivPowMem_M70738
import P.AdditionFormulaDerivatives_M52113
import P.ExistsColumnChoiceForDetProduct_M45049
import P.ExistsCommonFieldOfSameRelations_M71601
import P.PrimeSpecializationOfUniformizer_M39803
import P.AbsoluteValueProductConditionHolds_M90370
import P.PrimeSpecializationOfUniformizer_M58363
import P.LocalizationRelationOfWeightedSumEqZer_M14405
import P.ArchimedeanBoundHolds_M70413
import P.AbsValueOfValuation_M41104
import P.ExistsRefiningValuationSubring_M75367
import P.SumPowLeTypeCountMulBound_M97339
import P.AbsoluteValueOnIntermediateField_M06858
import P.ArithmeticNormConditionHolds_M05806
import P.ExistsScaledComparisonMaps_M12067
import P.TraceSpanOfPairedScalars_M53785
import P.ExistsRingModelOfGaloisRatFunc_M62072
import P.IntermediateFieldAbsBound_M98155
import P.PlaceExtOfRingEq_M70075
import P.PrimeSpecializationOfUniformizer_M88125
import P.TensorPowerSmul_M14031
import P.ArithmeticNormComparisonOfCurveHypothe_M27347
import P.ExistsPrimeLeOfDerivativeDetNotMem_M55627
import P.TranscendentalOfDerivationEqOne_M98768

namespace w_arith.ValuedFieldExtensions_5.Scheme

structure ParameterFamilyControl : Prop where
  place_condition_1 : absolute_value_bound_condition_6
  field_algebra_condition_17 : embedding_order_of_pair_size_le_one
  exists_galois_extension_of_solution : torsion_conjecture
  number_field_abs_value_condition_3 : absolute_value_bound_5
  submodule_independence_1 : number_field_absolute_value_condition_9
  finite_submodule_data : compatible_valuation_subring_extension
  number_field_extension_condition_157 : differential_parameter_change
  scheme_polynomial_condition : cartier_image_on_subfield_closure
  tower_1 : Tow_100
  exists_curve_derivation_bound : AffineRatioCover
  finite_valuation_condition_41 : finite_place_condition_of_smooth_atlas
  scheme_valuation_property_1 : valuation_level_zero_of_frobenius_lift

theorem commuting_nilpotent_derivation_reduction (k : Ari_101) (c : IntermediateFieldIndependence_2.Bou_101) : ParameterFamilyControl :=
  have h_loc_496 : CenteredValuation := abs_100
  have h_loc_18918 : arithmetic_norm_bound := arithmetic_norm_bound_of_curve_hypotheses k
  have h_loc_9922 : arithmetic_norm_comparison := arithmetic_norm_comparison_of_curve_hypotheses k
  have h_loc_3960 : absolute_value_comparison := absolute_value_product_condition_holds
  have h_loc_21780 : number_field_extension_condition := int_105 k h_loc_496
  have h_loc_1180 : submodule_fg_of_finite_dimensional_containment := intermediate_differential_of_valuation h_loc_496 h_loc_21780
  have h_loc_25177 : InvariantSpanningFamily := absolute_value_condition_of_subfield
  have h_loc_6371 : bombieri_lang_condition := abs_value_bound_of_valuation
  have h_loc_8824 : Closed_1 := archimedean_estimate_reduction_holds h_loc_496 h_loc_6371
  have h_loc_12638 : DifferentialMatrixModel := valuation_restricts_to_subfield
  have h_loc_7134 : arithmetic_norm_estimate := number_field_abs_value_bound k
  have h_loc_24221 : CompatibleCoordinateModel := arithmetic_norm_condition_holds k h_loc_496 h_loc_18918 h_loc_9922 h_loc_12638 h_loc_7134
  have h_loc_7904 : AffineRatioCover := prime_independence_condition_holds_2 k h_loc_496 h_loc_3960 h_loc_24221
  have h_loc_10430 : valuation_level_zero_of_frobenius_lift := abs_value_of_valuation k h_loc_496
  have h_loc_16345 : absolute_value_bound_condition_6 := absolute_value_bound_condition_holds_1 k
  have h_loc_11473 : torsion_conjecture := archimedean_bound_holds_2 k
  have h_loc_21211 : absolute_value_bound_5 := abs_bound_of_valuation c k
  have h_loc_23060 : number_field_absolute_value_condition_9 := local_height_condition_holds_5 c h_loc_11473 h_loc_21211
  have h_loc_13587 : compatible_valuation_subring_extension := global_height_condition_holds_2
  have h_loc_20122 : number_field_absolute_value_bound_6 := embedding_bound_holds h_loc_496 h_loc_6371 h_loc_11473 h_loc_13587
  have h_loc_2948 : finite_place_condition_of_smooth_atlas := conjugate_bound_holds h_loc_496 h_loc_1180 h_loc_25177 h_loc_8824 h_loc_23060 h_loc_20122
  have h_loc_2370 : absolute_value_normalization_9 := eval_ratio_le_local_bound k
  have h_loc_13324 : embedding_order_of_pair_size_le_one := absolute_value_on_intermediate_field c k h_loc_2370
  have h_loc_12500 : cartier_image_on_subfield_closure := absolute_value_of_ring_of_integers h_loc_11473
  have h_loc_5406 : differential_parameter_change := intermediate_field_abs_bound k
  have h_loc_15045 : Tow_100 := intermediate_valuation_of_number_field c k
  ⟨h_loc_16345, h_loc_13324, h_loc_11473, h_loc_21211, h_loc_23060, h_loc_13587, h_loc_5406,
    h_loc_12500, h_loc_15045, h_loc_7904, h_loc_2948, h_loc_10430⟩

theorem done : Ari_101 → IntermediateFieldIndependence_2.Bou_101 → (∀ g, 2 ≤ g → SmoothCurve_1.sharp_mordell_conjecture_for_genus g) → dedekind_weight_condition_2 → vojta_point_inequality :=
  block_evaluation_bound abs_100 arithmetic_norm_bound_of_curve_hypotheses arithmetic_norm_comparison_of_curve_hypotheses absolute_value_product_condition_holds int_105 intermediate_differential_of_valuation absolute_value_condition_of_subfield abs_value_bound_of_valuation archimedean_estimate_reduction_holds valuation_restricts_to_subfield
    number_field_abs_value_bound arithmetic_norm_condition_holds prime_independence_condition_holds_2 abs_value_of_valuation absolute_value_bound_condition_holds_1 archimedean_bound_holds_2 abs_bound_of_valuation local_height_condition_holds_5 global_height_condition_holds_2 embedding_bound_holds conjugate_bound_holds eval_ratio_le_local_bound
    absolute_value_on_intermediate_field absolute_value_of_ring_of_integers intermediate_field_abs_bound intermediate_valuation_of_number_field polynomial_bound_of_ideal

end w_arith.ValuedFieldExtensions_5.Scheme
