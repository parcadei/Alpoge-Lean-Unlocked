import P.PlaceValEqZeroIff_M25560
import P.FiniteValuationExponentBound_M56165
import P.ExistsUniformizer_M12538
import P.DerivationZeroOnAlgebraicExtension_M16625
import P.IsDomainTensorProduct_M40137
import P.WeightSingle_M61799
import P.DegreeNonnegOfEffective_M91110
import P.IntegralExtensionMap_M82502
import P.ValuationMapEqOneOfEqOne_M71203
import P.RankEqNegDegreeSubDegree_M02419
import P.FinrankZeroDivisorSpace_M43554
import P.DegreeNonnegOfEffective_M65008
import P.ExistsFractionOfMemLocalSubring_M38966
import P.AlgebraValuationCondition_M19002
import P.DerivationEvalPolynomialFormula_M92842
import P.IntermediateFieldValuationProperty_M50967
import P.ResidueSpecializationNeZero_M49513
import P.AnalyticBidiscBound_M60305
import P.PlaceBoundConstMul_M89179
import P.PlaceBoundConstMul_M06284
import P.IntermediateFieldValuationBound_M12533
import P.AdjoinGenEqTop_M01268
import P.SubmoduleExponentProd_M71342
import P.IntermediateFieldSubmoduleCondition_M74696
import P.ExpansionCoeffEq_M47181
import P.PlaceBoundConstMul_M11808
import P.ValuationExtensionAlgebraCriterion_M35667
import P.IntegralValuationCondition_M86698
import P.ValuationAevalEqOneOfTranscendental_M22678
import P.FiniteDimensionalAdjoinBaseChange_M55221
import P.IntermediateFieldValuationBound_M50890
import P.FinitePlacesFailingLocalFinrankBound_M42751
import P.NeConstantOfOrderOne_M91020
import P.ValuationSubmoduleAlgebraCriterion_M35999
import P.WeightSingleRelation_M46573
import P.WeightSingle_M68894
import P.IntermediateValuationCriterion_M00851
import P.IntegralIntermediateValuationProperty_M53220
import P.IsIntegralOfSubalgebraInclusion_M74826
import P.ValuationExponentUnitMulUniformizer_M74752
import P.ThetaTranslateMul_M89526
import P.FinsuppValuationCondition_M94564
import P.AdjoinInvEq_M15452
import P.LinearIndependentPowersOfTranscendenta_M44965
import P.PullbackMemSectionSpaceIff_M20091
import P.RankEqDivisorDegree_M28832
import P.DegreeNonnegOfEffective_M49587
import P.IntegerValuationCondition_M83149
import P.RatfuncVariableNeConstantOfPole_M68601
import P.WeightSingle_M84943
import P.DifferentialMemClosureOfUniformizer_M72004
import P.TransferOfSurjectiveReindexing_M98639
import P.ValuationIntermediateFieldCriterion_M37531
import P.ValuationExponentPow_M17366
import P.NeZeroOfOrderOne_M66134
import P.PlaceProjectionOfMem_M02246
import P.PlaceFunctionSubmoduleLe_M20177
import P.ValuationFieldRestriction_M43523
import P.ValuationSubringEqOfDvrLe_M21743
import P.WeightSingle_M73577
import P.NeZeroOfNotConstant_M40420
import P.LaurentCoeffEqZeroOfLt_M23701
import P.FgAdjoinAndIsTranscendenceBasis_M59268
import P.ValuationOfIntegralTensor_M26312
import P.PowPreservesInvariantSubmodule_M48477
import P.IntegralBasisComparison_M60769
import P.FinrankBoundTransportIff_M27770
import P.ExistsConstantSubOrderPos_M76985
import P.OrderAddEqOfHigherOrder_M22092
import P.ConjugateDualListCriterion_M53248
import P.RationalFieldValuationCondition_M87636
import P.AlgebraMapRatFuncNeZero_M83378
import P.LocalApproximationOfPlaceBounds_M95967
import P.SpanSingletonNeTopOfTranscendental_M43064

namespace w_arith.IntermediateFieldIndependence_2

theorem bounded_height_interpolation_1 : Bou_101 := by
  have h_loc_8734 : nonconstant_transcendental_and_finite_extension := integral_intermediate_valuation_property
  have h_loc_22564 : intermediate_polynomial_condition_1 := algebra_valuation_condition
  have h_loc_3249 : subfield_polynomial_condition_2 := intermediate_field_polynomial_valuation
  have h_loc_380 : valuation_base_change_property := rational_field_valuation_condition
  have h_loc_1781 : valuation_field_condition_2 := intermediate_field_valuation_condition_26 h_loc_8734
  obtain ⟨h_arg_13475, h_arg_760, h_arg_11779, h_arg_5490, h_arg_6597⟩ := ideal_valuation_condition_1 h_loc_1781
  have h_loc_13722 : intermediate_polynomial_condition_4 := polynomial_valuation_comparison h_loc_1781 h_loc_8734 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490
  have h_loc_14785 : valuation_restriction_condition_8 := valuation_field_comparison_5 h_loc_1781 h_loc_8734 h_arg_13475 h_arg_5490
  have h_loc_23898 : curve_function_field_infinite_places := valuation_extension_algebra_criterion h_loc_14785 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490
  have h_loc_7280 : distinct_places_order_separation := valuation_ideal_criterion_4 h_loc_1781 h_arg_13475 h_arg_5490
  have h_loc_11409 : valuation_condition_on_intermediate_fields := finite_valuation_exponent_bound h_loc_7280 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490
  have h_loc_5541 : intermediate_polynomial_condition := finite_place_approximation_1 h_loc_11409 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490 h_arg_6597
  have h_loc_1780 : valuation_descent_property_2 := intermediate_polynomial_valuation_bound_1 h_loc_5541 h_loc_8734 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490
    h_arg_6597 h_loc_13722
  have h_loc_7393 : finite_place_support := intermediate_field_valuation_bound_19 h_loc_1780 h_arg_13475 h_arg_11779
  have h_loc_24249 : constant_of_place_condition := intermediate_valuation_criterion h_loc_14785 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490
  have h_loc_23141 : intermediate_field_polynomial_property := valuation_submodule_algebra_criterion h_arg_13475 h_arg_760 h_arg_11779
  obtain ⟨h_arg_13708, h_arg_11735⟩ := valuation_extension_criterion_16 h_loc_23141 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490 h_arg_6597 h_loc_13722
    h_loc_24249
  have h_loc_17008 : valuation_lifting_property_2 := adjoin_valuation_criterion_1 h_loc_8734 h_loc_23141 h_arg_13708 h_arg_11735 h_arg_13475 h_arg_760 h_arg_11779
    h_arg_5490 h_loc_7393 h_loc_5541
  have h_loc_25169 : intermediate_field_polynomial_condition_13 := valuation_extension_7 h_loc_17008 h_loc_1780 h_arg_13708 h_arg_11735 h_loc_8734 h_loc_7393 h_arg_13475
  have h_loc_15692 : principal_divisor_degree_eq_zero := divisor_valuation_condition_1 h_loc_25169 h_loc_7393 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490
  have h_loc_10298 : valued_field_comparison_2 := intermediate_field_valuation_criterion_8 h_loc_17008 h_loc_25169 h_loc_15692 h_arg_13708 h_arg_11735 h_loc_23141 h_loc_7393 h_arg_13475
    h_arg_760 h_arg_11779 h_arg_5490 h_loc_5541
  have h_loc_15762 : divisor_space_finrank_difference_formula := divisor_valuation_bound_1 h_loc_5541 h_arg_13708 h_arg_11735 h_loc_23141 h_arg_13475 h_arg_760
    h_arg_11779 h_arg_5490 h_arg_6597 h_loc_13722
  have h_loc_2745 : divisor_riemann_roch_formula := divisor_valuation_bound h_loc_15762 h_loc_10298 h_arg_13708 h_arg_11735 h_loc_15692 h_loc_23141 h_loc_5541 h_arg_13475 h_arg_760
    h_arg_11779 h_arg_5490 h_loc_13722 h_arg_6597
  have h_loc_25017 : place_functional_mul_representation := divisor_section_valuation_property h_loc_2745 h_arg_13708 h_arg_11735 h_loc_23141 h_loc_15692 h_loc_7393 h_arg_13475
    h_arg_760 h_arg_11779 h_arg_5490
  obtain ⟨h_arg_8579, h_arg_556⟩ := integer_finset_valuation_condition h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490 h_loc_13722 h_arg_6597
  have h_loc_13570 : field_polynomial_condition_3 := ideal_subfield_valuation_condition h_arg_8579 h_arg_556 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490
    h_loc_13722
  have h_loc_5530 : integral_closure_iff_place_condition := integral_valuation_condition_17 h_loc_1781 h_loc_7280 h_loc_14785 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490
    h_loc_8734
  have h_loc_4521 : frame_nonempty_of_pos := adjoin_valuation_criterion h_loc_8734 h_loc_22564 h_loc_3249
  have h_loc_17012 : interpolation_polynomial_extension_condition := intermediate_field_valuation_property h_loc_8734 h_loc_22564
  have h_loc_16425 : derivation_place_order_shift := integral_closure_valuation_property h_loc_5530 h_loc_8734 h_loc_4521 h_arg_13475 h_arg_760 h_arg_11779
    h_arg_5490 h_loc_13722 h_loc_7280
  have h_loc_2191 : extension_polynomial_criterion := rational_finset_valuation_condition h_loc_16425 h_arg_8579 h_arg_556 h_loc_13570
    h_loc_4521 h_loc_17012 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490 h_loc_13722
  have h_loc_17601 : finite_support_frame_derivative_orders := valuation_intermediate_field_bound_2 h_loc_7393 h_loc_25169 h_loc_2191 h_loc_13570 h_loc_17012 h_arg_13475 h_arg_760
    h_arg_11779 h_arg_5490 h_arg_6597
  have h_loc_16365 : interpolation_polynomial_descent_condition := algebraic_field_valuation_condition h_loc_2191 h_loc_13570 h_loc_17012 h_arg_13475 h_arg_6597 h_loc_17601 h_loc_4521
    h_arg_760 h_arg_11779 h_arg_5490
  have h_loc_2462 : residue_coeff_independent_of_uniformizer := finite_integer_valuation_bound h_loc_13570 h_arg_556 h_arg_8579 h_loc_2191 h_loc_17012
    h_loc_4521 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490 h_loc_13722
  have h_loc_2225 : polynomial_extension_condition_31 := valuation_intermediate_field_criterion_1 h_loc_17012
  obtain ⟨h_arg_177, h_arg_10939, h_arg_773⟩ := finite_field_family_valuation_condition h_loc_13570 h_arg_8579 h_arg_556 h_loc_2462
    h_loc_16365 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490 h_loc_13722 h_arg_6597
  have h_loc_13926 : polynomial_generator_bound_1 := valuation_intermediate_field h_loc_13570 h_arg_8579 h_loc_2191 h_loc_2462 h_loc_17012 h_arg_13475
    h_arg_6597 h_arg_760 h_arg_11779 h_arg_5490
  have h_loc_16027 : valuation_compatibility_3 := submodule_dimension_principle
  have h_loc_18279 : projected_endomorphism_scalar_vanishes := additive_submodule_valuation_condition h_loc_16027
  have h_loc_5122 : projected_mul_scalar_residue_formula := finite_valuation_bound_1 h_loc_16027 h_loc_13570 h_arg_8579 h_arg_556 h_loc_2191
    h_loc_17012 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490 h_loc_13722 h_arg_6597
  have h_loc_23624 : finite_support_and_sum_residues_eq_zero := valuation_condition_of_subfield_polynomial h_loc_7393 h_loc_18279 h_loc_5122 h_loc_16027 h_loc_2745 h_loc_24249 h_loc_23141
    h_arg_13708 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490 h_arg_6597 h_loc_5541 h_loc_2225
  have h_loc_4538 : valuation_subfield_condition_1 := valuation_function_condition h_loc_23624 h_arg_177 h_arg_10939 h_loc_17601 h_loc_16365 h_arg_13475 h_arg_760
    h_arg_11779 h_arg_5490
  have h_loc_509 : dedekind_arithmetic_condition := valuation_extension_bound_17 h_loc_25017 h_loc_4538 h_loc_2745 h_arg_177 h_arg_10939 h_arg_773 h_loc_16365
    h_loc_23141 h_loc_5541 h_arg_8579 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490 h_arg_6597 h_loc_13722
  have h_loc_11238 : divisor_degree_eq_complement_finrank := place_submodule_criterion h_loc_509 h_loc_2745 h_loc_4538 h_loc_23141 h_arg_13708 h_arg_177
    h_arg_10939 h_arg_773 h_loc_16365 h_loc_5541 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490 h_arg_6597
  have h_loc_21350 : valuation_compatibility_property := field_submodule_valuation_condition h_loc_4521 h_loc_17012 h_loc_16365 h_loc_23141 h_loc_17601 h_loc_2191
    h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490 h_arg_6597
  have h_loc_15645 : simple_extension_condition := valuation_field_restriction_1 h_loc_2745 h_loc_11238 h_loc_21350 h_loc_24249 h_loc_23141
    h_arg_13708 h_arg_11779
  have h_loc_7332 : polynomial_shift_condition := valuation_field_descent h_loc_15645 h_loc_24249 h_loc_23141 h_arg_13708 h_arg_11779
  have h_loc_19228 : divisor_space_eq_bot_of_neg := finsupp_submodule_valuation_condition h_loc_15692 h_loc_7393 h_loc_23141 h_arg_13475
  obtain ⟨h_arg_12892, h_arg_6100, h_arg_736⟩ := field_finsupp_valuation_condition h_loc_15645 h_loc_7332 h_loc_19228 h_arg_13708 h_arg_11735 h_loc_23141
    h_loc_15692 h_loc_7393 h_arg_13475 h_loc_4521 h_loc_23898
  have h_loc_24155 : strong_approximation_away_from_place := valuation_of_subfield_polynomial_condition h_loc_7393 h_loc_15645 h_arg_12892 h_loc_5541 h_loc_23141
    h_loc_19228 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490 h_loc_4521
  have h_loc_23933 : polynomial_trace_bound := intermediate_field_submodule_condition h_loc_15645 h_loc_7332 h_arg_12892 h_loc_25169 h_loc_23141 h_loc_15692 h_loc_7393 h_arg_13475
    h_loc_4521 h_arg_760 h_arg_11779 h_arg_5490
  have h_loc_8946 : BoundedCurveFrames := finsupp_valuation_condition_1 h_loc_23141 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490
  have h_loc_15117 : polynomial_norm_condition_1 := finsupp_submodule_valuation_bound h_loc_8946 h_loc_15645 h_arg_12892 h_loc_19228 h_loc_23141 h_arg_13708 h_arg_13475
    h_loc_4521
  have h_loc_12928 : field_polynomial_property_1 := dedekind_valuation_condition_11 h_loc_380 h_loc_1781 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490
  have h_loc_10361 : rat_func_curve_field_with_zero_invariant := rational_finsupp_valuation_condition h_loc_380 h_loc_12928 h_loc_7332 h_loc_16365 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490
    h_arg_6597 h_loc_4521
  have h_loc_9657 : algebraic_generator_condition := intermediate_field_valuation_bound_2 h_loc_8734
  have h_loc_22973 : polynomial_lifting_condition_26 := intermediate_field_valuation_bound_17 h_loc_8734
  have h_loc_2472 : valuation_scaling_in_finite_extensions := integer_valuation_condition h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490 h_arg_6597
  have h_loc_4875 : interpolation_intermediate_field_poly_condition := single_pole_valuation_property h_loc_2472 h_loc_25169 h_loc_24155 h_loc_7393 h_loc_24249 h_loc_14785 h_arg_13475
    h_arg_760 h_arg_11779 h_arg_5490
  have h_loc_22582 : divisor_membership_under_scalar_extension := finite_valuation_condition_17 h_loc_2472 h_loc_4875 h_loc_23141 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490
    h_arg_6597
  have h_loc_3917 : order_norm_eq_sum_orders_above := intermediate_valuation_comparison_2 h_loc_4875 h_loc_2472 h_loc_5530 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490 h_arg_6597
    h_loc_13722 h_loc_5541
  have h_loc_16436 : specialized_mul_charpoly_factorization := intermediate_place_estimate_1 h_loc_4875 h_loc_2472 h_loc_3917 h_loc_5530 h_loc_13722 h_arg_13475
    h_arg_760 h_arg_11779 h_arg_5490 h_loc_5541
  have h_loc_21864 : analytic_regularity_condition_8 := valuation_restriction_criterion h_loc_4875 h_loc_2472 h_loc_7332 h_loc_16365 h_loc_4521 h_loc_22564 h_loc_17601
    h_loc_2191 h_loc_13570 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490 h_arg_6597 h_loc_7393
  have h_loc_7184 : simple_extension_degree_bound := intermediate_field_finsupp_condition h_loc_15645 h_loc_7332 h_arg_12892 h_arg_6100 h_loc_22973 h_loc_4875 h_loc_2472
    h_loc_21864 h_loc_25169 h_loc_23141 h_loc_7393 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490
  have h_loc_5641 : curve_function_field_tensor_self_is_domain := valuation_of_integral_tensor h_loc_8734
  have h_loc_14111 : intermediate_field_polynomial_condition_53 := base_change_valuation_property h_loc_8734
  have h_loc_10438 : field_extension_polynomial_condition_1 := intermediate_field_valuation_bound_29 h_loc_1781 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490 h_arg_6597
    h_loc_5530 h_loc_14785 h_loc_2472
  have h_loc_2845 : bifiltered_polynomial_condition := intermediate_valuation_extension_3 h_loc_22564 h_loc_3249
  have h_loc_6178 : polynomial_descent_condition_15 := submodule_valuation_of_extension_criteria h_loc_2845 h_loc_16365 h_loc_17012 h_arg_5490 h_arg_13475 h_arg_760 h_arg_11779
    h_arg_6597 h_loc_13722 h_loc_23898 h_loc_17601 h_arg_8579 h_loc_2191 h_loc_13570 h_loc_10438 h_loc_23141 h_arg_13708
    h_loc_15645 h_loc_7332 h_arg_12892 h_arg_11735 h_loc_4521
  have h_loc_15277 : intermediate_polynomial_descent := finsupp_valuation_of_algebraic_conditions h_arg_12892 h_loc_23898 h_loc_6178 h_loc_2845
    h_loc_10438 h_loc_16365 h_loc_15645 h_loc_17601 h_loc_4521
  have h_loc_12669 : polynomial_extension_condition_11 := valuation_extension_estimate_2 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490
  have h_loc_12756 : polynomial_basis_condition := valuation_intermediate_field_reduction h_loc_12669 h_loc_8734
  have h_loc_4322 : galois_transitive_on_places_above := finite_set_valuation_condition_1 h_loc_4875 h_loc_2472 h_loc_5541 h_loc_12669 h_loc_3917 h_arg_13475
    h_arg_760 h_arg_11779 h_arg_5490
  have h_loc_21151 : valuation_subfield_of_inertia_fixed := intermediate_valuation_estimate h_loc_4322 h_loc_4875 h_loc_2472 h_loc_12669 h_loc_13570 h_arg_556
    h_arg_8579 h_arg_13475 h_arg_760 h_arg_11779 h_arg_5490 h_loc_13722
  exact
    { intermediate_field_polynomial_condition_holds_6 := h_arg_13475
      to_add_valuation_1 := h_arg_760
      field_algebra_condition := h_arg_11779
      field_algebra_condition_4 := h_arg_5490
      algebraic_extension_condition_3 := h_arg_6597
      field_extension_condition_31 := h_loc_13722
      algebraic_relation := h_loc_7393
      algebra_condition_12 := h_loc_15692
      field_algebra_condition_20 := h_loc_24249
      algebraic_field_condition_1 := h_loc_23898
      divisor_degree_1 := h_loc_25169
      continuous_polynomial_eq := h_loc_4521
      field_algebra_condition_10 := h_loc_17012
      field_algebra_condition_18 := h_arg_13708
      algebraic_extension_condition_1 := h_loc_23141
      chart_compatibility := h_loc_15645
      algebraic_extension_condition_2 := h_loc_7332
      rational_field_condition_5 := h_loc_10361
      rational_field_condition := h_loc_12928
      extension_algebra_condition_1 := h_loc_13570
      field_algebra_condition_21 := h_arg_8579
      finite_field_data_2 := h_arg_556
      field_finset_condition := h_loc_2191
      residue_independent_of_uniformizer := h_loc_2462
      field_algebra_condition_6 := h_loc_2225
      finite_field_subset_condition_1 := h_loc_23624
      polynomial_algebra_condition_2 := h_loc_13926
      dual_intermediate_field_bound := h_loc_509
      weak_approximation := h_loc_5541
      finite_field_condition_14 := h_loc_24155
      finite_coefficient_condition := h_loc_4875
      algebra_extension_condition_1 := h_loc_2472
      sum_place_terms_sub_one_le := h_loc_21864
      valuation_norm_eq_sum := h_loc_3917
      finite_set_condition_8 := h_loc_16436
      galois_condition_1 := h_loc_4322
      inertia := h_loc_21151
      algebra_compatibility_1 := h_loc_5530
      homogeneous_zero_of_linear_tests := h_loc_8946
      integer_condition_1 := h_loc_7184
      extension_condition_5 := h_loc_14111
      curve_function_field_tensor_square_is_domain := h_loc_5641
      genus_base_change := h_loc_15277
      intermediate_polynomial_condition_22 := h_loc_10438
      module_condition_3 := h_loc_6178
      derivation_extension := h_loc_2845
      intermediate_algebra_condition := h_loc_12669
      function_field_genus_eq := h_loc_12756
      field_extension_condition_11 := h_loc_16365
      coefficient_algebra_condition := h_loc_9657
      integer_intermediate_condition := h_loc_22973
      field_algebra_condition_23 := h_arg_177
      polynomial_algebra_condition_6 := h_arg_10939
      algebra_condition_2 := h_arg_773
      field_algebra_compatibility := h_loc_19228
      field_algebra_condition_16 := h_arg_12892
      finsupp_condition := h_arg_6100
      field_algebra_condition_13 := h_arg_736
      exists_genus_zero_generator := h_loc_23933
      algebra_condition_11 := h_loc_15117
      field_algebra_compatibility_2 := h_loc_22582
      algebraic_field_condition_2 := h_loc_22564
      integer_restriction := h_loc_3249 }

end w_arith.IntermediateFieldIndependence_2
