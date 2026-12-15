import P.SmoothCurveOfArithmeticDescent_M75335
import P.ValuationReductionOfLocalConditions_M80995
import P.EventualPrimeSumEstimate_M99107
import P.FiniteSpanBoundsOfBox_M27674
import P.ExistsPrimeLeOfDerivativeDetNotMem_M60952
import P.ContDiffClmApplyOfContDiff_M23538
import P.CoeffConstantOfNeZero_M78995
import P.SumMemPowBound_M23743
import P.ExistsWittCoefficientsOfSupportBound_M68562
import P.DegreeBoundOfPolynomialIdentity_M99871
import P.ExistsFiniteGeneratorsAffineImage_M62176
import P.EvAlgebraMapMul_M69597
import P.LocalValuationTransferOfBounds_M25772
import P.LocalFactorCongruence_M53036
import P.AlgebraicIndependentOfFieldTower_M66276
import P.ExistsBranchedFibersAndPullback_M32639
import P.SemilinearDegreeTransfer_M22863
import P.IntegralFrameRootEstimate_M79210
import P.NeighborhoodConditionProd_M28642
import P.EvalWeightedHomogeneousScale_M93903
import P.UniformFinrankBound_M16115
import P.ExistsBranchedFibersAndPullback_M55784
import P.ExistsCommonExceptionalInteger_M67111
import P.ContDiffClmApplyOfContDiff_M23961
import P.ExistsHomOfPeriodMap_M11361
import P.MemOfMemGeneratedSubring_M61025
import P.MarkedSubalgebraFamilyOfSpanCore_M76555
import P.ExistsMinimalPrimeSeparators_M68420
import P.CuspDerivationEstimate_M98949
import P.IdealCharacterOfGradedSpan_M21135
import P.ExistsSurjectiveResidueMap_M75754
import P.EvalEqQuadraticRemainder_M72152
import P.ValuationCriterionOfKobayashiChain_M38026
import P.LargeDegreePowerBounds_M39619
import P.TenVariableDegreeInduction_M43012
import P.FiniteSpanBoundsOfFieldIndex_M92912
import P.FiniteSpanBoundsOfHypotheses_M62843

namespace w_arith.UniformTestBounds

theorem smooth_curve_arithmetic_descent (h : ArithmeticDescentHypotheses) : SmoothCurve_1.sharp_mordell_reduction_1 :=
  have c0 : separates_subsets.ValuationPrerequisites := ⟨h⟩
  have c1 : separates_subsets.UniformBasisHypotheses := ⟨c0, separates_subsets.uniform_basis_bound_of_valuation c0⟩
  have c2 : separates_subsets.ZetaHypotheses := ⟨c1, separates_subsets.sharp_mordell_bounds_of_abs_value_and_growth c1⟩
  have curve_point_vanishing_of_fiber_hypotheses : separates_subsets.SubmoduleExponentHypotheses := ⟨c2, separates_subsets.exponential_condition_of_zeta c2⟩
  have integer_ring_criterion_of_saturation : separates_subsets.FiniteValuationHypotheses := ⟨curve_point_vanishing_of_fiber_hypotheses, separates_subsets.valuation_bound_of_submodule_exponents curve_point_vanishing_of_fiber_hypotheses⟩
  have curve_point_bound_of_auxiliary_bounds : separates_subsets.CompatibleValuationTuples := ⟨integer_ring_criterion_of_saturation, separates_subsets.valuation_tuple_of_finite_hypotheses integer_ring_criterion_of_saturation⟩
  have valuation_extension_of_approximation : separates_subsets.GeneralPositionHypotheses := ⟨curve_point_bound_of_auxiliary_bounds, separates_subsets.cartier_of_monomial_formula curve_point_bound_of_auxiliary_bounds⟩
  have polynomial_reduction_of_finite_count : separates_subsets.FiniteNumberFieldData := ⟨valuation_extension_of_approximation, separates_subsets.arithmetic_growth_of_general_position valuation_extension_of_approximation⟩
  have polynomial_criterion_of_valuation_bounds : separates_subsets.LogarithmicValuationHypotheses := ⟨polynomial_reduction_of_finite_count, separates_subsets.convex_chart_polynomial_theorem polynomial_reduction_of_finite_count⟩
  have polynomial_elimination_of_local_criteria : separates_subsets.ValuativeSpanBounds := ⟨polynomial_criterion_of_valuation_bounds, separates_subsets.valuation_bounds_of_extension polynomial_criterion_of_valuation_bounds⟩
  have rational_representation_exists : separates_subsets.PolynomialAbsoluteValueHypotheses := ⟨polynomial_elimination_of_local_criteria, separates_subsets.submodule_growth_of_graded_words polynomial_elimination_of_local_criteria⟩
  have polynomial_degree_hypothesis_holds : separates_subsets.ValuedFieldHypotheses := ⟨rational_representation_exists, separates_subsets.field_condition_of_polynomial_hypotheses rational_representation_exists⟩
  have hle_128 : separates_subsets.NumberFieldValuationConditions := ⟨polynomial_degree_hypothesis_holds, separates_subsets.number_field_valuation_of_valued_field polynomial_degree_hypothesis_holds⟩
  have h_loc_5799 : separates_subsets.ExtendedValuationHypotheses := ⟨hle_128, separates_subsets.valuation_result_of_number_field_conditions hle_128⟩
  have h_loc_23932 : separates_subsets.SubspaceDegreeHypotheses := ⟨h_loc_5799, separates_subsets.subspace_degree_of_extended_valuations h_loc_5799⟩
  have h_loc_16221 : separates_subsets.FiniteIntermediateFieldHypotheses := ⟨h_loc_23932, separates_subsets.separates_subsets_of_subspace_degree h_loc_23932⟩
  have h_loc_8892 : separates_subsets.ValuedPolynomialHypotheses := ⟨h_loc_16221, separates_subsets.polynomial_relation_of_finite_intermediate_fields h_loc_16221⟩
  have h_loc_8604 : separates_subsets.IntermediateFieldSpanBounds := ⟨h_loc_8892, separates_subsets.interfield_bound_of_valued_polynomial h_loc_8892⟩
  have h_loc_717 : separates_subsets.BoundedAbsoluteValueData := ⟨h_loc_8604, separates_subsets.finite_span_bounds_of_intermediate_field h_loc_8604⟩
  have h_loc_9214 : separates_subsets.ContinuousMeasureHypotheses := ⟨h_loc_717, separates_subsets.invariant_pair_of_bounded_absolute_value h_loc_717⟩
  have h_loc_21176 : separates_subsets.FieldValuationCompatibility := ⟨h_loc_9214, separates_subsets.valuation_bound_of_continuous_measure h_loc_9214⟩
  have h_loc_17239 : separates_subsets.HomogeneousSpanBounds := ⟨h_loc_21176, separates_subsets.valuation_compatibility_consequence h_loc_21176⟩
  have h0 : FiniteSpanBounds.ArithmeticSpanPrerequisites := ⟨h_loc_17239⟩
  have h1 : FiniteSpanBounds.SpanAbsoluteValueHypotheses := ⟨h0, FiniteSpanBounds.finite_span_bound_of_prerequisites h0⟩
  have h2 : FiniteSpanBounds.GradedSpanHypotheses := ⟨h1, FiniteSpanBounds.graded_coefficient_system_of_span_bounds h1⟩
  have h3 : FiniteSpanBounds.IntegralSchemeSpanHypotheses := ⟨h2, FiniteSpanBounds.ideal_character_of_graded_span h2⟩
  have h4 : FiniteSpanBounds.BombieriLangSpanBounds := ⟨h3, FiniteSpanBounds.extended_derivation_algebra_map h3⟩
  have h5 : FiniteSpanBounds.FiniteFieldIndexHypotheses := ⟨h4, FiniteSpanBounds.field_bound_of_bombieri_lang_span h4⟩
  have abv_100 : FiniteSpanBounds.SpanSystemHypotheses := ⟨h5, FiniteSpanBounds.finite_span_bounds_of_field_index h5⟩
  have h7 : FiniteSpanBounds.AnalyticSpanHypotheses := ⟨abv_100, FiniteSpanBounds.analytic_regularity_of_system abv_100⟩
  have h_loc_9582 : FiniteSpanBounds.SpanPlaceBounds := ⟨h7, FiniteSpanBounds.absolute_value_bound_of_analytic_span h7⟩
  have h_loc_102 : FiniteSpanBounds.SpanCountingHypotheses := ⟨h_loc_9582, FiniteSpanBounds.count_of_uniform_field_bound h_loc_9582⟩
  have hlo_156 : FiniteSpanBounds.SpanAbsoluteValueBounds := ⟨h_loc_102, FiniteSpanBounds.finite_span_bound_of_counting h_loc_102⟩
  have h_loc_5274 : FiniteSpanBounds.SpanPlaceHypotheses := ⟨hlo_156, FiniteSpanBounds.local_germ_data_of_span_bounds hlo_156⟩
  have h12 : FiniteSpanBounds.MatrixSpanBounds := ⟨h_loc_5274, FiniteSpanBounds.ideal_condition_of_span_places h_loc_5274⟩
  have h13 : FiniteSpanBounds.IndependentTripleSpanBounds := ⟨h12, FiniteSpanBounds.independent_triple_of_base_condition h12⟩
  have h_le_3817 : FiniteSpanBounds.EtaleSpanCharts := ⟨h13, FiniteSpanBounds.singular_etale_chart_of_triple_bounds h13⟩
  have h_lt_190 : FiniteSpanBounds.SpanBoxParametrization := ⟨h_le_3817, FiniteSpanBounds.valuation_reduction_of_local_conditions h_le_3817⟩
  have h_lt_382 : FiniteSpanBounds.FiniteSubmoduleSpanHypotheses := ⟨h_lt_190, FiniteSpanBounds.finite_span_bounds_of_box h_lt_190⟩
  have h_loc_7572 : FiniteSpanBounds.ValuativeSpanBounds := ⟨h_lt_382, FiniteSpanBounds.finite_span_bounds_of_hypotheses h_lt_382⟩
  have h_le_5742 : FiniteSpanBounds.PolynomialSpanHypotheses := ⟨h_loc_7572, FiniteSpanBounds.submodule_growth_of_graded_words h_loc_7572⟩
  have h_loc_4145 : FiniteSpanBounds.InvariantSpanFamily := ⟨h_le_5742, FiniteSpanBounds.number_field_integer_bound_1 h_le_5742⟩
  have h_le_6587 : FiniteSpanBounds.SpanCoreHypotheses := ⟨h_loc_4145, FiniteSpanBounds.polynomial_value_reconstruction_of_blocks h_loc_4145⟩
  have h21 : FiniteSpanBounds.MarkedSubalgebraSpanFamily := ⟨h_le_6587, FiniteSpanBounds.marked_subalgebra_family_of_span_core h_le_6587⟩
  have h_loc_5346 : FiniteSpanBounds.IntermediateFieldSpanHypotheses := ⟨h21, FiniteSpanBounds.finite_span_of_marked_family h21⟩
  have h23 : FiniteSpanBounds.IntegralSpanHypotheses := ⟨h_loc_5346, FiniteSpanBounds.span_bounds_of_intermediate_field_hypotheses h_loc_5346⟩
  have h_loc_19667 : FiniteSpanBounds.IntermediateFieldSpanBounds := ⟨h23, FiniteSpanBounds.finite_span_bounds_of_integral_span h23⟩
  have h_loc_10886 : FiniteSpanBounds.BoundedSpanHypotheses := ⟨h_loc_19667, FiniteSpanBounds.finite_span_bounds_of_intermediate_field h_loc_19667⟩
  have h_loc_12469 : FiniteSpanBounds.ArithmeticSpanBounds := ⟨h_loc_10886, FiniteSpanBounds.finite_span_bound_of_hypotheses h_loc_10886⟩
  have h_loc_8971 : FiniteSpanBounds.LogarithmicSpanHypotheses := ⟨h_loc_12469, FiniteSpanBounds.finite_span_bounds_of_arithmetic h_loc_12469⟩
  have h_loc_20446 : FiniteSpanBounds.RationalScaleHypotheses := ⟨h_loc_8971, FiniteSpanBounds.valuation_criterion_of_kobayashi_chain h_loc_8971⟩
  have h_loc_21370 : FiniteSpanBounds.FieldPointSpanHypotheses := ⟨h_loc_20446, FiniteSpanBounds.compatibility_of_local_conditions h_loc_20446⟩
  have h_le_6153 : FiniteSpanBounds.FiniteAbsoluteValueBounds := ⟨h_loc_21370, FiniteSpanBounds.finite_span_of_point_hypotheses h_loc_21370⟩
  have h31 : FiniteSpanBounds.IdealSpanHypotheses := ⟨h_le_6153, FiniteSpanBounds.directed_valuation_of_finite_bounds h_le_6153⟩
  have h32 : FiniteSpanBounds.PrimeResidueSpanHypotheses := ⟨h31, FiniteSpanBounds.binary_value_condition_of_preimage h31⟩
  have h_loc_14523 : FiniteSpanBounds.IndexedSpanHypotheses := ⟨h32, FiniteSpanBounds.finite_span_of_prime_residue h32⟩
  have neg_three_quarters_lt_im : FiniteSpanBounds.EffectiveSpanHypotheses := ⟨h_loc_14523, FiniteSpanBounds.archimedean_condition_of_pair_and_glue h_loc_14523⟩
  have h_le_2910 : FiniteSpanBounds.HomogeneousSpanBounds := ⟨neg_three_quarters_lt_im, FiniteSpanBounds.exists_specialization_of_algebraic_indep neg_three_quarters_lt_im⟩
  FiniteSpanBounds.local_valuation_transfer_of_bounds h_le_2910

end w_arith.UniformTestBounds
