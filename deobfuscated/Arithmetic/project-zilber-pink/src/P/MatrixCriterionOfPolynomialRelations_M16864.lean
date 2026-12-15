module
public import P.UniformMatrixBoundOfLocalBounds_M79573
public import P.PolynomialRelationOfMatrixConditions_M47655
public import P.ComplementaryMinorMatrixIdentity_M49614
public import P.MatrixGroupOfJointConditions_M33725
public import P.MatrixGroupOfComplexLinear_M62792
public import P.AevalScaledAlgebraMapOfHomogeneous_M04985
public import P.EvalAevalEqEvalComp_M34007
public import P.PolynomialMeasureComparisonOfCondition_M37390
public import P.MemLocusOfRegularity_M53281
public import P.ContinuousPolynomialEval_M11712
public import P.PolynomialSystemLemma_M21570
public import P.MultivariatePolynomialRelation_M68547
public import P.PolynomialFactorConditionHolds_M55709
public import P.UniformLevelOfDegreeBound_M94729
public import P.ComplexFieldCondition_M40307
public import P.NumberFieldPolynomialBoundHolds_M62793
public import P.ComplexArithmeticBound_M44003
public import P.ArithmeticPolynomialConditionHolds_M97498
public import P.ThetaLevelOfPositiveLevel_M91631
public import P.ExistsRingEquivOverCountable_M05314
public import P.ComplexPolynomialCriterion_M29969
public import P.ThetaPolynomialConditionHolds_M22916
public import P.PolynomialSupportConditionHolds_M55188
public import P.PolynomialCoefficientConditionHolds_M61529
public import P.ChartPolynomialConditionHolds_M24351
public import P.MatrixGroupGenerationConditionHolds_M26959
public import P.PolynomialEliminationCriterion_M42051
public import P.PolynomialRelationLemma_M70946
public import P.PolynomialRelationConditionHolds_M70666
public import P.PolynomialLevelConditionHolds_M92777
public import P.UniformLevelConditionHolds_M84461
public import P.LevelPolynomialBound_M99121
public import P.BoundedPolynomialConditionHolds_M81992
public import P.ThetaSeriesTermNormBound_M82752
public import P.FiniteFourierIdentity_M25033
public import P.PolynomialLevelConditionHolds_M07038
public import P.PolynomialFamilyHypothesisHolds_M14298
public import P.MatrixBoundOfLevelPos_M17200
public import P.LevelPolynomialCriterion_M57876
public import P.FrobeniusSubstitutionBound_M32478
public import P.NumberFieldIntermediateProperty_M72312
public import P.AevalHomogeneousScale_M78172
public import P.IntermediateFieldFinsetProperty_M70580
public import P.NumberFieldExtensionConditionHolds_M15241
public import P.AnalyticSubfieldResult_M11858
public import P.NumberFieldSubextensionConditionHolds_M13459
public import P.NumberFieldExtensionConditionHolds_M28247
public import P.IntermediateFieldConditionHolds_M00548
public import P.IntermediateFieldLevelOfPositiveLevel_M76845
public import P.HasSumFiniteProduct_M30460
public import P.MatrixLevelProperty_M79117
public import P.PolynomialConditionOfPos_M95086
public import P.SumCoeffEqSumSuperset_M76007
public import P.ContinuousPolynomialApproximationHolds_M56908
public import P.RatCastMatrixMul_M93556
public import P.ExistsNonzeroSiegelFactor_M91956
public import P.ComplexMatrixConditionHolds_M06508
public import P.MatrixGroupRelation_M46552
public import P.SmallRangeSpecialization_M22235
public import P.ContinuousMatrixProperty_M24783
public import P.ContinuousMatrixProperty_M79246
public import P.MatrixContinuityOfDifferentiability_M39646
public import P.ThetaPeriodShift_M51598
public import P.ThetaPhaseTransformation_M28815
public import P.PairedLocusSubsetZeroLocus_M10847
public import P.DeformationZero_M98859
public import P.FiniteMatrixConditionHolds_M70109
public import P.ExistsResultantBezoutCoeffs_M80062
public import P.FiniteCoordinateFiber_M92367
public import P.ContDiffChartPair_M16280
public import P.IntegralPolynomialEstimate_M81055
public import P.PolynomialMeasureBoundHolds_M22001
public import P.ExistsPolynomialVanishingOnNormalizedL_M68552
public import P.ContDiffChartPair_M42663
public import P.LinearCoordinateEqSum_M44820
public import P.ContinuousPolynomialEval_M47798
public import P.ContinuousPolynomialEval_M38892
public import P.ExistsBoundedCounterexampleCondition_M48881
public import P.EventuallySiegelAlongLine_M66108
public import P.IntegralPolynomialSystem_M43758
public import P.MapAevalInt_M41714
public import P.ScaledWedgeOfRatioDifferentials_M55787
public import P.NumberFieldDegreeConditionHolds_M70047
public import P.ExistsBasisOfDifferentials_M37199
public import P.FiniteSupportConditionHolds_M31647
public import P.EqZeroOfAeEvalEqZero_M20021
public import P.SmoothPresentationOfPeriodEval_M90299
public import P.SmoothMultiplierParameterNeZero_M51604
public import P.ExistsBoundedIntegerLift_M34830
public import P.MatrixFunctionBoundHolds_M63911
public import P.AnalyticFinitenessPrinciple_M79849
public import P.PolynomialPresentationEstimate_M80428
public import P.ExistsPrimitivePolynomialPresentation_M72393
public import P.PolynomialElimination_M37705

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

theorem matrix_criterion_of_polynomial_relations
    (h_loc_25124 : period_frame_polynomial_span_condition) (hχ : mv_polynomial_degree_condition_4)
    (h_loc_19782 : period_frame_nonvanishing_at_multiples) (h_loc_18529 : mv_polynomial_relation_condition_1)
    (hprime : number_field_measure_condition) (h_loc_11411 : uniform_model_arithmetic_height_condition)
    (wed_100 : theta_coordinates_ne_zero) (h_le_3177 : uniformization_differentiability_condition) (hInj : theta_equiv_implies_scaled_period_shift)
    (h_arg_3662 : differential_continuity_condition_8) (h_arg_9299 : differential_continuity_condition_23) (h_le_8207 : exists_differentiable_theta_data_lift)
    (h_loc_3734 : theta_lift_period_increment_constant) (h_loc_19655 : affine_of_constant_period_increments) (blo_104 : differential_approximation)
    (h_arg_11854 : exists_compatible_nonzero_theta_value) (h_arg_9759 : arithmetic_measure_condition_2)
    (h_arg_1328 : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → period_frame_monic_theta_relation g M) :
    polynomial_condition_over_number_field_1 := by
  have hU : ∀ g : ℕ, genus_polynomial_condition g := polynomial_level_condition_holds finite_fourier_identity
  obtain ⟨hdesc, h_arg_6268⟩ := uniform_matrix_bound_of_local_bounds polynomial_elimination_criterion_2
    polynomial_relation_lemma polynomial_relation_condition_holds_7 polynomial_level_condition_holds
    uniform_level_condition_holds level_polynomial_bound
    (fun g M => bounded_polynomial_condition_holds (g := g) (M := M)) level_polynomial_condition_holds
    finite_fourier_identity (fun g M => polynomial_level_condition_holds_1 (g := g) (M := M))
    polynomial_family_hypothesis_holds matrix_bound_of_level_pos level_polynomial_criterion
  have h_loc_19963 : theta_data_equivalence_of_period_relation := polynomial_relation_of_matrix_conditions h_arg_3662 h_arg_9299 h_le_8207 h_loc_3734 h_loc_19655
    hInj blo_104 matrix_group_generation_condition_holds h_arg_11854
  have hconj : positive_level_condition_on_multiples := polynomial_degree_of_finite_data complex_polynomial_criterion hdesc
    h_arg_6268 polynomial_system_lemma multivariate_polynomial_relation_7 h_loc_25124 hχ theta_polynomial_condition_holds
    wed_100 h_loc_19963 complex_arithmetic_bound polynomial_factor_condition_holds polynomial_support_condition_holds_1
    hprime h_loc_11411 polynomial_presentation_estimate polynomial_coefficient_condition_holds_9 chart_polynomial_condition_holds
  have h_loc_1501 : matrix_group_condition_2 := matrix_group_of_injective_nonzero hInj wed_100
  have h_loc_16585 : matrix_group_condition := matrix_group_of_complex_linear h_loc_1501
    (complex_linear_of_matrix_group
      (complex_matrix_property_2 complex_matrix_condition_holds_2 matrix_group_relation))
  have h_loc_4502 : scaled_frame_eq_of_paired_theta_eval_eq := matrix_group_of_stability h_arg_3662 h_arg_9299 h_le_8207 h_loc_3734
    h_loc_19655 hInj blo_104 matrix_group_generation_condition_holds h_arg_11854 wed_100
    (matrix_group_of_joint_conditions h_loc_1501 h_loc_16585)
  have h_loc_16701 : paired_theta_evaluation_approximation := continuous_matrix_property_1
    continuous_matrix_property
    (matrix_continuity_of_differentiability continuous_matrix_property
      matrix_group_generation_condition_holds h_le_3177)
    (continuous_matrix_condition_8 h_arg_3662 h_arg_9299 h_le_8207 h_loc_3734 h_loc_19655 hInj blo_104
      matrix_continuity_criterion h_arg_11854)
  have h_loc_19989 : continuous_polynomial_family :=
    finite_continuity_of_matrix_conditions h_loc_4502 polynomial_elimination h_loc_25124 h_loc_16701
  have h_loc_9896 : exists_theta_separating_polynomial_data := theta_polynomial_criterion_2 hχ
    differential_prime_property (polynomial_vanishing_of_elimination h_loc_18529 h_loc_19782 polynomial_elimination)
    (finite_matrix_condition_holds h_loc_25124 hχ h_loc_16701)
    (polynomial_measure_of_haar_evaluation polynomial_normalization_property
      integral_resultant_condition measure_regularity_condition_holds polynomial_measure_condition_holds_2
      integral_polynomial_estimate
      (polynomial_measure_comparison_of_conditions polynomial_measure_condition_holds
        (polynomial_measure_of_closed_locus polynomial_measure_bound_holds
          exists_polynomial_vanishing_on_normalized_locus))
      jacobian_polynomial_condition differentiable_polynomial_condition)
  have h_loc_21516 : exists_bihomogeneous_derivation_rank_relation := combine_polynomial_field_conditions
    number_field_intermediate_property continuous_polynomial_approximation_holds h_arg_1328 h_loc_4502 h_loc_19989 h_loc_9896
    (continuous_polynomial_result
      (continuous_polynomial_condition_of_eval analytic_resultant_condition))
    integral_polynomial_identity differential_prime_property number_field_extension_condition_holds_12
    matrix_function_bound_holds integral_polynomial_system hχ
    (fun g M => polynomial_condition_of_matrix_uniqueness (level_polynomial_condition_holds_1 (g := g) (M := M))
      (matrix_level_property g M) (hU g))
  have h_loc_4241 : ∀ (g M : ℕ) (hM : 0 < M), intermediate_field_level_condition g M hM := fun g M hM =>
    intermediate_field_level_of_positive_level g M hM
      (positive_level_polynomial_of_bounds g M hM (level_polynomial_condition_holds_1 (g := g) (M := M))
        (matrix_level_property g M) (hU g) (polynomial_condition_of_pos g M hM))
  have hN := number_field_extension_condition_holds_4 h_loc_21516 h_loc_4241 (number_field_extension_of_algebraic_extension intermediate_field_finset_property)
    (number_field_extension_condition_holds_8 (analytic_subfield_result matrix_function_bound_holds analytic_finiteness_principle)
      number_field_subextension_condition_holds_3 matrix_function_bound_holds)
    (arithmetic_bound_of_polynomial_hypothesis h_loc_11411) h_arg_9759 number_field_extension_condition_holds_12 intermediate_field_condition_holds_8
    complex_field_condition number_field_extension_theorem_1 h_loc_19782 hχ complex_arithmetic_bound
  have hB := arithmetic_bound_of_polynomial_conditions degree_bound_of_arithmetic_polynomial_bound scaled_wedge_of_ratio_differentials
    number_field_degree_condition_holds_3 differential_polynomial_condition_holds_2 finite_support_condition_holds_1
    eq_zero_of_ae_eval_eq_zero twisted_period_evaluation_aeval twisted_eval_ae_eq_theta_derivative_ratio hχ
    (number_field_polynomial_condition_holds_7 h_arg_1328)
  exact theta_property_of_divisible_levels uniform_level_of_degree_bound complex_field_condition
    number_field_polynomial_bound_holds_5 complex_arithmetic_bound arithmetic_polynomial_condition_holds_17
    theta_level_of_positive_level number_field_extension_theorem_1 hconj hN hB

end w_arith.AbelianHeights_1

