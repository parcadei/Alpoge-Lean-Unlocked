module
public import P.PolynomialBoundOfDifferentialCondition_M72106
public import P.ErealMulLeftCancelPos_M80928
public import P.DedekindNormIdentity_M87985
public import P.NumberFieldDifferentialCondition_M67017
public import P.CoeAevalEvaluationCoordinate_M04852
public import P.AlgebraicIndependenceCriterion_M38666
public import P.AlgebraHomExtOfGenerators_M93846
public import P.AlgebraMapCompatibility_M53568
public import P.RealJacobianDetEqComplexNormSq_M76570
public import P.ThetaArithmeticHypothesisHolds_M57321
public import P.FieldAlgebraCriterion_M73206
public import P.NumberFieldDedekindHypothesisHolds_M19880
public import P.AevalHomogeneousScale_M94078
public import P.FunctionRelationIffPointwise_M57196
public import P.SymmAlgebraMap_M69801
public import P.PolynomialEvaluationMul_M40484
public import P.DedekindNumberFieldProperty_M29922
public import P.PeriodNeighborhoodMeasurableFiniteVolu_M51060
public import P.ComplexMulVecReIm_M21492
public import P.DedekindNumberFieldBound_M46183
public import P.EvaluationFieldEqBot_M91789
public import P.FiniteNumberFieldCriterion_M22262
public import P.FormallyEtaleDerivationExtension_M66320
public import P.DedekindNumberFieldCriterion_M63001
public import P.NormSqMulPosAndFinite_M56676
public import P.GlobalHeightConditionHolds_M41914
public import P.ExteriorProductBasisNeZero_M92683
public import P.ComplexMatrixCondition_M29262
public import P.MemThetaIdealIff_M82808
public import P.DerivationRankBoundHolds_M71383
public import P.PolynomialEvaluationMul_M15815
public import P.DifferentialCoverTransform_M66420
public import P.PolynomialEvaluationMul_M85177
public import P.DifferentiableThetaValue_M16334
public import P.ContinuousDifferentialTransfer_M11749
public import P.GramFormNeZeroOfAlgebraicIndependent_M32231
public import P.MeromorphicDifferentialEstimate_M15962
public import P.FormallyEtaleDerivationExtension_M36704
public import P.ExtendedMeasureBound_M48884
public import P.FunctionFieldModelCriterion_M12947
public import P.DedekindFieldConditionHolds_M29730
public import P.ThetaSeriesTermNormBound_M08770
public import P.MemThetaIdealIff_M84338
public import P.TsumToEnnrealNeTop_M67658
public import P.StableUnderBaseChangedEndomorphism_M99292
public import P.CardComplexEmbeddingsOverBase_M59853
public import P.DedekindLocalConditionHolds_M02187
public import P.HeightOnePrimeProperty_M95233
public import P.IntegralIntegerConditionHolds_M28082
public import P.ComplexFieldCondition_M40307
public import P.ExistsRingEquivOverCountable_M05314
public import P.NumberFieldPolynomialBoundHolds_M62793
public import P.ComplexArithmeticBound_M44003
public import P.ArithmeticPolynomialConditionHolds_M97498

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

theorem polynomial_estimate_3 : archimedean_contribution_of_constant_value :=
  dedekind_norm_identity period_neighborhood_measurable_finite_volume number_field_differential_condition_holds_2
    (dedekind_number_field_property_3 period_matrix_criterion derivation_rank_bound_holds)
    fourier_bound_affine_model_extension (dedekind_specialization_condition_holds dedekind_field_condition_holds_4)

theorem dedekind_specialization_hypothesis_holds : dedekind_specialization_hypothesis :=
  continuous_differential_transfer meromorphic_differential_estimate differential_polynomial_theorem

theorem differential_of_analytic_number_field
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → siegel_coefficient_evaluation_identity g M hM)
    (h_le_3236 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → positive_level_condition g M hM)
    (hIn : dedekind_field_condition_9) (h_le_1259 : theta_values_up_to_scalar) : number_field_differential_condition_17 :=
  measure_bound_of_number_field_estimates hNF h_le_3236 hIn h_le_1259 matrix_field_property
    matrix_field_property_1 complex_field_condition number_field_extension_theorem_1 number_field_polynomial_bound_holds_5
    complex_arithmetic_bound number_field_polynomial_theorem_3 period_neighborhood_measurable_finite_volume
    differential_height_condition_holds_1 polynomial_transformation_criterion_1
    complex_matrix_condition_22 fourier_bound_affine_model_extension
    (polynomial_bound_of_differential_conditions period_neighborhood_measurable_finite_volume number_field_differential_condition_holds_2
      period_matrix_criterion derivation_rank_bound_holds number_field_differential_condition
      number_field_differential_condition_19)
    evaluation_field_bound

theorem arithmetic_bound_of_lang_silverman
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → siegel_coefficient_evaluation_identity g M hM)
    (h_le_3236 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → positive_level_condition g M hM)
    (hIn : dedekind_field_condition_9) (h_le_1259 : theta_values_up_to_scalar) (hNB : local_height_bound_and_finite_support)
    (h_arg_7791 : dedekind_field_hypothesis_6) : number_field_differential_condition_1 :=
  number_field_differential_of_dedekind_1 (differential_of_analytic_number_field hNF h_le_3236 hIn h_le_1259)
    (dedekind_arithmetic_of_height_bound hNB h_arg_7791 number_field_real_estimate)

theorem number_field_of_analytic_bounds
    (h_le_3236 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → positive_level_condition g M hM)
    (hIn : dedekind_field_condition_9) (h_le_1259 : theta_values_up_to_scalar) : eventual_theta_polynomial_symmetry :=
  number_field_specialization_bound h_le_3236 hIn h_le_1259
    (dedekind_field_criterion_16 matrix_field_property matrix_field_property_1)
    complex_field_condition number_field_extension_theorem_1 number_field_polynomial_bound_holds_5 complex_arithmetic_bound
    differential_height_condition_holds_1 polynomial_transformation_criterion_1

theorem number_field_of_level_bounds
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → siegel_coefficient_evaluation_identity g M hM)
    (hIn : dedekind_field_condition_9) : integral_model_hypothesis :=
  dedekind_number_field_bound_7 (measure_field_extension_theorem number_field_polynomial_property_holds
    dedekind_specialization_hypothesis_holds) hNF hIn complex_arithmetic_bound arithmetic_polynomial_condition_holds_17

theorem arithmetic_reduction_of_bounds
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → siegel_coefficient_evaluation_identity g M hM)
    (h_le_3236 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → positive_level_condition g M hM)
    (hIn : dedekind_field_condition_9) (h_le_1259 : theta_values_up_to_scalar) (hNB : local_height_bound_and_finite_support)
    (h_arg_7791 : dedekind_field_hypothesis_6) (h_mem_2241 : local_height_change_by_place_order) : regular_model_constant_invariance :=
  dedekind_number_field_criterion_13 (number_field_of_level_bounds hNF hIn) hNB h_arg_7791 h_mem_2241
    (global_height_condition_holds_1 (number_field_of_analytic_bounds h_le_3236 hIn h_le_1259) number_field_polynomial_property_holds
      analytic_polynomial_theorem dedekind_specialization_hypothesis_holds matrix_field_property_1
      polynomial_estimate_3)
    field_algebra_criterion_3 number_field_model_theorem extended_measure_bound_1

theorem reduction_of_height_hypotheses
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → siegel_coefficient_evaluation_identity g M hM)
    (h_le_3236 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → positive_level_condition g M hM)
    (hIn : dedekind_field_condition_9) (h_le_1259 : theta_values_up_to_scalar) (hNB : local_height_bound_and_finite_support)
    (h_arg_7791 : dedekind_field_hypothesis_6) (h_mem_2241 : local_height_change_by_place_order) (h_le_8086 : dedekind_field_condition_94)
    (h_mem_1883 : dedekind_field_domain_condition) (derivation_mem_2 : theta_period_matrix_criterion) :
    dedekind_extension_condition_9 :=
  integral_of_galois_base_change h_le_8086 h_mem_1883 derivation_mem_2 (arithmetic_bound_of_lang_silverman hNF h_le_3236 hIn h_le_1259 hNB h_arg_7791)
    (arithmetic_reduction_of_bounds hNF h_le_3236 hIn h_le_1259 hNB h_arg_7791 h_mem_2241) (number_field_of_level_bounds hNF hIn)
    (dedekind_number_field_criterion_5 (number_field_of_analytic_bounds h_le_3236 hIn h_le_1259)
      number_field_polynomial_property_holds analytic_polynomial_theorem dedekind_specialization_hypothesis_holds
      matrix_field_property_1 polynomial_estimate_3)
    (finite_place_condition_holds_4 number_field_base_change_1
      (exists_scalar_mul_mem_range_of_galois_action algebraic_independence_criterion dedekind_arithmetic_hypothesis_holds)
      field_algebra_transport intermediate_field_algebra_property_1 theta_arithmetic_hypothesis_holds)
    number_field_dedekind_hypothesis_holds
    (finite_number_field_criterion dedekind_local_condition_holds
      height_one_prime_property_1 number_field_finite_family_1)
    integral_integer_condition_holds

theorem arithmetic_consequence_of_height_bounds
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → siegel_coefficient_evaluation_identity g M hM)
    (h_le_3236 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → positive_level_condition g M hM)
    (hIn : dedekind_field_condition_9) (h_le_1259 : theta_values_up_to_scalar) (hNB : local_height_bound_and_finite_support)
    (h_arg_7791 : dedekind_field_hypothesis_6) (h_mem_2241 : local_height_change_by_place_order) (h_le_8086 : dedekind_field_condition_94)
    (h_mem_1883 : dedekind_field_domain_condition) (derivation_mem_2 : theta_period_matrix_criterion) :
    dedekind_ring_condition_3 :=
  dedekind_condition_of_integrality_1 h_le_8086 h_mem_1883 derivation_mem_2 (arithmetic_reduction_of_bounds hNF h_le_3236 hIn h_le_1259 hNB h_arg_7791 h_mem_2241)
    number_field_base_change_1
    (finite_number_field_criterion dedekind_local_condition_holds
      height_one_prime_property_1 number_field_finite_family_1)
    integral_integer_condition_holds

end w_arith.AbelianHeights_1
