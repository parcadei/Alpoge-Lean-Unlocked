import P.ArithmeticPolynomialConditionHolds_M71473
import P.ExistsSIntegerToValuationSubring_M63483
import P.CoreCriterion_M55419
import P.PolynomialJetSpecializationBound_M99727
import P.PowerGrowthLeOfGeneratorStep_M18412
import P.ExistsRationalShiftDiagonal_M34384
import P.RenameMemWeightedSubspace_M73299
import P.NumberFieldPolynomialIntegralMatrixWit_M74552
import P.TwiceAddTwoLePow_M39912
import P.AddTwoLeMajorant_M00759
import P.ExistsHomogeneousSubstitution_M63370
import P.CoefficientComplexityLeTwiceHeight_M54587
import P.IntegralPolynomialModelProperty_M81841
import P.EffectiveFormBoundMono_M61476
import P.PolynomialSizeSumLe_M37245
import P.NatAbsCoeffLeOfUnitTorusBound_M51844
import P.SuccPowFiveLeMajorant_M99238
import P.MapEvalNestedMvPolynomial_M88505
import P.ComponentPolynomialEvaluation_M74112
import P.ExistsGeometricBoundOfGenerators_M24880
import P.NormalizedGapBasisMono_M76762
import P.MapUnitAssignment_M86314
import P.MajorantIterateMono_M28392
import P.Sized_M66857
import P.GrowthDuality_M77097
import P.BombieriLangHeightConjectureHolds_M88644
import P.AbsoluteValueExtensionConditionHolds_M34354
import P.ScaledMinorFormula_M93299
import P.ExistsBoundedMatrixChain_M77909
import P.HeightLeLogOfPlaceBound_M88952
import P.BihomogeneousHeightBounds_M11716
import P.ArithmeticEliminationConditionHolds_M81913
import P.ExistsBoundedNestedRepresentation_M78758
import P.PowMulSuccLeExpCube_M65683
import P.NatDegreeIndexedPolynomial_M32701
import P.ExistsCommonNumberField_M65824
import P.PolynomialParameterBoundOfPowLe_M75601
import P.PolynomialAbsoluteValueConditionHolds_M11884
import P.ValuationMulLtOneOfMem_M19858
import P.MonicAndNatDegreePred_M55912
import P.OneLeFactorialValue_M29860
import P.EvalDerivativeCompAffine_M99352
import P.MonicAndNatDegreePred_M45215
import P.EvalAddEqSumHasseDerivatives_M62446
import P.ValuationSumBound_M30103
import P.OrderUnitMulPow_M25019
import P.IntermediateFieldConditionHolds_M56805
import P.IntermediateFieldPolynomialConditionHo_M30394
import P.MultivariatePolynomialComparison_M06292
import P.PolynomialIdentityHolds_M85256
import P.NumberFieldFiniteConditionHolds_M28399
import P.WittEvaluationSubmoduleLaws_M67324
import P.PolynomialAndValuationBounds_M85002
import P.NumberFieldExtensionProperty_M06693
import P.IntegralPolynomialExtensionLemma_M84654
import P.TwoLeDegreeExponentialBound_M55072
import P.FinitePlaceEvalBound_M49928
import P.NumberFieldPolynomialConditionHolds_M41303

namespace w_arith.RelativeForm_1
open w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.Variants_1 w_arith.Variants_1.PrimeFamilyCompatibility w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error

structure MatrixChoicePrinciples : Prop where
  choice : etale_solution_polynomial_height_condition
  model : siegel_generator_step_growth_transfer
  gate : etale_solution_uniform_height_condition
  witt_transform_of_linear_independent : trace_bound_reduction

structure CongruenceMinorBounds : Prop where
  congruence : witt_approximation_of_absolute_value_bounds
  differential_family_estimate_2 : arithmetic_absolute_value_bound
  absolute_value_extension_estimate : place_norm_bound_of_auxiliary_conditions
  minor : fiber_absolute_height_condition
  exists_finsupp_finite_place_exponents : fiber_sum_absolute_value_condition
  dedekind_number_field_data_1 : ramification_log_norm_sum_bound
  component_divisor : log_min_height_bound
  row : absolute_value_field_condition
  local_exponent_sum_sub_correction : fiber_sum_absolute_value_condition_1
  symbols : place_absolute_value_condition

structure TangentMatrixConditions : Prop where
  tangent : uniform_polynomial_condition
  analytic_at_orbit_coordinates : has_integral_solution
  next : effective_coset_condition_4
  zero : factorial_growth_transfer
  relation : arithmetic_polynomial_bound_24
  presentation_relation : bounded_polynomial_coordinates_and_derivatives
  height : generator_and_evaluation_height_bounds
  mono : s_integer_polynomial_condition
  step : relative_abc_fixed_degree_reduction
  exists_supported_symplectic_reduction : number_field_height_bound_condition
  absolute_value_extension_estimate : tower_bounds_for_polynomial_degree_and_size

theorem arithmetic_condition_of_trace_congruence (s : BihomogeneousComplexityBounds) (a : ℕ) : StableLiftFamily (hom_congruence_of_trace_nondegenerate a 7) (number_field_polynomial_size_condition_2 a) := by
  have up : ∀ i j, i < j → SiegelGeneratorStep a (hom_congruence_of_trace_nondegenerate a i) (hom_congruence_of_trace_nondegenerate a j) := fun _ _ h => siegel_generator_step_of_iterate_gap core_criterion_2 h
  have clear := local_taylor_congruence.polynomial_identity_holds_2 growth_duality
  have root := arithmetic_polynomial_bound_holds a _ _ (up 0 1 (by norm_num))
  exact effective_coset_estimate s arithmetic_polynomial_condition_holds_3 number_field_extension_property_4 (polynomial_height_condition_holds_3 number_field_independence_condition_holds)
    (IntegralVariants.arithmetic_comparison_principle_holds ideal_estimate_linear_independence) ExplicitInequalities_1.number_field_polynomial_condition_holds_20 ArithmeticReduction.number_field_finite_condition_holds core_criterion_2
    iterated_number_field_polynomial_condition IntegralMatrixEstimates.effective_coset_integral_matrix IntegralMatrixEstimates.number_field_polynomial_integral_matrix_witness IntegralMatrixEstimates.integral_polynomial_matrix_witness
    IntegralMatrixEstimates.integral_matrix_witness_for_polynomial_condition IntegralMatrixEstimates.integral_prime_matrix_witness IntegralMatrixEstimates.integral_matrix_witness IntegralMatrixEstimates.base_of_valuation_conditions
    integral_matrix_witness_computability
    (number_field_condition_of_siegel_step a _ _ (up 2 5 (by norm_num)) (arithmetic_coefficient_condition_of_bounds a _ _ (up 1 2 (by norm_num)) root))
    (arithmetic_polynomial_vanishing_holds (arithmetic_polynomial_integrality_holds arithmetic_bound_of_dedekind_valuations prime_finite_family_condition) a _ _ (up 3 6 (by norm_num))
      (polynomial_condition_of_siegel_step_1 a _ _ (up 1 3 (by norm_num)) root)
      (arithmetic_polynomial_bound_holds_3 a _ _ (up 2 3 (by norm_num)) (polynomial_condition_of_siegel_step_1 a _ _ (up 1 2 (by norm_num)) root))
      (arithmetic_polynomial_reduction_1 clear a _ _ (up 1 3 (by norm_num))
        (IntegralMatrixEstimates.integral_matrix_witness_number_field_polynomial a _ _ (up 0 1 (by norm_num))))
      (natural_parameter_bound clear MultivariatePolynomialCoefficients.elim a _ _ (up 0 3 (by norm_num))))

theorem matrix_choice_of_polynomial_elimination (f : BihomogeneousComplexityBounds) (s : MatrixChoicePrinciples) (a : ℕ) : arithmetic_polynomial_bound_3 a (hom_congruence_of_trace_nondegenerate a 8) :=
  s.gate number_field_extension_property_4 core_criterion_2 (s.choice (absolute_value_reduction_holds number_field_independence_condition_holds) (log_bound_of_ideal_estimate_1 ideal_estimate_linear_independence))
    (One.absolute_value_extension_condition_holds_1 SeparatingFormFamily.witt_evaluation_submodule_laws One.matrix_field_criterion_3 multivariate_condition_of_prime_field_data polynomial_substitution_of_auxiliary_bound multivariate_criterion_of_polynomial_lifting) a _ _
    (siegel_generator_step_of_iterate_gap (i := 7) core_criterion_2)
    (s.model bombieri_lang_height_conjecture_holds_1 core_criterion_2 a _ _ (siegel_generator_step_of_iterate_gap (i := 4) core_criterion_2)
      (stable_lift_of_trace_congruence (DifferentialMatrixModel.bihomogeneous_height_bounds core_criterion_2) a EffectiveHeightBounds.exponential_integrability_inequality.intermediate_field_condition_holds_4 ParametricPolynomialPresentation.intermediate_field_polynomial_condition_holds_10
        ParametricPolynomialPresentation.multivariate_polynomial_comparison_1 _ fun _ => le_rfl))
    (arithmetic_condition_of_trace_congruence f a _ fun _ => le_rfl)

open One PrimeFamilyCompatibility.bounded_directional_polynomial_tests in
theorem absolute_value_bound_of_places (s : CongruenceMinorBounds) : bounded_directional_polynomial_tests :=
  have split := polynomial_abs_value_bound_holds arithmetic_elimination_condition_holds charpoly_aeval_companion_of_prod_linear
  have roots := absolute_value_of_polynomial_bounds truncated_weight_sum absolute_polynomial_bound_1 affine_rescaling_root_and_coeff_bounds polynomial_absolute_value_bound_5 inverse_factorial_bound_mono absolute_polynomial_condition_holds polynomial_absolute_value_condition_holds
    univariate_abs_estimate polynomial_absolute_value_estimate_1 polynomial_absolute_value_bound_holds_1 charpoly_aeval_companion_of_prod_linear split coefficient_abs_bound
  have differential_family_estimate_2 := s.differential_family_estimate_2 polynomial_absolute_value_bound_holds split
  have absolute_value_extension_estimate := s.absolute_value_extension_estimate polynomial_absolute_value_bound_holds differential_family_estimate_2 roots.1 roots.2 (s.congruence charpoly_aeval_companion_of_prod_linear split coefficient_abs_bound)
  s.symbols polynomial_absolute_value_bound_holds (s.local_exponent_sum_sub_correction absolute_value_extension_estimate (s.minor differential_family_estimate_2) s.exists_finsupp_finite_place_exponents s.component_divisor (s.row absolute_value_extension_estimate s.dedekind_number_field_data_1))

theorem RelativeAt_1.mono {r n C E C' E' : ℕ} (h : RelativeAt_1 r n C E) (hC : C ≤ C') (hE : E ≤ E') :
    RelativeAt_1 r n C' E' := fun k F _ _ _ _ _ hr x h₀ h₁ => by
  have low := (LieFactorIsomorphism.discriminant_and_growth_bounds E' k).2.2.2.1 C E hE
  have high := (LieFactorIsomorphism.discriminant_and_growth_bounds E' k).2.1 C C' hC
  have := h k F hr x h₀ h₁
  unfold LieFactorIsomorphism.hom_congruence_of_trace_nondegenerate log_discriminant at low high
  linarith

theorem relative_at_bounds_and_relative_abc (f : BihomogeneousComplexityBounds) (g : MatrixChoicePrinciples) (y : CongruenceMinorBounds) (s : TangentMatrixConditions) :
    (∀ r n, RelativeAt_1 r n (polynomial_degree_bound_two_params r n) (polynomial_size_bound_of_degree_and_dimension r n)) ∧ relative_abc_condition :=
  have fibre := DifferentialMatrixModel.bihomogeneous_height_bounds core_criterion_2
  have main := s.exists_supported_symplectic_reduction number_field_extension_property_4 (s.next polynomial_relation_condition_1.mat_100)
    (fun d => s.zero d _ _ (siegel_generator_step_of_iterate_gap (i := 2) core_criterion_2) (property_of_integral_matrix_witness fibre d fibre.root 1) (polynomial_estimate_shift fibre d 0))
    s.height (s.step number_field_extension_property_4 core_criterion_2 s.tangent
      (fun d => s.relation s.analytic_at_orbit_coordinates d _ _ (siegel_generator_step_of_iterate_gap (i := 2) core_criterion_2) (property_of_integral_matrix_witness fibre d fibre.height 1)
        (polynomial_estimate_shift fibre d 0))
      s.presentation_relation s.height s.mono (absolute_value_bound_of_places y) (g.witt_transform_of_linear_independent number_field_extension_property_4 core_criterion_2 (matrix_choice_of_polynomial_elimination f g)))
  ⟨main, fun r n => (main r n).mono (s.absolute_value_extension_estimate core_criterion_2 r n).1 (s.absolute_value_extension_estimate core_criterion_2 r n).2⟩

end w_arith.RelativeForm_1
