import P.RelativeBoundsAndRelativeAbc_M92160
import P.PolynomialLogHeightBound_M33156
import P.PolynomialArithmeticConditionHolds_M31553
import P.IntermediateFieldConditionHolds_M56805
import P.ExistsIteratedGrowthBound_M58026
import P.PolynomialEliminationConditionHolds_M26822
import P.UniformBoundOfParameterBounds_M25120
import P.IsIntegralOfMemSubalgebra_M75655
import P.ExistsBoundedLocalIdealExpansion_M22613
import P.EffectiveFormBoundMono_M44083
import P.MapPowAndAevalOfMapMulRight_M99448
import P.IntegralPolynomialCoordinateCondition_M99353
import P.EffectiveFormBoundMono_M05848
import P.NumberFieldIntegralEstimate_M36350
import P.ExistsIntegralPolynomialRelation_M76214
import P.NumberFieldIntegralProperty_M34494
import P.ValuationCompatibilityHolds_M74125
import P.IntegralExtensionPrinciple_M51805
import P.IntegralValuationConditionHolds_M36050
import P.FiniteTypeFieldCondition_M09392
import P.MemOfIntegralFraction_M90050
import P.IsIntegralOfSubalgebraInclusion_M70224
import P.AevalMemIntermediateField_M37839
import P.ProjectiveHeightFormulaAndNonneg_M27166
import P.LogHeightEqSumOfUnitsOutside_M17116
import P.EvalTwoOptionEquivLeftEqAeval_M25757
import P.PropertyOfIntegralMatrixWitness_M40937
import P.MatrixMeasureMulLe_M22002
import P.HomogeneousRelationOrGradientHeightBou_M28860
import P.EffectiveFormBoundMono_M13147
import P.AbsoluteValueIntCastLe_M75503
import P.EffectiveFormBoundMono_M51017
import P.ExistsLocalFrameExpansion_M61840
import P.EffectiveFormBoundMono_M85148
import P.DeterminantRankOneEstimate_M17860
import P.HeightApproximationConditionHolds_M64442

namespace w_arith.FieldPointFunctor
open w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.Variants_1 w_arith.Variants_1.PrimeFamilyCompatibility w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error

structure TraceFieldCriteria : Prop where
  traces : arithmetic_degree_condition_6
  analytic_family_specialization_1 : exponential_arithmetic_degree_bound_1
  fields : number_field_integrality_condition_34
  next : polynomial_condition_of_siegel_step
  minimal_polynomial_condition : siegel_generator_lifting
  initial : etale_solution_of_renamed_equations
  step : faltings_coset_bound_of_polynomial_bounds
  minimal_polynomial_condition_11 : polynomial_evaluation_bound_3
  local_exponent_sum_sub_correction : field_point_polynomial_reduction
  witt_transform_of_linear_independent : number_field_polynomial_condition_140
  frames : number_field_valuation_comparison_2

structure IntegralMatrixFieldLaws : Prop where
  quot : polynomial_log_height_of_uniform_bounds
  gradient : polynomial_condition_of_monotone_bounds
  exists_quotient_derivation_of_etale : number_field_polynomial_descent
  field : log_height_number_field_polynomial_condition
  dual : log_height_number_field_polynomial_condition_1
  valuation_monomial_lt_comparison : uniform_growth_of_height_and_specialization

open RelativeForm_1 in
theorem arithmetic_polynomial_bound_of_large_index (a : ℕ) : RelativeForm_1.arithmetic_polynomial_bound_3 a (hom_congruence_of_trace_nondegenerate a 9) :=
  uniform_height_condition_holds number_field_extension_property_4 core_criterion_2 (polynomial_height_condition_holds_13 (absolute_value_reduction_holds number_field_independence_condition_holds) (log_bound_of_ideal_estimate_1 ideal_estimate_linear_independence))
    (One.absolute_value_extension_condition_holds_1 SeparatingFormFamily.witt_evaluation_submodule_laws One.matrix_field_criterion_3 multivariate_condition_of_prime_field_data polynomial_substitution_of_auxiliary_bound multivariate_criterion_of_polynomial_lifting) a _ _
    (siegel_generator_step_of_iterate_gap (i := 7) core_criterion_2)
    (number_field_evaluation_condition_holds bombieri_lang_height_conjecture_holds_1 core_criterion_2 a _ _ (siegel_generator_step_of_iterate_gap (i := 4) core_criterion_2)
      (stable_lift_of_trace_congruence (DifferentialMatrixModel.bihomogeneous_height_bounds core_criterion_2) a EffectiveHeightBounds.exponential_integrability_inequality.intermediate_field_condition_holds_4 ParametricPolynomialPresentation.intermediate_field_polynomial_condition_holds_10
        ParametricPolynomialPresentation.multivariate_polynomial_comparison_1 _ fun _ => le_rfl))
    (arithmetic_condition_of_trace_congruence
    ⟨arithmetic_polynomial_condition_1, growth_bound_lift, number_field_polynomial_condition_proof, number_field_polynomial_condition_11, siegel_prime_bound, ParameterFamilyControl.polynomial_height_condition_holds_12, arithmetic_polynomial_condition_holds_12,
      relative_form_arithmetic_polynomial_condition⟩ a _ fun _ => le_rfl)

theorem exists_positive_integer_of_no_common_zero : IntegralPolynomialCoordinates.homogeneous_mem_span_of_common_zeros :=
  IntegralPolynomialCoordinates.number_field_integrality_condition_holds_4 IntegralPolynomialCoordinates.algebraic_integrality IntegralPolynomialCoordinates.polynomial_size_majorant

theorem polynomial_condition_of_complement (t : TraceFieldCriteria) : dual_number_arithmetic_polynomial_condition :=
  have s := DifferentialMatrixModel.bihomogeneous_height_bounds core_criterion_2
  have rank := IntegralPolynomialCoordinates.arithmetic_integrality_condition_2 exists_positive_integer_of_no_common_zero
  t.frames number_field_extension_property_4 core_criterion_2 has_negligible_height.height_approximation_condition_holds s.height PrimeFamilyCompatibility.polynomial_relation_condition_1.polynomial_elimination_condition_holds_9 (t.local_exponent_sum_sub_correction weighted_order_bound.Moc_101.determinant_rank_one_estimate)
    t.witt_transform_of_linear_independent arithmetic_growth_condition_10 fun a =>
    have bounded_forms := number_field_integral_property a _ _ (siegel_generator_step_of_iterate_gap (i := 0) (j := 4) core_criterion_2)
    have power_growth_bound := (siegel_generator_step_of_iterate_gap (a := a) (i := 9) (j := 10) core_criterion_2).1
    t.minimal_polynomial_condition_11 number_field_extension_property_4 t.initial PrimeFamilyCompatibility.polynomial_relation_condition_1.multivariate_polynomial_condition_103 a (hom_congruence_of_trace_nondegenerate a 9) power_growth_bound
      (t.step number_field_extension_property_4 a _ power_growth_bound
        (t.fields number_field_extension_property_4 (IntegralPolynomialCoordinates.polynomial_core_property rank) (RelatedMatrixImages.IntegralPolynomialCoordinates.integral_polynomial_coordinate_condition rank)
          (t.traces (IntegralVariants.arithmetic_comparison_principle_holds ideal_estimate_linear_independence)) a _ _ (siegel_generator_step_of_iterate_gap (i := 4) core_criterion_2)
          (t.analytic_family_specialization_1 EffectiveHeightBounds.exponential_integrability_inequality.intermediate_field_condition_holds_4 a _ _ (siegel_generator_step_of_iterate_gap (i := 3) core_criterion_2) (property_of_integral_matrix_witness s a s.height 2)
            (polynomial_estimate_shift s a 1) (valuation_extension_bound_three s a) (property_of_integral_matrix_witness s a s.inverse 2)
            (s.factor a _ _ (siegel_generator_step_of_iterate_gap (i := 1) core_criterion_2) (property_of_integral_matrix_witness s a s.root 0) (property_of_integral_matrix_witness s a s.height 0)))
          (number_field_integral_estimate_2 (FieldExtensionData.absolute_value_valuation_condition_holds_1 FieldExtensionData.valuation_compatibility_holds_1 FieldExtensionData.integral_valuation_condition_holds FieldExtensionData.integral_extension_condition_iterate_jump
            FieldExtensionData.absolute_value_valuation_condition_holds_3) FieldExtensionData.valuation_compatibility_holds_1 FieldExtensionData.integral_extension_principle a _ _ (siegel_generator_step_of_iterate_gap (i := 1) core_criterion_2)
            (integral_element_condition_holds_1 IntegralPolynomialCoordinates.algebraic_integrality Pol_100.exists_monic_relation_with_degree_bounds_1 a _ _ (siegel_generator_step_of_iterate_gap (i := 0) core_criterion_2)))
          bounded_forms.1 bounded_forms.2)
        (arithmetic_polynomial_bound_of_large_index a) (t.next EffectiveForm_1.polynomial_relation_condition_1.mat_100 a _ _ (siegel_generator_step_of_iterate_gap (i := 0) core_criterion_2)))
      (t.minimal_polynomial_condition a _ _ (siegel_generator_step_of_iterate_gap (i := 2) core_criterion_2) (property_of_integral_matrix_witness s a s.root 1) (polynomial_estimate_shift s a 0))

theorem matrix_field_condition_of_frames (t : IntegralMatrixFieldLaws) (frames : dual_number_arithmetic_polynomial_condition) : abstract_bound_condition :=
  have s := DifferentialMatrixModel.bihomogeneous_height_bounds core_criterion_2
  ⟨ExplicitInequalities_1.polynomial_arithmetic_condition_holds FieldExtensionData.finite_type_field_condition FieldExtensionData.integral_extension_principle _
      (t.dual number_field_extension_property_4 core_criterion_2 AffineRatioCover.arithmetic_degree_estimate_1 AffineRatioCover.projective_height_formula_and_nonneg integral_matrix_polynomial_witness s.kernel
        s.parameters number_field_polynomial_bound_107 number_field_quotient_bound t.field t.quot frames),
    t.exists_quotient_derivation_of_etale number_field_extension_property_4 core_criterion_2 integral_matrix_field_witness t.quot t.gradient
      (number_field_polynomial_condition_57 exists_positive_integer_of_no_common_zero) frames, t.valuation_monomial_lt_comparison number_field_extension_property_4 t.quot frames⟩

end w_arith.FieldPointFunctor
