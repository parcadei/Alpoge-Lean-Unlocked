module
public import P.MatrixCriterionOfPolynomialRelations_M16864
public import P.MultivariatePolynomialCondition_M84517
public import P.DerivationBidegree_M22103
public import P.PolynomialDegreeConditionHolds_M83496
public import P.DifferentiableAtThetaValue_M89768
public import P.EventuallyExistsNonzeroPeriodFrame_M98361
public import P.PolynomialElimination_M37705
public import P.PolynomialFactorConditionHolds_M15187
public import P.MatrixGroupConditionHolds_M48801
public import P.PolynomialDegreeConditionHolds_M23091
public import P.PolynomialDegreeConditionHolds_M44076
public import P.ComplexMatrixProperty_M89219
public import P.NumberFieldMeasureProperty_M06357
public import P.NotIndependentOfMemRationalSubalgebra_M55440
public import P.ComplexMatrixConditionHolds_M15070
public import P.RealMatrixCondition_M11308
public import P.MatrixDifferentialProperty_M07088
public import P.MatrixDifferentiationConditionHolds_M23634
public import P.FiniteMatrixRelationConditionHolds_M85905

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

theorem polynomial_consequence_of_relations
    (h_arg_7395 : theta_nonvanishing_of_differentiability) (h_arg_5904 : affine_theta_exponential_factor_criterion)
    (h_arg_14290 : symplectic_congruence_of_affine_theta_descent) (h_arg_13486 : theta_equivalence_extension_criterion)
    (h_arg_14101 : symplectic_witness_of_theta_inverse) (h_arg_4025 : theta_equivalence_of_symplectic_criteria)
    (h_arg_2383 : polynomial_transfer_condition_1) (h_arg_1316 : local_theta_representatives_of_period_criteria)
    (h_arg_229 : congruence_action_of_differentiability) (h_arg_9164 : polynomial_scaling_condition_1)
    (h_arg_4801 : polynomial_dependence_of_dimension_bound) (hBD : polynomial_relation_condition_28) (h_le_6850 : model_measure_condition)
    (h_loc_2340 : level_two_theta_cone_by_homogeneous_equations) (h_arg_4149 : exists_double_period_translation_1) (h_arg_6093 : multivariate_polynomial_condition_2)
    (h_le_3177 : uniformization_differentiability_condition) (h_arg_14186 : smooth_extension_condition)
    (h_arg_2105 : differential_continuity_hypothesis_3) (h_arg_9759 : arithmetic_measure_condition_2)
    (h_arg_1328 : polynomial_atlas_condition_10) :
    polynomial_condition_over_number_field_1 := by
  have h_loc_25124 : period_frame_polynomial_span_condition := finite_set_bound_of_polynomial_bound (h_arg_4801 hBD)
  have hχ : mv_polynomial_degree_condition_4 := polynomial_degree_condition_holds_4
  have h_loc_18529 : mv_polynomial_relation_condition_1 := polynomial_relation_holds_1
  have h_loc_19782 : period_frame_nonvanishing_at_multiples := polynomial_transfer_estimate matrix_group_condition_holds
    (polynomial_degree_condition_holds_9 matrix_group_condition_holds polynomial_degree_condition_holds
      complex_matrix_property_1) polynomial_factor_condition_holds_1 polynomial_elimination
    eventually_exists_nonzero_period_frame
  have hprime : number_field_measure_condition := number_field_measure_property matrix_function_bound_holds
  have h_loc_11411 : uniform_model_arithmetic_height_condition := number_field_measure_bound_1 matrix_function_bound_holds
    real_matrix_condition_1 h_arg_14186 h_le_6850
  have h_loc_16160 : finite_matrix_condition_6 := finite_matrix_relation_condition_holds h_arg_4149 h_le_3177
  have finite_group_eq : exists_compatible_nonzero_theta_chart := h_arg_7395 h_le_3177
  have h_loc_3372 : polynomial_descent_condition := h_arg_5904 matrix_differential_property h_le_3177 h_arg_4149
    real_matrix_condition_1 matrix_differentiation_condition_holds
  have hJ2 : exists_congruent_symplectic_siegel_action := h_arg_14290 real_matrix_condition_1 h_le_3177 h_loc_3372
  have double_block_equiv_1 : theta_equivalence_of_scaled_period_data_1 := h_arg_13486 h_arg_2105 h_le_3177 h_loc_2340
  have hN2 : multivariate_polynomial_condition_10 := h_arg_14101 complex_matrix_condition_holds double_block_equiv_1 h_arg_6093 h_arg_4149 hJ2
  have h_loc_19963 : theta_data_equivalence_of_period_relation := h_arg_4025 hN2 matrix_group_generation_condition_holds finite_group_eq
  have hU : ∀ g : ℕ, genus_polynomial_condition g := polynomial_level_condition_holds finite_fourier_identity
  obtain ⟨hdesc, h_arg_6268⟩ := uniform_matrix_bound_of_local_bounds polynomial_elimination_criterion_2
    polynomial_relation_lemma polynomial_relation_condition_holds_7 polynomial_level_condition_holds
    uniform_level_condition_holds level_polynomial_bound
    (fun g M => bounded_polynomial_condition_holds (g := g) (M := M)) level_polynomial_condition_holds
    finite_fourier_identity (fun g M => polynomial_level_condition_holds_1 (g := g) (M := M))
    polynomial_family_hypothesis_holds matrix_bound_of_level_pos level_polynomial_criterion
  have hconj : positive_level_condition_on_multiples := by
    intro g
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · exact ⟨1, one_pos, fun M hM _ => chart_polynomial_condition_holds M hM⟩
    obtain ⟨M₁, hM₁, h₁⟩ := h_arg_9164 h_loc_25124 hχ theta_polynomial_condition_holds h_le_3177 h_loc_19963
      complex_arithmetic_bound g
    refine ⟨2 * M₁, by positivity, fun M hM hdvd => ?_⟩
    have h_loc_17252 : 2 ∣ M := Dvd.dvd.trans ⟨M₁, rfl⟩ hdvd
    have h2 : 2 ≤ M := Nat.le_of_dvd hM h_loc_17252
    exact polynomial_factor_condition_holds polynomial_support_condition_holds_1 hprime h_loc_11411
      polynomial_presentation_estimate polynomial_coefficient_condition_holds_9 g M hM hg h2 h_loc_17252
      (h₁ M hM (Dvd.dvd.trans ⟨2, by ring⟩ hdvd)
        (polynomial_system_lemma complex_polynomial_criterion g M hM (hdesc g M)
          (h_arg_6268 g M hM)))
  have h_loc_1501 : matrix_group_condition_2 := h_arg_229 h_loc_16160 h_le_3177
  have h_loc_16585 : matrix_group_condition := matrix_group_of_complex_linear h_loc_1501
    (complex_linear_of_matrix_group
      (complex_matrix_property_2 complex_matrix_condition_holds_2 matrix_group_relation))
  have h_loc_4502 : scaled_frame_eq_of_paired_theta_eval_eq := h_arg_2383 hN2 matrix_group_generation_condition_holds finite_group_eq
    h_le_3177 h_loc_16160 (matrix_group_of_joint_conditions h_loc_1501 h_loc_16585)
  have h_loc_16701 : paired_theta_evaluation_approximation := continuous_matrix_property_1
    continuous_matrix_property
    (matrix_continuity_of_differentiability continuous_matrix_property
      matrix_group_generation_condition_holds h_le_3177)
    (h_arg_1316 hN2 h_loc_16160 matrix_continuity_criterion finite_group_eq)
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
  have hN := number_field_extension_condition_holds_4 h_loc_21516 h_loc_4241
    (number_field_extension_of_algebraic_extension intermediate_field_finset_property)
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
