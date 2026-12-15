module
public import P.ExistsCommonMatrixLevel_M71760
public import P.PolynomialDifferentiabilityCondition_M59331
public import P.ArithmeticBoundOfAnalyticEstimates_M51008
public import P.PolynomialArithmeticConstraint_M38771
public import P.LevelCharacteristicCondition_M45737
public import P.MatrixFunctionBoundHolds_M63911
public import P.AnalyticFinitenessPrinciple_M79849
public import P.ExistsRingEquivOverCountable_M92944
public import P.RatCastMatrixMul_M94488
public import P.ExistsInvariantPolynomialInStableIdeal_M36261
public import P.ExistsLocalizationCoprimeFraction_M27672
public import P.ExistsComplexAutomorphismAeval_M52679
public import P.DifferentialMatrixResult_M48213
public import P.NatCastMatrixMulApply_M91283
public import P.IntegralLiftOfUnitFactorial_M49259
public import P.IntegralUnitPowerDescent_M76630
public import P.MatrixDifferentiationConditionHolds_M23634
public import P.ArithmeticPolynomialCondition_M09718
public import P.PolynomialPresentationEstimate_M80428
public import P.AbsIntCastLeSq_M29483
public import P.DifferentialCoverTransform_M21660
public import P.NumberFieldMeasureProperty_M27823
public import P.DifferentialIntegralityPropertyHolds_M13012
public import P.IntegerMatrixBound_M91067
public import P.DifferentialIntegralConditionHolds_M75147
public import P.ExistsPowEqOneOfSiegelFixedPoint_M89654
public import P.MatrixGroupPropertyHolds_M31184
public import P.AbsBilinearLeOfQuadraticLe_M46268
public import P.MatrixDifferentiability_M46302
public import P.ExistsHomogeneousExtension_M67474
public import P.MatrixDifferentialProperty_M07088
public import P.RealMatrixCondition_M11308
public import P.MemThetaIdealIff_M32631
public import P.DifferentialMatrixEstimate_M11487
public import P.NumberFieldMeasureProperty_M06357
public import P.MatrixDifferentiabilityProperty_M94092
public import P.ThetaDifferentiability_M45200
public import P.ComplexMatrixConditionHolds_M15070
public import P.EvalSmulOfHomogeneousTernary_M82283
public import P.NumberFieldMeasureCondition_M28214
public import P.NotIndependentOfMemRationalSubalgebra_M55440
public import P.SiegelChartOfLocalAnalyticData_M06323
public import P.MemThetaIdealIff_M75340

@[expose] public section

namespace w_arith.AbelianHeights_1

open Matrix MvPolynomial

theorem polynomial_action_of_group_conditions
    (h_arg_2998 : differential_integral_condition) (hMul : differential_integrality_property_2) (filtered_interpolant : integral_estimate_condition)
    (h_arg_7087 : derivative_integral_condition_1) (h_loc_22129 : integral_differential_hypothesis)
    (h_arg_3595 : differential_integral_compatibility) (hQP : differential_continuity_condition_9) (hB : differential_continuity_condition_8)
    (h_arg_9741 : continuous_derivative_condition_8) (h_arg_2148 : differential_regularity_of_compatibility) (h_arg_6323 : smooth_extension_condition_2)
    (h_loc_19655 : affine_of_constant_period_increments) (h_arg_10506 : differential_rank_condition)
    (h_arg_983 : matrix_derivative_condition_2) (h_loc_19796 : differentiable_theta_value_2)
    (h_arg_2205 : exists_quadratic_exponential_representation) (h_arg_8987 : differentiability_condition_30)
    (h_arg_13325 : matrix_differential_condition) (h_loc_8050 : exists_siegel_point_with_sign_stabilizer) (h_ne_79 : siegel_action_one_identity)
    (h_arg_7245 : differential_polynomial_condition_13) (h_loc_25007 : theta_coordinates_ne_zero) (hInj : theta_equiv_implies_scaled_period_shift)
    (h_loc_392 : differentiable_family_condition_5) (h_loc_4235 : differentiable_family_condition_2) (h_loc_2340 : differential_comparison_condition_3)
    (h_arg_12723 : continuous_extension_condition_4) (h_arg_3518 : polynomial_differentiability_condition_1)
    (h_arg_10505 : polynomial_derivative_bound_8) : exists_level_differential_rank_and_integrality := by
  have hE := h_arg_9741 h_loc_4235 h_loc_25007 h_loc_2340
  have h_le_8207 := h_arg_2148 hInj h_loc_392 h_loc_25007
  have h_loc_3734 := h_arg_6323 hQP hInj
  have blo_104 := h_arg_10506 hQP h_loc_25007 (h_arg_983 h_loc_19796 h_loc_25007 hInj hQP h_arg_2205)
  have hS := h_arg_13325 h_arg_12723 (h_arg_8987 h_loc_25007)
  have h_loc_9444 := h_arg_3595 h_loc_22129
  intro g hg
  obtain ⟨M₁, hM₁, hsep⟩ := exists_matrix_level_multiple hB hE h_le_8207 h_loc_3734 h_loc_19655 hInj blo_104 hS g
  obtain ⟨M₂, hM₂, hcong⟩ :=
    matrix_generation_estimate hB hE h_le_8207 h_loc_3734 h_loc_19655 hInj blo_104 h_arg_2998 hMul h_ne_79 h_loc_8050 g
  obtain ⟨M₃, h_loc_4806, h4, h_exists_69⟩ := h_arg_10505 g hg
  refine ⟨M₁ * M₂ * M₃, by positivity, dvd_mul_of_dvd_right h4 (M₁ * M₂),
    fun M hM height_ratio_le => ⟨?_, ?_, ?_⟩⟩
  · exact hsep M hM (dvd_trans ⟨M₂ * M₃, by ring⟩ height_ratio_le)
  · exact matrix_bound_of_congruence g M hMul filtered_interpolant h_arg_7087
      (hcong M hM (dvd_trans ⟨M₁ * M₃, by ring⟩ height_ratio_le))
  · have : NeZero M := ⟨hM.ne'⟩
    have h3 : M₃ ∣ M := dvd_trans ⟨M₁ * M₂, by ring⟩ height_ratio_le
    refine ⟨?_, fun s hs => h_arg_3518 _ (box_bound_ideal g M) _ (h_loc_9444 g M) (h_exists_69 M hM h3 s hs)⟩
    choose u hu hnot using h_arg_7245 g M (dvd_trans h4 h3)
    refine ⟨u, fun v j => hu v j, fun hmem => ?_⟩
    obtain ⟨v, -, wed_100⟩ := (h_loc_9444 g M).prod_mem_iff.mp hmem
    exact hnot v wed_100

theorem differential_integral_of_polynomial_conditions (h_loc_25007 : theta_coordinates_ne_zero) (hInj : theta_equiv_implies_scaled_period_shift)
    (h_loc_392 : differentiable_family_condition_5) (h_loc_4235 : differentiable_family_condition_2) (h_loc_2340 : differential_comparison_condition_3)
    (h_arg_2148 : differential_regularity_of_compatibility) (h_arg_12723 : continuous_extension_condition_4)
    (h_arg_3518 : polynomial_differentiability_condition_1) (h_arg_10505 : polynomial_derivative_bound_8) : exists_level_differential_rank_and_integrality :=
  polynomial_action_of_group_conditions differential_integral_condition_holds differential_integrality_property_holds
    exists_pow_eq_one_of_siegel_fixed_point derivative_integral_condition_holds matrix_differentiability_result
    integral_differentiability real_matrix_condition_1 complex_matrix_condition_holds
    continuous_derivative_condition_holds_1 h_arg_2148 matrix_differentiability_property differential_matrix_estimate
    matrix_derivative_property matrix_differentiability matrix_differential_property
    matrix_differentiation_condition_holds theta_differentiability_1 differential_matrix_result
    matrix_group_property_holds integer_matrix_bound finite_index_property_7 h_loc_25007 hInj h_loc_392 h_loc_4235
    h_loc_2340 h_arg_12723 h_arg_3518 h_arg_10505

theorem prime_property_1 : integral_differential_bound :=
  integral_differentiability matrix_differentiability_result

theorem integral_ideal_property : integral_differential_criterion_1 :=
  integral_differential_criterion_2 integral_integer_criterion

theorem even_level_polynomial_bound (h_loc_392 : smooth_extension_condition) (h_loc_17475 : model_measure_condition)
    (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) : finite_rank_measure_condition_1 g M hM :=
  arithmetic_bound_of_analytic_estimates matrix_function_bound_holds analytic_finiteness_principle
    number_field_measure_property number_field_measure_bound_1 real_matrix_condition_1 h_loc_392
    h_loc_17475 map_is_prime_of_is_prime_under_embedding polynomial_presentation_estimate number_field_measure_property_3
    number_field_measure_property_1 g M hM h2

theorem even_level_coefficient_bound (h_loc_392 : smooth_extension_condition) (h_loc_17475 : model_measure_condition)
    (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) : uniform_degree_condition_1 g M hM :=
  measure_bound_of_analytic_estimates matrix_function_bound_holds analytic_finiteness_principle
    number_field_measure_property number_field_measure_bound_1 real_matrix_condition_1 h_loc_392
    h_loc_17475 map_is_prime_of_is_prime_under_embedding polynomial_presentation_estimate number_field_measure_property_3
    number_field_measure_property_1 number_field_measure_bound_3 number_field_measure_condition_holds_1
    g M hM h2

theorem polynomial_elimination_of_local_conditions
    (h_arg_4026 : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → positive_level_condition g M hM)
    (h_arg_13569 : local_polynomial_arithmetic_condition) (h_loc_25007 : theta_coordinates_ne_zero) (hInj : theta_equiv_implies_scaled_period_shift)
    (h_loc_392 : differentiable_family_condition_5) (h_loc_4235 : differentiable_family_condition_2) (h_loc_2340 : differential_comparison_condition_3)
    (h_arg_2148 : differential_regularity_of_compatibility) (h_arg_12723 : continuous_extension_condition_4) :
    arithmetic_measure_condition_2 :=
  number_field_coefficient_property_1 (arithmetic_polynomial_condition_83 (theta_differentiability_1 h_loc_25007))
    h_arg_4026
    (fun g => exists_matrix_level_multiple complex_matrix_condition_holds
      (continuous_derivative_condition_holds_1 h_loc_4235 h_loc_25007 h_loc_2340) (h_arg_2148 hInj h_loc_392 h_loc_25007)
      (matrix_differentiability_property real_matrix_condition_1 hInj) differential_matrix_estimate hInj
      (matrix_derivative_property real_matrix_condition_1 h_loc_25007
        (matrix_differentiability matrix_differential_property h_loc_25007 hInj
          real_matrix_condition_1 matrix_differentiation_condition_holds))
      (differential_matrix_result h_arg_12723 (theta_differentiability_1 h_loc_25007)) g)
    h_arg_13569 (number_field_ideal_descent number_field_fixed_point_criterion)

theorem analytic_number_field_of_measure_conditions (h_loc_392 : smooth_extension_condition) (h_loc_17475 : model_measure_condition)
    (h_arg_12846 : arithmetic_measure_condition_2) : algebraic_linear_relation_condition :=
  arithmetic_bound_of_analytic_estimates_1 matrix_function_bound_holds analytic_finiteness_principle
    number_field_measure_property number_field_measure_bound_1 real_matrix_condition_1 h_loc_392
    h_loc_17475 map_is_prime_of_is_prime_under_embedding polynomial_presentation_estimate number_field_measure_property_3
    number_field_measure_property_1 number_field_measure_condition_2 h_arg_12846

theorem number_field_polynomial_of_level_bounds
    (h : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      level_characteristic_condition g M hM ∧ level_period_condition g M hM) : analytic_number_field_condition_3 :=
  number_field_analytic_condition_3 h

end w_arith.AbelianHeights_1
