import P.ExistsUniformLevelForMultiples_M82442
import P.DedekindOfArithmeticPolynomial_M03195
import P.AuxiliaryPropertyHolds_M73841
import P.BaseChangeSmulCompatibility_M18769
import P.PolynomialSystemNumericalCriterion_M54862
import P.MemPeriodRelationIdealOfEvalEqZero_M03436
import P.PolynomialConditionsOfThreshold_M58987
import P.DedekindSpecializationHypothesisHolds_M98614
import P.ProductCoordinateBound_M66674
import P.AnalyticNumberFieldOfMeasureConditions_M97130
import P.AnalyticArithmeticReduction_M46089
import P.AnalyticFinitenessPrinciple_M79849
import P.DedekindValuationEstimate_M23095
import P.AnalyticFactorVanishes_M66089
import P.AnalyticFieldExtensionEstimate_M85535
import P.FiniteGroupAnalyticEstimate_M38539
import P.NumberFieldAnalyticEstimate_M39027
import P.MatrixFunctionBoundHolds_M63911
import P.MemThetaIdealIff_M90073
import P.LangSilvermanHeightReduction_M03824
import P.AnalyticNumberFieldProperty_M50897
import P.ContinuousMatrixSpec_M50149
import P.NumberFieldDimensionCondition_M53507
import P.DedekindNumberFieldProperty_M83773
import P.DedekindArithmeticProperty_M17875
import P.TensorProductMapInjective_M41460
import P.ContinuousExtensionCriterion_M23497
import P.AnalyticMeasureBound_M65982
import P.FiniteValuationNeOne_M44160
import P.PlaneInterpolationBound_M16194
import P.ArithmeticBoundOfEven_M76969
import P.ProjectiveTorusDependence_M09820
import P.ExistsAuxiliaryOfOrbitApproximation_M55780

namespace w_arith.AbelianHeights_1

open NumberFieldEmbeddings_1

theorem exists_level_for_all_multiples : positive_level_condition_on_multiples ∧
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → siegel_coefficient_evaluation_identity g M hM :=
  polynomial_of_arithmetic_measure NumberFieldEmbeddings_1.arithmetic_conditions_joint.1 continuous_integral_condition_holds
    NumberFieldEmbeddings_1.arithmetic_conditions_joint.2.1 CoordinateMap.exists_double_period_of_theta_data_equivalent CoordinateMap.exists_affine_theta_data_equivalence
    CoordinateMap.differentiability_holds CoordinateMap.linear_independence_condition_holds
    CoordinateMap.differential_polynomial_theorem_1 arithmetic_measure_bound
    polynomial_map_estimate

theorem dedekind_field_condition_holds_9 : dedekind_field_condition_9 :=
  dedekind_of_arithmetic_polynomial exists_uniform_level_for_multiples

theorem polynomial_arithmetic_condition_1 : homogeneous_equations_characterize_image_rays := fun g N hN h2 =>
  ⟨NumberFieldEmbeddings_1.polynomial_level_bound g N, by unfold NumberFieldEmbeddings_1.polynomial_level_bound; positivity,
    fun _ h _ _ => NumberFieldEmbeddings_1.exists_smul_theta_value h hN.ne' (even_iff_two_dvd.mpr h2)⟩

theorem analytic_number_field_condition_holds_2 : theta_values_up_to_scalar :=
  analytic_condition_of_polynomial_relation polynomial_arithmetic_condition_1

theorem matrix_field_criterion_2 : period_uniformization_condition :=
  symplectic_block_matrix_identity NumberFieldEmbeddings_1.geometric_differential_condition_holds
    geometric_differential_criterion
    (scheme_differential_property NumberFieldEmbeddings_1.geometric_differential_condition_holds)
    (scheme_differential_criterion (geometric_linear_independence
      (scheme_structure_theorem is_domain_complex_tensor_affine_sections
        (scheme_morphism_of_scheme_conditions is_domain_complex_tensor_affine_sections
          scheme_field_condition_3)
        (geometric_differential_continuity has_strict_fderiv_at_of_holomorphic_on_open
          scheme_matrix_field_criterion))))

theorem number_field_intermediate_field_estimate : dedekind_field_domain_condition :=
  number_field_intermediate_field_property matrix_differential_estimate_1 period_relation_ideal_prime
    dedekind_matrix_field_property matrix_field_criterion_2 NumberFieldEmbeddings_1.number_field_extension_criterion
    number_field_extension_theorem integral_integer_condition_holds

theorem number_field_intermediate_field_bound_1 : theta_period_matrix_criterion :=
  intermediate_field_scheme_criterion matrix_differential_estimate_1 dedekind_matrix_field_criterion
    matrix_field_criterion_2 NumberFieldEmbeddings_1.number_field_extension_criterion integral_integer_condition_holds

theorem number_field_height_one_bound : dedekind_field_condition_94 := NumberFieldEmbeddings_1.number_field_height_one_theorem

theorem dedekind_arithmetic_property_4 : local_height_contribution_lower_bounds :=
  height_one_local_comparison dedekind_field_condition_holds_9 continuous_matrix_spec number_field_polynomial_property_holds
    meromorphic_differential_estimate differential_polynomial_theorem
    continuous_differential_transfer measure_field_extension_theorem
    number_field_integrality_condition_holds_3 height_one_place_bound_3
    (valuation_extension_of_local_conditions intermediate_valuation_extension valuation_extension_condition_verified
      valuation_extension_condition_holds_20 valuation_extension_property_holds_4
      intermediate_field_valuation_condition_holds_7 valuation_intermediate_field_theorem
      valuation_tower_compatibility_1 valuation_transfer_condition_holds
      valuation_extension_condition_valid valuation_center_property valuation_subring_extension
      arithmetic_trace_condition_holds)
    number_field_ideal_estimate_holds number_field_algebra_property number_field_dedekind_estimate
    height_condition_dedekind number_field_polynomial_theorem_3 analytic_polynomial_theorem
    complex_matrix_identity

theorem lang_silverman_of_polynomial_bounds (h_loc_20694 : analytic_number_field_condition_3) (h_le_2504 : eventually_nonneg_local_height_condition) :
    local_height_bound_and_finite_support := by
  have h_loc_2886 := analytic_number_field_property matrix_function_bound_holds analytic_finiteness_principle
  have h_loc_13004 := number_field_analytic_estimate matrix_function_bound_holds h_loc_2886
  have h_loc_392 : arithmetic_analytic_condition := arithmetic_analytic_spec CoordinateMap.linear_independence_condition_holds
  have h_loc_10636 : algebraic_linear_relation_condition := analytic_number_field_of_measure_conditions CoordinateMap.linear_independence_condition_holds
    number_field_measure_condition_holds arithmetic_measure_bound
  have h_loc_3615 : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      positive_level_condition_1 g M hM := fun g =>
    ⟨2, two_pos, fun M hM hd => NumberFieldEmbeddings_1.arithmetic_bound_of_even hM (even_iff_two_dvd.mpr hd)⟩
  have h_loc_14094 := continuous_extension_criterion dedekind_specialization_hypothesis_holds h_loc_3615
    matrix_function_bound_holds h_loc_2886 h_loc_392 h_loc_13004
  exact lang_silverman_of_arithmetic_bounds
    (arithmetic_polynomial_of_place_conditions continuous_matrix_spec lang_silverman_height_reduction
      dedekind_valuation_estimate
      (analytic_matrix_bound_transfer continuous_matrix_spec matrix_function_bound_holds
        analytic_finiteness_principle h_loc_392 analytic_number_field_condition_holds_2 h_loc_10636 h_loc_20694 h_loc_14094
        analytic_number_field_property number_field_analytic_estimate number_field_measure_estimate
        analytic_measure_bound_3 analytic_field_extension_estimate
        analytic_family_bound_holds finite_group_analytic_estimate)
      dedekind_number_field_property_17 dedekind_arithmetic_property
      (fun g => number_field_dimension_condition (g := g))
      (fun g => AffineFunctionFieldModel.height_one_dimension_condition (g := g)))
    h_le_2504 (fun g => number_field_real_bound_2 (g := g))

theorem differential_condition_of_polynomial (h_loc_20694 : analytic_number_field_condition_3) (h_le_2504 : eventually_nonneg_local_height_condition)
    (h_arg_7791 : dedekind_field_hypothesis_6) : number_field_differential_condition_1 :=
  arithmetic_bound_of_lang_silverman exists_level_for_all_multiples.2 exists_level_for_all_multiples.1 dedekind_field_condition_holds_9
    analytic_number_field_condition_holds_2 (lang_silverman_of_polynomial_bounds h_loc_20694 h_le_2504) h_arg_7791

theorem dedekind_extension_of_height_one (h_loc_20694 : analytic_number_field_condition_3) (h_le_2504 : eventually_nonneg_local_height_condition)
    (h_arg_7791 : dedekind_field_hypothesis_6) (h_mem_2241 : local_height_change_by_place_order) : dedekind_extension_condition_9 :=
  reduction_of_height_hypotheses exists_level_for_all_multiples.2 exists_level_for_all_multiples.1 dedekind_field_condition_holds_9
    analytic_number_field_condition_holds_2 (lang_silverman_of_polynomial_bounds h_loc_20694 h_le_2504) h_arg_7791 h_mem_2241 number_field_height_one_bound
    number_field_intermediate_field_estimate number_field_intermediate_field_bound_1

theorem dedekind_ring_of_height_one (h_loc_20694 : analytic_number_field_condition_3) (h_le_2504 : eventually_nonneg_local_height_condition)
    (h_arg_7791 : dedekind_field_hypothesis_6) (h_mem_2241 : local_height_change_by_place_order) : dedekind_ring_condition_3 :=
  arithmetic_consequence_of_height_bounds exists_level_for_all_multiples.2 exists_level_for_all_multiples.1 dedekind_field_condition_holds_9
    analytic_number_field_condition_holds_2 (lang_silverman_of_polynomial_bounds h_loc_20694 h_le_2504) h_arg_7791 h_mem_2241 number_field_height_one_bound
    number_field_intermediate_field_estimate number_field_intermediate_field_bound_1

theorem exists_uniform_level_for_theta_multiples : finite_place_local_height_lower_bound := by
  intro g
  obtain ⟨M₀, h_loc_3537, h⟩ := arithmetic_field_reduction dedekind_field_condition_holds_9 continuous_matrix_spec
    number_field_polynomial_property_holds
    (continuous_differential_transfer meromorphic_differential_estimate
      differential_polynomial_theorem)
    measure_field_extension_theorem number_field_integrality_condition_holds_3 height_one_place_bound_3
    (valuation_extension_of_local_conditions intermediate_valuation_extension valuation_extension_condition_verified
      valuation_extension_condition_holds_20 valuation_extension_property_holds_4
      intermediate_field_valuation_condition_holds_7 valuation_intermediate_field_theorem
      valuation_tower_compatibility_1 valuation_transfer_condition_holds
      valuation_extension_condition_valid valuation_center_property valuation_subring_extension
      arithmetic_trace_condition_holds)
    number_field_ideal_estimate_holds number_field_algebra_property number_field_dedekind_estimate
    height_condition_dedekind number_field_polynomial_theorem_3 analytic_polynomial_theorem
    complex_matrix_identity g
  refine ⟨M₀, h_loc_3537, fun M hM hd => ?_⟩
  obtain ⟨N, b, N₁, hN, -, h_loc_22160, hloc⟩ := h M hM hd
  refine ⟨N, N₁, hN, h_loc_22160, fun τ hτ L _ _ i y hy hζ h_loc_20176 F _ _ ρ hρ hnorm m hm => ?_⟩
  obtain ⟨-, a, ha, hfin, -⟩ := hloc τ hτ L i y hy hζ h_loc_20176 F ρ hρ hnorm m hm
  exact ⟨a, ha, hfin⟩

theorem exists_uniform_divisibility_threshold : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    uniform_model_condition g M hM := fun g =>
  ⟨polynomial_dimension_bound g, polynomial_dimension_bound_pos g, fun M hM hd =>
    auxiliary_property_holds g M hM (polynomial_bound_of_dimension_dvd hM hd)⟩

theorem polynomial_condition_of_matrix_bounds (hD : theta_ratio_derivative_polynomial) (hT : period_function_algebra_trdeg_bound)
    (hG : period_coordinate_rank_of_nonvanishing) (blo_104 : period_locus_analytic_of_rank) (hK : period_locus_local_of_analytic)
    (hO : analytic_field_condition_of_local_period_loci) : analytic_number_field_condition_3 :=
  polynomial_of_arithmetic_analytic hD hT hG blo_104 hK hO matrix_function_bound_holds
    (analytic_number_field_of_measure_conditions CoordinateMap.linear_independence_condition_holds number_field_measure_condition_holds
      arithmetic_measure_bound)
    (arithmetic_analytic_spec CoordinateMap.linear_independence_condition_holds)

theorem number_field_differential_of_dedekind (hD : theta_ratio_derivative_polynomial) (hT : period_function_algebra_trdeg_bound)
    (hG : period_coordinate_rank_of_nonvanishing) (blo_104 : period_locus_analytic_of_rank) (hK : period_locus_local_of_analytic)
    (hO : analytic_field_condition_of_local_period_loci) (h_arg_7791 : dedekind_prime_condition_31)
    (h_arg_4676 : ideal_norm_condition_12) : number_field_differential_condition_1 :=
  differential_condition_of_polynomial (polynomial_condition_of_matrix_bounds hD hT hG blo_104 hK hO)
    (polynomial_conditions_of_threshold h_arg_7791 h_arg_4676 exists_uniform_level_for_theta_multiples exists_uniform_divisibility_threshold).2
    (polynomial_conditions_of_threshold h_arg_7791 h_arg_4676 exists_uniform_level_for_theta_multiples exists_uniform_divisibility_threshold).1

theorem dedekind_extension_of_arithmetic (hD : theta_ratio_derivative_polynomial) (hT : period_function_algebra_trdeg_bound)
    (hG : period_coordinate_rank_of_nonvanishing) (blo_104 : period_locus_analytic_of_rank) (hK : period_locus_local_of_analytic)
    (hO : analytic_field_condition_of_local_period_loci) (h_arg_7791 : dedekind_prime_condition_31)
    (h_arg_4676 : ideal_norm_condition_12) (hS : number_field_ideal_condition_13) : dedekind_extension_condition_9 :=
  dedekind_extension_of_height_one (polynomial_condition_of_matrix_bounds hD hT hG blo_104 hK hO)
    (polynomial_conditions_of_threshold h_arg_7791 h_arg_4676 exists_uniform_level_for_theta_multiples exists_uniform_divisibility_threshold).2
    (polynomial_conditions_of_threshold h_arg_7791 h_arg_4676 exists_uniform_level_for_theta_multiples exists_uniform_divisibility_threshold).1
    (hS base_change_smul_compatibility)

theorem dedekind_ring_of_arithmetic (hD : theta_ratio_derivative_polynomial) (hT : period_function_algebra_trdeg_bound)
    (hG : period_coordinate_rank_of_nonvanishing) (blo_104 : period_locus_analytic_of_rank) (hK : period_locus_local_of_analytic)
    (hO : analytic_field_condition_of_local_period_loci) (h_arg_7791 : dedekind_prime_condition_31)
    (h_arg_4676 : ideal_norm_condition_12) (hS : number_field_ideal_condition_13) : dedekind_ring_condition_3 :=
  dedekind_ring_of_height_one (polynomial_condition_of_matrix_bounds hD hT hG blo_104 hK hO)
    (polynomial_conditions_of_threshold h_arg_7791 h_arg_4676 exists_uniform_level_for_theta_multiples exists_uniform_divisibility_threshold).2
    (polynomial_conditions_of_threshold h_arg_7791 h_arg_4676 exists_uniform_level_for_theta_multiples exists_uniform_divisibility_threshold).1
    (hS base_change_smul_compatibility)

end w_arith.AbelianHeights_1
