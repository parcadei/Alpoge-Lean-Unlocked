import P.EmbeddingWeightHypotheses_M35156
import P.PolynomialAtlasHypotheses_M09571
import P.PairedCoreHypotheses_M59751
import P.PairedCoreHypotheses_M10066
import P.PairedCoreHypotheses_M58493
import P.CommutingSpanInvolutionBound_M45567
import P.ExistsAlgEquivOfFixedValues_M93760
import P.EventuallyMapNeZero_M51856
import P.ExistsUniformValuationBoundOfIsAlgebra_M37443
import P.PolynomialExpressionBoundMapOfMonomial_M06319
import P.MemOfCoordinateExtension_M00794
import P.ExistsIntegralCommutatorExpansion_M49511

set_option autoImplicit false
namespace is_admissible_matrix.holds_for_admissible_forms
open SiegelGeometry SiegelGeometry.holds_for_admissible_forms
theorem analytic_compatibility_and_height_bounds (r : ObservableFiltrationHypotheses) (e : Ext) : coordinate_lift_compatibility ∧ analytic_derivative_condition_12 ∧ number_field_polynomial_height_condition_6 :=
  have differentiable_analytic_map : analytic_derivative_criterion := r.differentiable_analytic_map
  have multivariate_polynomial_condition_20 : analytic_differential_condition_12 := r.multivariate_polynomial_condition_20
  have analytic_differentiability_14 : coordinate_lift_compatibility := r.analytic_differentiability_14 e.complex_real_data e.matrix_vector_submodule
  have finite_analytic_condition_1 : special_linear_derivative_condition := r.finite_analytic_condition_1
  have analytic_differentiability_13 : siegel_domain_cover_and_ideal_condition := r.analytic_differentiability_13 e.hL2 e.group_field_condition e.continuous_group_condition e.analytic_matrix_condition_20 e.module_condition_1 e.analyticity e.adm_100 e.intermediate_field_matrix_2 finite_analytic_condition_1 multivariate_polynomial_condition_20 analytic_differentiability_14
  have polynomial_derivative_condition_2 : continuous_differential_condition := r.polynomial_derivative_condition_2
  have analytic_derivative_condition_47 : rational_coefficient_differential_condition := r.analytic_derivative_condition_47 e.analyticity e.analytic_polynomial_condition_51
  have analytic_derivative_condition_11 : theta_valuation_condition := r.analytic_derivative_condition_11 e.coordinate_polynomial_condition_10
  have matrix_differential_condition_7 : analytic_differentiation_hypothesis := r.matrix_differential_condition_7 e.analyticity e.coordinate_polynomial_condition_10 analytic_derivative_condition_47 analytic_derivative_condition_11
  have analytic_differential_relation_2 : analytic_extension_condition_21 := r.analytic_differential_relation_2 e.finite_index_condition_14 e.multivariate_polynomial_condition_85 e.finite_analytic_condition_5 e.box_dimension_divisibility e.dimension_eq e.dimension_eq_1 e.polynomial_data_16 polynomial_derivative_condition_2 matrix_differential_condition_7
  have finite_analytic_family_1 : differential_family_condition_1 := r.finite_analytic_family_1
  have differential_compat : analytic_derivative_condition_77 := r.differential_compat e.polynomial_differential_condition_4 e.finite_analytic_condition_5 e.dimension_eq_1
  have matrix_differential_condition_16 : analytic_zero_locus_closedness := analytic_continuation_condition_holds_3 e.adm_100 e.lie_103 differentiable_analytic_map multivariate_polynomial_condition_20 analytic_differentiability_14 analytic_differentiability_13 analytic_differential_relation_2 finite_analytic_family_1 differential_compat
  have analytic_continuity_12 : analytic_continuity_condition_3 := r.analytic_continuity_12 e.dedekind_valuation e.double_le_scaled_pow
  have continuous_matrix_action : analytic_continuity_condition_56 := r.continuous_matrix_action e.complex_real_data e.residue_submodule_spec_1 e.analytic_matrix_condition_20 analytic_continuity_12
  have analytic_differential_compatibility : analytic_differential_condition_19 := r.analytic_differential_compatibility e.binary_map_property_2 e.hJ2 e.analyticity
  have analytic_differential_condition_20 : analytic_differential_condition_52 := r.analytic_differential_condition_20 e.hJ1 e.hJ2 e.complex_real_data e.ring_differential_condition
  have analytic_regular_condition_2 : number_field_prime_condition_58 := r.analytic_regular_condition_2 e.continuous_group_condition analytic_differential_condition_20
  have analytic_derivative_compatibility : analytic_family_condition_8 := r.analytic_derivative_compatibility e.matrix_vector_submodule finite_analytic_condition_1 analytic_differentiability_14 analytic_differential_compatibility analytic_regular_condition_2 analytic_differential_relation_2
  have differentiability_condition_29 : lifted_coordinate_det_and_transformation := r.differentiability_condition_29 e.integral_polynomial_condition_33 e.analytic_matrix_condition_8 e.coordinate_independence e.family_independence_1
  have analytic_condition_9 : analytic_differentiability_hypothesis_1 := r.analytic_condition_9 e.hL2 e.group_field_condition e.continuous_group_condition e.analyticity e.analytic_family_independence_2 e.matrix_vector_submodule e.adm_100 analytic_differentiability_14 differentiability_condition_29
  have h_loc_2687 : invariant_form_derivative_condition := analytic_polynomial_differentiation e.analyticity e.analytic_family_independence_2 e.lie_103
  have analytic_differential_condition_95 : analytic_growth_condition_19 := r.analytic_differential_condition_95 e.lie_103 finite_analytic_family_1
  have h_loc_17326 : analytic_derivative_condition_12 := analytic_derivative_condition_43 e.analytic_number_field_condition e.matrix_vector_submodule e.adm_100 e.analytic_family_independence analytic_differentiability_14 analytic_differentiability_13 analytic_derivative_compatibility differentiability_condition_29 analytic_condition_9 h_loc_2687 analytic_differential_condition_95 differential_compat
  have polynomial_identity_3 : analytic_continuation_condition := r.polynomial_identity_3
  have analytic_polynomial_condition_94 : arithmetic_valuation_hypothesis_3 := r.analytic_polynomial_condition_94 e.dedekind_valuation e.hJ1 e.complex_real_data e.differential_compatibility_5
  have hHT : weighted_degree_sequence_condition := r.hHT e.complex_real_data
  have coordinate_polynomial_condition_9 : analytic_polynomial_criterion_8 := r.coordinate_polynomial_condition_9 analytic_polynomial_condition_94 hHT e.polynomial_extension
  have analytic_polynomial_condition_121 : intermediate_field_span_condition_1 := r.analytic_polynomial_condition_121 e.analytic_differential analytic_polynomial_condition_94 hHT e.finite_differential_1 coordinate_polynomial_condition_9
  have analytic_polynomial_relation_6 : analytic_evaluation_condition_6 := r.analytic_polynomial_relation_6 e.hJ1 e.complex_real_data e.analytic_map_continuity_3 e.complex_derivative_eq e.polynomial_condition_2
  have analytic_continuity_23 : continuity_bound_condition := r.analytic_continuity_23
  have continuous_parameter_dependence : analytic_continuation_condition_29 := r.continuous_parameter_dependence e.hL2 e.group_field_condition e.continuous_group_condition e.analyticity analytic_differential_condition_20 analytic_continuity_12 analytic_continuity_23
  have matrix_polynomial_condition_4 : mv_polynomial_relation_condition := r.matrix_polynomial_condition_4 analytic_polynomial_condition_94 hHT
  have analytic_continuity_21 : differential_and_entire_of_lift := r.analytic_continuity_21 e.residue_submodule_spec_1
  have analytic_condition_12 : rel_101 := r.analytic_condition_12 e.dedekind_valuation e.double_le_scaled_pow e.complex_real_data e.norm_continuity e.polynomial_extension analytic_continuity_21
  have analytic_polynomial_condition_89 : place_averaging_of_connected_invariant_open := r.analytic_polynomial_condition_89 hHT matrix_polynomial_condition_4 analytic_condition_12
  have matrix_submodule_condition_23 : valuation_bound_apply_pair := r.matrix_submodule_condition_23
  have submodule_group_condition_4 : polynomial_comparison_conclusion := r.submodule_group_condition_4
  have matrix_polynomial_condition_8 : polynomial_comparison_hypothesis_1 := r.matrix_polynomial_condition_8 e.hJ1 analytic_differential_condition_20
  have analytic_differentiability : analytic_derivative_hypothesis_1 := r.analytic_differentiability e.analytic_continuity_24 e.residue_submodule_spec_1 e.hK2 analytic_derivative_condition_47
  have analytic_differentiability_3 : rational_coefficient_bound := r.analytic_differentiability_3 e.dedekind_valuation
  have polynomial_coordinate_condition : equivariant_tensor_projection := r.polynomial_coordinate_condition analytic_polynomial_condition_94 hHT analytic_condition_12
  have polynomial_relation_condition_91 : fixed_tensor_mod_stable_subspace := r.polynomial_relation_condition_91 e.dedekind_valuation e.hJ1 e.complex_real_data e.differential_compatibility_5 analytic_differentiability analytic_differentiability_3 analytic_continuity_21 polynomial_coordinate_condition
  have torsion_points : TorsionPoints_1 := r.torsion_points
  have hD0 : padic_field_derivation := r.hD0 torsion_points analytic_polynomial_condition_89 submodule_group_condition_4 matrix_polynomial_condition_8 polynomial_relation_condition_91
  have multivariate_polynomial_relation_5 : difference_span_invariance := r.multivariate_polynomial_relation_5 analytic_continuity_21 analytic_polynomial_condition_121
  have polynomial_condition_6 : singleton_height_bound_iff := r.polynomial_condition_6 analytic_polynomial_condition_89 matrix_submodule_condition_23 submodule_group_condition_4 matrix_polynomial_condition_8 polynomial_relation_condition_91 hD0 multivariate_polynomial_relation_5
  have matrix_differential_condition_2 : abs_re_weight_of_im_growth := r.matrix_differential_condition_2 e.ring_differential_condition
  have polynomial_compatibility : invariant_linear_form_sq_le_pairing := r.polynomial_compatibility e.hJ1 analytic_polynomial_condition_121 polynomial_coordinate_condition
  have multivariate_polynomial_condition_84 : continuous_action_condition := r.multivariate_polynomial_condition_84 e.dedekind_valuation e.hJ1 e.complex_real_data analytic_differential_condition_20 analytic_differentiability matrix_differential_condition_2 analytic_continuity_21 analytic_polynomial_condition_121 polynomial_compatibility
  have polynomial_compatibility_6 : polynomial_differentiation_condition_1 := r.polynomial_compatibility_6 analytic_polynomial_condition_89 analytic_polynomial_condition_121 matrix_submodule_condition_23 matrix_polynomial_condition_8 multivariate_polynomial_condition_84
  have entry_polynomial_compatibility : analytic_polynomial_condition_37 := r.entry_polynomial_compatibility torsion_points
  have finite_index_condition_56 : height_bound_condition_3 := r.finite_index_condition_56 torsion_points entry_polynomial_compatibility
  have intermediate_field_valuation_5 : number_field_valuation_criterion := r.intermediate_field_valuation_5 e.scalar_field_condition e.group_field_condition torsion_points finite_index_condition_56
  have h_loc_11161 : theta_level_analytic_continuity_condition := polynomial_analytic_continuity e.hL2 e.group_module_condition_3 e.scalar_field_condition e.group_field_condition e.continuous_group_condition e.analytic_matrix_condition_20 e.analytic_matrix_condition_3 e.analytic_continuity_19 e.analyticity e.finite_type_condition_10 e.polynomial_condition_2 analytic_polynomial_condition_121 analytic_polynomial_relation_6 continuous_parameter_dependence polynomial_condition_6 polynomial_compatibility_6 intermediate_field_valuation_5
  have continuous_analytic_extension : valuation_extension_hypothesis_5 := r.continuous_analytic_extension e.hL2 e.polynomial_continuity_10 e.group_module_condition_3 e.common_zeros_bound e.group_field_condition e.continuous_group_condition
  have analytic_continuity_bound_6 : subgroup_condition_on_adjugate_det_image := r.analytic_continuity_bound_6 e.dedekind_valuation e.lie_103 e.residue_submodule_spec_1 matrix_differential_condition_7
  have continuous_evaluation : upper_half_plane_of_theta_level := r.continuous_evaluation e.period_coordinates_2 e.trace_nondegenerate e.group_field_condition
  have continuous_composition : padic_subfield_on_span_of_upper_half_plane := r.continuous_composition e.dedekind_valuation e.double_le_scaled_pow e.scalar_field_condition
  have analytic_differentiability_6 : tagged_matrix_inverse_separation_condition := r.analytic_differentiability_6 e.coefficient_norm_4 e.trace_nondegenerate
  have continuous_restriction : commutant_and_common_kernel_condition := r.continuous_restriction e.period_coordinates_2 e.trace_nondegenerate
  have continuous_analytic_family_1 : continuous_extension_condition_15 := r.continuous_analytic_family_1 e.scalar_field_condition e.analytic_matrix_condition_20 e.analytic_continuity_19 analytic_differentiability_6 continuous_restriction
  have measure_continuity_1 : polynomial_filtration_condition_2 := r.measure_continuity_1 e.scalar_field_condition e.group_field_condition e.analytic_matrix_condition_20 e.analytic_matrix_condition_3 continuous_analytic_family_1
  have h_loc_24862 : number_field_polynomial_height_condition_6 := polynomial_relation_condition_holds_4 e.dedekind_valuation e.box_dimension_divisibility e.admissible_form_matrix_condition e.submodule_independence e.adjoint_neg_eigenvalue polynomial_identity_3 polynomial_derivative_condition_2 h_loc_11161 continuous_analytic_extension analytic_continuity_bound_6 continuous_evaluation continuous_composition measure_continuity_1
  ⟨analytic_differentiability_14, h_loc_17326, h_loc_24862⟩
end is_admissible_matrix.holds_for_admissible_forms
namespace ArithmeticMatrix.BasicRelations_2
open finite_scale_index
theorem commutator_invariant_under_normalizer : is_admissible_matrix.holds_for_admissible_forms.coordinate_lift_compatibility ∧ is_admissible_matrix.holds_for_admissible_forms.analytic_derivative_condition_12 ∧ is_admissible_matrix.holds_for_admissible_forms.number_field_polynomial_height_condition_6 := is_admissible_matrix.holds_for_admissible_forms.analytic_compatibility_and_height_bounds (BasicData.observable_filtration_of_paired_core ⟨⟩) (BasicData.extension_of_admissible_forms ⟨⟩)
theorem homogeneous_system_of_integral_extension : Sym_100.etale_solution_specialization_lift := Sym_100.SymplecticSubspaces.adjoint_positivity_criterion (BasicData.coefficient_norm_of_paired_core ⟨⟩) (BasicData.exponential_coordinates_of_paired_core ⟨⟩) (BasicData.polynomial_continuity_of_core_1 ⟨⟩) (BasicData.mv_polynomial_matrix_of_core ⟨⟩) (BasicData.root_pairing_trichotomy_of_core ⟨⟩)
theorem exists_theta_mem_mul_with_smul_identity : Sym_100.local_automorphism_compatibility_criterion := Sym_100.MatrixTopology_1.exists_theta_mem_mul_with_smul_identity (BasicData.coefficient_norm_of_paired_core ⟨⟩) (BasicData.exponential_coordinates_of_paired_core ⟨⟩)
theorem span_products_eq_prod_span : fib_100.graded_fraction_analytic_growth_condition := fib_100.coordinate_neighborhood.span_products_eq_prod_span (BasicData.coefficient_norm_of_paired_core ⟨⟩) (BasicData.exponential_coordinates_of_paired_core ⟨⟩) homogeneous_system_of_integral_extension exists_theta_mem_mul_with_smul_identity
theorem analytic_polynomial_of_matrix_bounds : fib_100.graded_fraction_analytic_polynomial_bound := fib_100.coordinate_neighborhood.analytic_polynomial_of_matrix_bounds (BasicData.coefficient_norm_of_paired_core ⟨⟩) (BasicData.nondegenerate_matrix_conditions_of_core ⟨⟩)
theorem uniform_points_of_local_bounds_2 : fib_100.valuation_extension_condition_9 := fib_100.coordinate_neighborhood.uniform_points_of_local_bounds_2
  (BasicData.coefficient_norm_of_paired_core ⟨⟩) (BasicData.nondegenerate_matrix_conditions_of_core ⟨⟩) (BasicData.uniformized_torsion_subgroup_of_paired_core ⟨⟩) (BasicData.siegel_ring_condition ⟨⟩) (BasicData.siegel_polynomial_relation ⟨⟩) (BasicConstructions.canonical_heights_of_paired_core_1 ⟨⟩)
theorem ope_100 : fib_100.exists_theta_family_with_projective_transform := fib_100.coordinate_neighborhood.siegel_geometry_criterion
  (BasicData.siegel_differentiability_of_paired_core ⟨⟩) (BasicData.binary_map_property_of_paired_core ⟨⟩) (BasicData.polynomial_relation_of_paired_core_1 ⟨⟩) (BasicData.differential_continuity_of_paired_core_1 ⟨⟩) (BasicData.polynomial_growth_of_core_1 ⟨⟩) (BasicData.uniformized_torsion_subgroup_of_paired_core ⟨⟩)
  (BasicData.siegel_polynomial_relation ⟨⟩) (BasicData.dependence_and_separation_of_paired_core ⟨⟩) (BasicData.analytic_independence_of_paired_core_1 ⟨⟩) (Sym_100.AnalyticCoordinates_1.exists_homogeneous_of_bounded_polynomial homogeneous_system_of_integral_extension exists_theta_mem_mul_with_smul_identity) (BasicConstructions.box_approximation_of_paired_core_1 ⟨⟩)
  (BasicConstructions.canonical_heights_of_paired_core_1 ⟨⟩)
theorem coefficient_ratio_formula : fib_100.theta_level_product_condition := fib_100.PolynomialDifferential_1.coefficient_ratio_formula (BasicConstructions.fiber_polynomial_condition_of_core ⟨⟩)
theorem siegel_geometry_of_local_estimates : fib_100.symplectic_action_integral_basis_condition := fib_100.PolynomialDifferential_1.siegel_geometry_of_local_estimates
  (BasicConstructions.siegel_differential_condition_of_core ⟨⟩) (BasicConstructions.lie_norm_of_paired_core ⟨⟩) (BasicConstructions.lie_data_of_core ⟨⟩) (BasicConstructions.canonical_heights_of_paired_core_1 ⟨⟩) (BasicConstructions.lie_trace_nondegenerate_of_core ⟨⟩)
  (BasicConstructions.polynomial_continuity_of_paired_core_1 ⟨⟩) (BasicConstructions.box_approximation_of_paired_core_1 ⟨⟩) (BasicConstructions.box_approximation_of_paired_core ⟨⟩) (BasicConstructions.approximation_of_paired_core ⟨⟩) (BasicConstructions.box_approximation_of_paired ⟨⟩)
  (BasicConstructions.abs_value_condition_of_paired_core ⟨⟩) (BasicConstructions.box_differentiability_of_core ⟨⟩) (BasicConstructions.box_valuation_bound_of_core ⟨⟩)
theorem zero_free_polydisc_iff_ring_bifiltration : fib_100.ClosedProjectiveEmbedding := fib_100.PolynomialDifferential_1.zero_free_polydisc_iff_ring_bifiltration
  (BasicConstructions.canonical_heights_of_paired_core_1 ⟨⟩) (BasicConstructions.box_continuity_of_paired_core ⟨⟩) (BasicConstructions.core_matrix_function_bound ⟨⟩) (BasicConstructions.fiber_polynomial_condition_of_core ⟨⟩) (BasicConstructions.theta_conjugation_of_paired_core ⟨⟩)
  (BasicConstructions.integer_exponents_of_paired_core ⟨⟩) siegel_geometry_of_local_estimates coefficient_ratio_formula ope_100
theorem field_condition_of_finite_system : is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_height_bound_condition_2 := BasicData.correspondence_field_of_core_1 ⟨⟩
section
open finite_scale_index.Z
theorem analytic_invariant_function_property : Z.projection_valuation_condition := polynomial_ideal_degree_condition.number_field_valuation_criterion_2 (BasicConstructions.correspondence_valuation_bound ⟨⟩) is_admissible_matrix.galois_equivariant_correspondence_growth.K.dedekind_valuation_of_hypotheses (BasicConstructions.tensor_lattice_of_paired_core ⟨⟩) (BasicConstructions.scaled_corrections_of_paired_core ⟨⟩) A.valuation_bound_of_derivation_stability A.analytic_multivariate_polynomial A.admissible_weight_of_valuation_hypothesis A.van_200
theorem exists_independent_descent : Z.number_field_prime_condition_16 := Ari_100.exists_independent_descent (BasicConstructions.fiber_analytic_bound_of_core_1 ⟨⟩) (BasicConstructions.joint_filtration_of_paired ⟨⟩)
theorem norm_kronecker_eq_mul : Z.multivariate_polynomial_condition_14 := Ari_100.norm_kronecker_eq_mul (BasicConstructions.analytic_ball_condition_of_paired_core ⟨⟩) (BasicConstructions.finite_extension_differential_of_paired_core ⟨⟩) (BasicConstructions.siegel_condition_of_paired_core_1 ⟨⟩) A.tensor_map_valuation_extension_condition_holds exists_independent_descent
theorem homogeneous_relation_of_graded_vanishing : Z.theta_congruence_up_to_sign := Ari_100.homogeneous_relation_of_graded_vanishing (BasicConstructions.analytic_ball_condition_of_paired_core ⟨⟩) (BasicConstructions.finite_extension_differential_of_paired_core ⟨⟩) A.den A.quadratic_forms_eq_sum_embeddings
theorem plane_curve_parametrization_sum : Z.uniform_weight_pairing_certificate :=
  have cn := BasicConstructions.analytic_ball_condition_of_paired_core ⟨⟩
  have matrix_reduction_of_auxiliary_bounds := BasicConstructions.finite_extension_differential_of_paired_core ⟨⟩
  have matrix_lattice_of_coprime_level := BasicConstructions.analytic_estimate_of_paired_core_1 ⟨⟩
  have dyadic_quadratic_valuation_bound := BasicConstructions.finite_extension_condition_of_paired_core ⟨⟩
  PadicComplexValuation.number_field_absolute_value_condition_60 canonical_transform.intermediate_field_analytic_condition_holds canonical_transform.analytic_condition_of_trace A.valuation_bound_of_derivation_stability matrix_reduction_of_auxiliary_bounds dyadic_quadratic_valuation_bound cn (BasicConstructions.analytic_matrix_condition_of_paired_core_1 ⟨⟩) L.canonical_heights (BasicConstructions.admissible_form_derivative_criterion ⟨⟩) (PolynomialDifferentials_2.encard_ge_of_short_vector cn matrix_reduction_of_auxiliary_bounds) PolynomialDifferentials_2.analytic_real_estimate
    (canonical_transform.transcendence_under_algebraic_extension cn PolynomialDifferentials_2.mid PolynomialDifferentials_2.analytic_real_estimate) (Moc_103.analytic_step_of_ultraproduct (box_parametrization_principle.finite_exponential_bound_1 cn matrix_reduction_of_auxiliary_bounds matrix_lattice_of_coprime_level) cn) (canonical_transform.tendsto_diagonal_of_uniform (box_parametrization_principle.exists_polynomial_relation_of_finrank_lt cn matrix_reduction_of_auxiliary_bounds matrix_lattice_of_coprime_level (BasicConstructions.finite_matrix_condition_of_core_1 ⟨⟩))
      (Moc_103.analytic_derivative_of_polynomial_condition (box_parametrization_principle.low cn matrix_reduction_of_auxiliary_bounds matrix_lattice_of_coprime_level) (box_parametrization_principle.finite_exponential_bound_1 cn matrix_reduction_of_auxiliary_bounds matrix_lattice_of_coprime_level) PolynomialDifferentials_2.analytic_real_estimate (BasicConstructions.extension_condition_of_paired_core ⟨⟩) dyadic_quadratic_valuation_bound cn)) (Ari_100.uniform_points_of_dehomogenization_2 dyadic_quadratic_valuation_bound (BasicConstructions.analytic_finiteness_of_paired_core ⟨⟩))
    (AnalyticContinuity_7.analytic_finite_bound_of_metric (BasicConstructions.siegel_polynomial_elimination_of_paired_core ⟨⟩) L.hypersurface_analytic_matrix_condition L.zilber_pink_height_bound_holds_2 (BasicConstructions.analytic_index_condition_of_core ⟨⟩) (BasicConstructions.metric_condition_of_paired_core ⟨⟩) (BasicConstructions.admissible_forms_of_paired_core_1 ⟨⟩)) Ari_100.differential_condition_of_modular_data norm_kronecker_eq_mul
end
theorem complex_of_rooted_direction_system (S : DerivationEmbeddingInvariance) (e : is_admissible_theta_system S) : theta_relations_field_condition S := BasicConstructions.intermediate_field_of_paired_core_2 ⟨⟩ S e (BasicConstructions.polynomial_methods_of_core ⟨⟩ S e) (BasicConstructions.polynomial_core_of_paired_core ⟨⟩ S)
theorem proj_comp_smul_add : lie_matrix_subgroup.modular_matrix_condition_3 := BasicConstructions.modular_matrix_condition_of_paired_core ⟨⟩
theorem correspondence_growth_of_paired_core : is_admissible_matrix.galois_equivariant_correspondence_growth.number_field_valuation_condition_5 := BasicData.galois_valuation_growth ⟨⟩
theorem filtration_polynomial_data : SiegelGeometry.zilber_pink_height_bound_1 := BasicConstructions.siegel_differential_condition_of_core ⟨⟩
theorem operator_relations_of_anticommutation (S : DerivationEmbeddingInvariance) (D : IsHypersurfacePresentation) : H.graded_family_valuation_condition (S.C D) := BasicConstructions.valuation_bound_of_paired_core ⟨⟩ (BasicConstructions.lie_trace_nondegenerate_of_core ⟨⟩) (BasicConstructions.intersection_height_of_paired_core ⟨⟩) (BasicConstructions.scale_condition_of_paired_core ⟨⟩) S D
end ArithmeticMatrix.BasicRelations_2
namespace ArithmeticMatrix
open BasicRelations_2
theorem embedding_weight_hypotheses : EmbeddingWeightHypotheses := ⟨
  (BasicData.valuation_growth_of_paired_core ⟨⟩), (BasicData.complex_matrix_identities ⟨⟩), (BasicData.admissible_matrix_of_core ⟨⟩), (BasicData.complex_matrix_hypotheses_of_core ⟨⟩), (BasicData.differential_coordinates_of_paired_core ⟨⟩), (BasicData.valuation_extension_of_paired_core_3 ⟨⟩),
  commutator_invariant_under_normalizer.1, (BasicData.finite_variable_family_of_paired_core ⟨⟩), (BasicData.tensor_lattice_of_paired_core ⟨⟩)⟩
theorem lie_height_hypotheses_hold : LieHeightHypotheses := ⟨
  (BasicConstructions.lie_norm_of_paired_core ⟨⟩), (BasicConstructions.lie_data_of_core ⟨⟩), (BasicConstructions.canonical_heights_of_paired_core_1 ⟨⟩), (BasicConstructions.lie_trace_nondegenerate_of_core ⟨⟩), (BasicConstructions.polynomial_continuity_of_paired_core_1 ⟨⟩),
  (BasicConstructions.lie_normalizer_reduction_of_paired_core ⟨⟩), (BasicConstructions.polynomial_matrix_property_of_paired_core ⟨⟩), (BasicConstructions.module_condition_of_paired_core_1 ⟨⟩), (BasicConstructions.continuous_polynomial_condition_of_paired_core ⟨⟩), (BasicConstructions.polynomial_of_paired_core ⟨⟩),
  (BasicConstructions.polynomial_condition_of_paired_core ⟨⟩), (BasicConstructions.paired_core_implies_field_condition ⟨⟩), (BasicConstructions.card_common_zeros_le ⟨⟩), (BasicConstructions.valuation_reduction_of_paired_core_1 ⟨⟩), (BasicConstructions.analytic_differentiability_of_paired_core_1 ⟨⟩),
  (BasicConstructions.differential_condition_of_paired_core ⟨⟩), (BasicConstructions.abs_value_condition_of_paired_core ⟨⟩), (BasicConstructions.valuation_condition_of_paired_core_1 ⟨⟩), (BasicConstructions.finite_field_condition_of_core_2 ⟨⟩), (BasicConstructions.analytic_matrix_condition_of_paired_core_2 ⟨⟩),
  (BasicConstructions.finite_scale_index_property ⟨⟩), (BasicConstructions.number_field_of_paired_core_1 ⟨⟩), (BasicConstructions.finite_index_condition_of_paired_core ⟨⟩), (BasicConstructions.analytic_differential_of_paired_core ⟨⟩), (BasicConstructions.analytic_exponential_of_paired_core ⟨⟩),
  (BasicConstructions.analytic_ball_condition_of_paired_core ⟨⟩), (BasicConstructions.analytic_ball_of_paired_core ⟨⟩), (BasicConstructions.finite_extension_differential_of_paired_core ⟨⟩), (BasicConstructions.finite_extension_condition_of_paired_core ⟨⟩),
  (BasicConstructions.uniform_extension_bounds_of_core ⟨⟩), (BasicConstructions.extension_condition_of_paired_core ⟨⟩), (BasicConstructions.polynomial_extension_of_paired_core_2 ⟨⟩), (PairedHypotheses.analytic_polynomial_after_extension ⟨⟩), (PairedHypotheses.admissible_selector_of_paired_core ⟨⟩),
  (BasicConstructions.metric_condition_of_paired_core ⟨⟩), (BasicConstructions.box_approximation_of_paired_core_1 ⟨⟩), (BasicConstructions.box_approximation_of_paired_core ⟨⟩), (BasicConstructions.approximation_of_paired_core ⟨⟩),
  (BasicConstructions.box_approximation_of_paired ⟨⟩), (BasicConstructions.box_continuity_of_paired_core ⟨⟩), (BasicConstructions.box_valuation_bound_of_core ⟨⟩), (BasicConstructions.paired_core_implies_box_condition ⟨⟩)⟩
theorem core_data_1 : FiberAnalyticHypotheses := ⟨
  (BasicConstructions.core_matrix_function_bound ⟨⟩), (BasicConstructions.fiber_polynomial_condition_of_core ⟨⟩), (BasicConstructions.finite_fiber_of_paired_core_1 ⟨⟩), span_products_eq_prod_span, analytic_polynomial_of_matrix_bounds, uniform_points_of_local_bounds_2, ope_100, coefficient_ratio_formula, siegel_geometry_of_local_estimates, zero_free_polydisc_iff_ring_bifiltration,
  (BasicConstructions.joint_filtration_of_paired ⟨⟩), (BasicConstructions.modular_condition_of_core ⟨⟩), (BasicConstructions.finite_fiber_of_paired_core ⟨⟩), (BasicConstructions.fiber_condition_of_paired_core ⟨⟩),
  (BasicConstructions.stabilizer_compatibility_of_core ⟨⟩), (BasicConstructions.fiber_analytic_relation_of_paired_core ⟨⟩), (BasicConstructions.adjoint_eigenvalue_of_paired_core ⟨⟩), (BasicConstructions.fiber_index_of_paired_core ⟨⟩), (BasicConstructions.analytic_polynomial_hypothesis_of_paired_core ⟨⟩),
  (BasicConstructions.analytic_fiber_condition_of_core ⟨⟩), (BasicConstructions.integer_exponents_of_paired_core ⟨⟩), (BasicConstructions.polynomial_analyticity_of_paired_core ⟨⟩), (BasicConstructions.integral_condition_of_paired ⟨⟩), (BasicConstructions.intersection_height_of_paired_core ⟨⟩),
  (BasicConstructions.field_valuation_of_paired_core_1 ⟨⟩)⟩
theorem o : Pol_101 := ⟨
  (BasicConstructions.fiber_condition_of_paired_core_2 ⟨⟩), (BasicConstructions.adjoint_generating_triple_of_paired ⟨⟩), (BasicConstructions.fiber_polynomial_condition_2 ⟨⟩), (BasicConstructions.finite_prime_condition_of_core_1 ⟨⟩), commutator_invariant_under_normalizer.2.1, commutator_invariant_under_normalizer.2.2,
  (PairedHypotheses.analytic_extension_of_paired_core_1 ⟨⟩), (BasicData.correspondence_field_valuation_bound ⟨⟩), field_condition_of_finite_system, correspondence_growth_of_paired_core, analytic_invariant_function_property, plane_curve_parametrization_sum, norm_kronecker_eq_mul, exists_independent_descent, homogeneous_relation_of_graded_vanishing, finite_scale_index.Z.A.prime_dvd_discr_of_nontrivial_inertia,
  (BasicConstructions.submodule_condition_of_theta_relations ⟨⟩), complex_of_rooted_direction_system, proj_comp_smul_add, operator_relations_of_anticommutation, filtration_polynomial_data⟩
end ArithmeticMatrix
