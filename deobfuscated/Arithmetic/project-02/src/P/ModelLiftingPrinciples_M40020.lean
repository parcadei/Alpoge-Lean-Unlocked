import P.FieldRangeLeOfRatiosGenerate_M64111

namespace w_arith.PolynomialLinearAlgebra_1.Order

def arithmetic_condition_7 : Prop := finite_norm_estimate → finite_family_norm_condition

def geometric_condition_2 : Prop := finite_family_norm_condition → equivariant_conjugation_shift_function

def modular_generator_bound_1 : Prop := BoundedIntegralPolynomialData → PolynomialIdentityWitness

def existence_condition_9 : Prop := BoundedIntegralPolynomialData → PolynomialIdentityWitness → norm_sum_condition

def structural_condition_9 : Prop := BoundedIntegralPolynomialData → PolynomialIdentityWitness → norm_sum_condition → normalized_group_weight_for_all_degrees

def algebraic_condition_1 : Prop := BoundedIntegralPolynomialData → PolynomialIdentityWitness → finite_norm_condition_2

def local_condition_4 : Prop := finite_norm_condition → finite_norm_condition_2 → permutation_induction_by_adjacent_swaps → local_section_transform_pullback_1

def structural_hypothesis_11 : Prop := BoundedIntegralPolynomialData → norm_product_condition

def core_elimination_criterion : Prop := equivariant_conjugation_shift_function → normalized_group_weight_for_all_degrees → initial_segment_factorization_and_nonpowers → local_section_transform_pullback_1 → norm_product_condition → residual_subgroup_sequence_nonempty

def global_condition_3 : Prop := differentiable_lp_family_realization → analytic_map_condition_1 → analytic_derivative_condition_8

def uniformity_condition : Prop := analytic_derivative_condition_8 → complex_differentiability_condition_3 → analytic_differentiability_condition_8

def growth_condition_9 : Prop := EquivariantRadialContraction → analytic_local_condition_1

def foundational_condition : Prop := analytic_local_condition_1 → analytic_global_condition → valuation_sum_bound_1

def degree_condition_1 : Prop := analytic_local_condition_1 → valuation_sum_bound_1 → analytic_derivative_condition_2 → effective_evaluation_condition

def height_condition_1 : Prop := EquivariantRadialContraction → analytic_extension_condition_8

def weighted_norm_dedekind_bound : Prop := residual_subgroup_sequence_nonempty → directional_finite_norm_condition → meromorphic_continuity_condition_5 → binary_growth_bound_condition

def modular_compatibility : Prop := EquivariantRadialContraction → chart_lifts_locally_equal_up_to_action

def geometric_test_condition : Prop := EquivariantRadialContraction → uniform_boundedness_of_preperiodic_points

def meromorphic_continuity_of_radial_contraction : Prop := EquivariantRadialContraction → analytic_map_condition → meromorphic_continuity_condition_3

def differential_regularity_of_level_hypotheses : Prop := EquivariantRadialContraction → chart_lifts_locally_equal_up_to_action → analytic_extension_condition_8 → directional_derivative_nonneg_criterion

def abstract_relation_condition : Prop := EquivariantRadialContraction → smooth_continuity_condition → uniform_boundedness_of_preperiodic_points → meromorphic_continuity_condition_3 → directional_derivative_nonneg_criterion → weighted_frame_polynomial_existence

def submodule_condition : Prop := EquivariantRadialContraction → chart_lifts_locally_equal_up_to_action → DifferentialCoordinateSystem

def approximation_condition_3 : Prop := EquivariantRadialContraction → chart_lifts_locally_equal_up_to_action → covering_branches_off_finite_set

def separation_condition_1 : Prop := EquivariantRadialContraction → covering_branches_off_finite_set → differentiable_lp_family_realization → intermediate_field_continuity_1 → finite_boundary_section_exceptions

def size_hypothesis : Prop := EquivariantRadialContraction → weighted_polynomial_condition

def weight_cutout_valuation_extension_condition : Prop := EquivariantRadialContraction → covering_branches_off_finite_set → analytic_differentiability_condition_8 → frame_genus_sum_condition → WeightedRingFiltration

def reduction_condition_7 : Prop := covering_branches_off_finite_set → analytic_differentiability_condition_8 → exists_boundary_pairing_of_invariant_potential

def core_hypothesis_1 : Prop := EquivariantRadialContraction → covering_branches_off_finite_set → meromorphic_extension_condition

def core_valuation_reduction : Prop := EquivariantRadialContraction → covering_branches_off_finite_set → meromorphic_extension_condition → meromorphic_domain_condition

def flat_graded_frame_of_operator_bounds : Prop := EquivariantRadialContraction → meromorphic_extension_condition → meromorphic_domain_condition → meromorphic_continuity_condition → polynomial_bound_growth_condition

def extension_condition_3 : Prop := EquivariantRadialContraction → covering_branches_off_finite_set → WeightedRingFiltration → exists_boundary_pairing_of_invariant_potential → meromorphic_extension_condition → polynomial_bound_growth_condition → effective_evaluation_condition → meromorphic_continuation_condition

def core_conclusion_1 : Prop := EquivariantRadialContraction → meromorphic_extension_condition_4 → finite_boundary_section_exceptions → weighted_polynomial_condition → meromorphic_continuation_condition → exists_uniform_sharp_mordell_bound

def coefficient_test_condition : Prop := EquivariantRadialContraction → smooth_continuity_condition → chart_lifts_locally_equal_up_to_action → weighted_frame_polynomial_existence → DifferentialCoordinateSystem → exists_uniform_sharp_mordell_bound → meromorphic_continuity_condition_2

def polynomial_evaluation_condition_6 : Prop := EquivariantRadialContraction → number_field_polynomial_log_estimate

structure ModelLiftingPrinciples : Prop where
  finite_real_family : finite_norm_estimate
  initial_condition_8 : arithmetic_condition_7
  group_of_norm_bound : geometric_condition_2
  normalForm : BoundedIntegralPolynomialData
  branch : modular_generator_bound_1
  height_one_prime_tower : existence_condition_9
  compatibility_condition_28 : structural_condition_9
  finite_index_condition_19 : initial_segment_factorization_and_nonpowers
  finite_index_condition_8 : finite_norm_condition
  auxiliary_condition_15 : algebraic_condition_1
  finite_coordinate_condition_6 : permutation_induction_by_adjacent_swaps
  differentiable_of_coordinate_data : local_condition_4
  residual : structural_hypothesis_11
  norm_bound_of_differentiable : core_elimination_criterion
  group_condition_2 : directional_finite_norm_condition
  differential_condition_3 : differentiable_lp_family_realization
  log_residue_norm : analytic_map_condition_1
  auxiliary_condition_31 : global_condition_3
  finite_real_condition : complex_differentiability_condition_3
  initial_hypothesis_2 : uniformity_condition
  auxiliary_hypothesis_18 : growth_condition_9
  finite_log_condition : analytic_global_condition
  mass : foundational_condition
  continuous_integrable_condition : analytic_derivative_condition_2
  diagonal_growth_bound_3 : degree_condition_1
  finite_index_condition_32 : intermediate_field_continuity_1
  partition : frame_genus_sum_condition
  compatibility_condition_8 : height_condition_1
  submodule_condition_3 : analytic_map_condition
  real_finset_condition : meromorphic_continuity_condition_5
  continuous_polynomial_condition_33 : weighted_norm_dedekind_bound
  meromorphic_log_condition : meromorphic_extension_condition_4
  smooth_compatibility : smooth_continuity_condition
  prime_residue_condition_57 : modular_compatibility
  weierstrass_bound_1 : geometric_test_condition
  finite_condition_of_fiber_closure : meromorphic_continuity_of_radial_contraction
  limit : differential_regularity_of_level_hypotheses
  polynomial_result_eq_1 : abstract_relation_condition
  tangent_finrank_eq_trdeg_of_adjoin_eq_top : submodule_condition
  auxiliary_condition_29 : approximation_condition_3
  comparison_condition_13 : separation_condition_1
  shrink : size_hypothesis
  gauge : weight_cutout_valuation_extension_condition
  connection : reduction_condition_7
  structural_condition_19 : core_hypothesis_1
  matrix_index_bound_1 : core_valuation_reduction
  real_continuity_condition : meromorphic_continuity_condition
  period : flat_graded_frame_of_operator_bounds
  regularity_condition : extension_condition_3
  stable_lift_of_fibre_and_high : core_conclusion_1
  meromorphic_of_differential_coordinates : coefficient_test_condition

theorem polynomial_evaluation_of_model_lifting (h : ModelLiftingPrinciples) : polynomial_evaluation_condition_6 := fun exists_bihomogeneous_coordinates => by
  have finite_real_family : finite_norm_estimate := h.finite_real_family
  have initial_condition_8 : finite_family_norm_condition := h.initial_condition_8 finite_real_family
  have group_of_norm_bound : equivariant_conjugation_shift_function := h.group_of_norm_bound initial_condition_8
  have normalForm : BoundedIntegralPolynomialData := h.normalForm
  have branch : PolynomialIdentityWitness := h.branch normalForm
  have height_one_prime_tower : norm_sum_condition := h.height_one_prime_tower normalForm branch
  have compatibility_condition_28 : normalized_group_weight_for_all_degrees := h.compatibility_condition_28 normalForm branch height_one_prime_tower
  have finite_index_condition_19 : initial_segment_factorization_and_nonpowers := h.finite_index_condition_19
  have finite_index_condition_8 : finite_norm_condition := h.finite_index_condition_8
  have auxiliary_condition_15 : finite_norm_condition_2 := h.auxiliary_condition_15 normalForm branch
  have finite_coordinate_condition_6 : permutation_induction_by_adjacent_swaps := h.finite_coordinate_condition_6
  have differentiable_of_coordinate_data : local_section_transform_pullback_1 := h.differentiable_of_coordinate_data finite_index_condition_8 auxiliary_condition_15 finite_coordinate_condition_6
  have residual : norm_product_condition := h.residual normalForm
  have norm_bound_of_differentiable : residual_subgroup_sequence_nonempty := h.norm_bound_of_differentiable group_of_norm_bound compatibility_condition_28 finite_index_condition_19 differentiable_of_coordinate_data residual
  have group_condition_2 : directional_finite_norm_condition := h.group_condition_2
  have differential_condition_3 : differentiable_lp_family_realization := h.differential_condition_3
  have log_residue_norm : analytic_map_condition_1 := h.log_residue_norm
  have auxiliary_condition_31 : analytic_derivative_condition_8 := h.auxiliary_condition_31 differential_condition_3 log_residue_norm
  have finite_real_condition : complex_differentiability_condition_3 := h.finite_real_condition
  have initial_hypothesis_2 : analytic_differentiability_condition_8 := h.initial_hypothesis_2 auxiliary_condition_31 finite_real_condition
  have auxiliary_hypothesis_18 : analytic_local_condition_1 := h.auxiliary_hypothesis_18 exists_bihomogeneous_coordinates
  have finite_log_condition : analytic_global_condition := h.finite_log_condition
  have mass : valuation_sum_bound_1 := h.mass auxiliary_hypothesis_18 finite_log_condition
  have continuous_integrable_condition : analytic_derivative_condition_2 := h.continuous_integrable_condition
  have diagonal_growth_bound_3 : effective_evaluation_condition := h.diagonal_growth_bound_3 auxiliary_hypothesis_18 mass continuous_integrable_condition
  have finite_index_condition_32 : intermediate_field_continuity_1 := h.finite_index_condition_32
  have partition : frame_genus_sum_condition := h.partition
  have compatibility_condition_8 : analytic_extension_condition_8 := h.compatibility_condition_8 exists_bihomogeneous_coordinates
  have submodule_condition_3 : analytic_map_condition := h.submodule_condition_3
  have real_finset_condition : meromorphic_continuity_condition_5 := h.real_finset_condition
  have continuous_polynomial_condition_33 : binary_growth_bound_condition := h.continuous_polynomial_condition_33 norm_bound_of_differentiable group_condition_2 real_finset_condition
  have meromorphic_log_condition : meromorphic_extension_condition_4 := h.meromorphic_log_condition
  have smooth_compatibility : smooth_continuity_condition := h.smooth_compatibility
  have prime_residue_condition_57 : chart_lifts_locally_equal_up_to_action := h.prime_residue_condition_57 exists_bihomogeneous_coordinates
  have weierstrass_bound_1 : uniform_boundedness_of_preperiodic_points := h.weierstrass_bound_1 exists_bihomogeneous_coordinates
  have finite_condition_of_fiber_closure : meromorphic_continuity_condition_3 := h.finite_condition_of_fiber_closure exists_bihomogeneous_coordinates submodule_condition_3
  have limit : directional_derivative_nonneg_criterion := h.limit exists_bihomogeneous_coordinates prime_residue_condition_57 compatibility_condition_8
  have polynomial_result_eq_1 : weighted_frame_polynomial_existence := h.polynomial_result_eq_1 exists_bihomogeneous_coordinates smooth_compatibility weierstrass_bound_1 finite_condition_of_fiber_closure limit
  have tangent_finrank_eq_trdeg_of_adjoin_eq_top : DifferentialCoordinateSystem := h.tangent_finrank_eq_trdeg_of_adjoin_eq_top exists_bihomogeneous_coordinates prime_residue_condition_57
  have auxiliary_condition_29 : covering_branches_off_finite_set := h.auxiliary_condition_29 exists_bihomogeneous_coordinates prime_residue_condition_57
  have comparison_condition_13 : finite_boundary_section_exceptions := h.comparison_condition_13 exists_bihomogeneous_coordinates auxiliary_condition_29 differential_condition_3 finite_index_condition_32
  have shrink : weighted_polynomial_condition := h.shrink exists_bihomogeneous_coordinates
  have gauge : WeightedRingFiltration := h.gauge exists_bihomogeneous_coordinates auxiliary_condition_29 initial_hypothesis_2 partition
  have connection : exists_boundary_pairing_of_invariant_potential := h.connection auxiliary_condition_29 initial_hypothesis_2
  have structural_condition_19 : meromorphic_extension_condition := h.structural_condition_19 exists_bihomogeneous_coordinates auxiliary_condition_29
  have matrix_index_bound_1 : meromorphic_domain_condition := h.matrix_index_bound_1 exists_bihomogeneous_coordinates auxiliary_condition_29 structural_condition_19
  have real_continuity_condition : meromorphic_continuity_condition := h.real_continuity_condition
  have period : polynomial_bound_growth_condition := h.period exists_bihomogeneous_coordinates structural_condition_19 matrix_index_bound_1 real_continuity_condition
  have regularity_condition : meromorphic_continuation_condition := h.regularity_condition exists_bihomogeneous_coordinates auxiliary_condition_29 gauge connection structural_condition_19 period diagonal_growth_bound_3
  have stable_lift_of_fibre_and_high : exists_uniform_sharp_mordell_bound := h.stable_lift_of_fibre_and_high exists_bihomogeneous_coordinates meromorphic_log_condition comparison_condition_13 shrink regularity_condition
  have meromorphic_of_differential_coordinates : meromorphic_continuity_condition_2 := h.meromorphic_of_differential_coordinates exists_bihomogeneous_coordinates smooth_compatibility prime_residue_condition_57 polynomial_result_eq_1 tangent_finrank_eq_trdeg_of_adjoin_eq_top stable_lift_of_fibre_and_high
  exact fun d => (continuous_polynomial_condition_33 d).elim fun A => ⟨A.F, meromorphic_of_differential_coordinates d A⟩

end w_arith.PolynomialLinearAlgebra_1.Order
