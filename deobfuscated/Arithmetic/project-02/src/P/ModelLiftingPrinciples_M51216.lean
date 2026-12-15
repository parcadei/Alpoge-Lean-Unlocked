import P.TranslatedFrame_M48040

namespace w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
open Order DenseRationalPlaceSystem

def comparison_principle_1 : Prop := EquivariantRadialContraction → meromorphic_continuity_condition_1

def comparison_condition_15 : Prop := EquivariantRadialContraction → meromorphic_extension_condition → meromorphic_domain_condition → period_integral_error_bound

def extension_condition_9 : Prop := EquivariantRadialContraction → meromorphic_extension_condition → meromorphic_continuity_condition → period_integral_error_bound → window_error_bound_for_grouped_weights

def compatibility_condition_17 : Prop := EquivariantRadialContraction → covering_branches_off_finite_set → WeightedRingFiltration → exists_boundary_pairing_of_invariant_potential → meromorphic_extension_condition → effective_evaluation_condition → window_error_bound_for_grouped_weights → abs_sum_frame_shifts_le_twice_delta

def lattice_residue_condition : Prop := EquivariantRadialContraction → finite_boundary_section_exceptions → weighted_polynomial_condition → abs_sum_frame_shifts_le_twice_delta → residue_degree_le_twice_of_equivariant_lifts

def degree_bound_hypothesis : Prop := EquivariantRadialContraction → uniform_boundedness_of_preperiodic_points → meromorphic_continuity_condition_3 → Order.directional_derivative_nonneg_criterion → proper_flat_model_field_range_extension → exists_nonzero_boundary_flag_function

def boundedness_condition_4 : Prop := EquivariantRadialContraction → chart_lifts_locally_equal_up_to_action → DifferentialCoordinateSystem → proper_flat_model_field_range_extension → meromorphic_continuity_condition_1 → residue_degree_le_twice_of_equivariant_lifts → exists_nonzero_boundary_flag_function → meromorphic_extension_property

def generation_condition : Prop := EquivariantRadialContraction → meromorphic_continuity_condition_1 → meromorphic_continuation_condition_1

def normalization_condition_1 : Prop := directional_finite_norm_condition → analytic_function_differentiability → analytic_derivative_bound_6

def core_extension_condition : Prop := analytic_derivative_bound_6 → analytic_regularity_condition_1 → analytic_function_derivative_condition

def uniform_test_condition : Prop := EquivariantRadialContraction → meromorphic_continuity_condition_1 → matrix_orbit_order_growth

def descent_condition_1 : Prop := EquivariantRadialContraction → meromorphic_continuity_condition_1 → exists_differentiable_chart_factorization_test

def existence_condition_1 : Prop := analytic_function_derivative_condition → matrix_orbit_order_growth → analytic_convergence_condition_1

def uniqueness_condition : Prop := proper_flat_model_field_range_extension → matrix_orbit_order_growth → exists_differentiable_chart_factorization_test → analytic_convergence_condition_1 → analytic_derivative_condition_20

def core_compatibility_condition : Prop := EquivariantRadialContraction → quotient_differential_continuity_condition → weighted_norm_sq_le_jacobian_bound → proper_flat_model_field_range_extension → analytic_function_derivative_condition → matrix_orbit_order_growth → analytic_differentiation_property

structure ModelLiftingPrinciples : Prop where
  discriminant_and_growth_bounds : proper_flat_model_field_range_extension
  meromorphic_condition : comparison_principle_1
  continuous_integrable_eq : comparison_condition_15
  filter_eq_1 : extension_condition_9
  continuous_measure_eq : compatibility_condition_17
  meromorphic_continuity_eq : lattice_residue_condition
  submodule_continuity_eq : degree_bound_hypothesis
  continuous_map_eq : boundedness_condition_4
  continuous_function_eq : generation_condition
  complex_continuity_eq : analytic_function_differentiability
  topological_group_condition_1 : normalization_condition_1
  continuity_condition : analytic_regularity_condition_1
  differential_continuity_law : core_extension_condition
  analytic_continuity_eq_2 : uniform_test_condition
  meromorphic_analytic_eq : descent_condition_1
  metric_eq : existence_condition_1
  finite_index_eq : uniqueness_condition
  ennreal_nnreal_eq : core_compatibility_condition

structure MeromorphicLevelBounds : Prop where
  level : proper_flat_model_field_range_extension
  analytic_at_orbit_coordinates : meromorphic_continuity_condition_1
  bound : meromorphic_extension_property
  meromorphic_continuity : meromorphic_continuation_condition_1
  derivation_estimate_of_squarefree : analytic_derivative_condition_20
  evaluation_at_injective_places : analytic_differentiation_property
  topological_group_condition : analytic_derivative_bound_6
  family : analytic_regularity_condition_1

theorem meromorphic_level_bounds_of_lifting (exists_bihomogeneous_coordinates : EquivariantRadialContraction) (o : Order.ModelLiftingPrinciples) (h_arg_10946 : quotient_differential_continuity_condition) (h_arg_10264 : weighted_norm_sq_le_jacobian_bound)
    (h : ModelLiftingPrinciples) : MeromorphicLevelBounds := by
  have group_condition_2 : Order.directional_finite_norm_condition := o.group_condition_2
  have differential_condition_3 : Order.differentiable_lp_family_realization := o.differential_condition_3
  have log_residue_norm : Order.analytic_map_condition_1 := o.log_residue_norm
  have auxiliary_condition_31 : Order.analytic_derivative_condition_8 := o.auxiliary_condition_31 differential_condition_3 log_residue_norm
  have finite_real_condition : Order.complex_differentiability_condition_3 := o.finite_real_condition
  have initial_hypothesis_2 : Order.analytic_differentiability_condition_8 := o.initial_hypothesis_2 auxiliary_condition_31 finite_real_condition
  have auxiliary_hypothesis_18 : Order.analytic_local_condition_1 := o.auxiliary_hypothesis_18 exists_bihomogeneous_coordinates
  have finite_log_condition : Order.analytic_global_condition := o.finite_log_condition
  have mass : Order.valuation_sum_bound_1 := o.mass auxiliary_hypothesis_18 finite_log_condition
  have continuous_integrable_condition : Order.analytic_derivative_condition_2 := o.continuous_integrable_condition
  have diagonal_growth_bound_3 : Order.effective_evaluation_condition := o.diagonal_growth_bound_3 auxiliary_hypothesis_18 mass continuous_integrable_condition
  have finite_index_condition_32 : Order.intermediate_field_continuity_1 := o.finite_index_condition_32
  have partition : Order.frame_genus_sum_condition := o.partition
  have compatibility_condition_8 : Order.analytic_extension_condition_8 := o.compatibility_condition_8 exists_bihomogeneous_coordinates
  have submodule_condition_3 : Order.analytic_map_condition := o.submodule_condition_3
  have prime_residue_condition_57 : Order.chart_lifts_locally_equal_up_to_action := o.prime_residue_condition_57 exists_bihomogeneous_coordinates
  have weierstrass_bound_1 : Order.uniform_boundedness_of_preperiodic_points := o.weierstrass_bound_1 exists_bihomogeneous_coordinates
  have finite_condition_of_fiber_closure : Order.meromorphic_continuity_condition_3 := o.finite_condition_of_fiber_closure exists_bihomogeneous_coordinates submodule_condition_3
  have limit : Order.directional_derivative_nonneg_criterion := o.limit exists_bihomogeneous_coordinates prime_residue_condition_57 compatibility_condition_8
  have tangent_finrank_eq_trdeg_of_adjoin_eq_top : Order.DifferentialCoordinateSystem := o.tangent_finrank_eq_trdeg_of_adjoin_eq_top exists_bihomogeneous_coordinates prime_residue_condition_57
  have auxiliary_condition_29 : Order.covering_branches_off_finite_set := o.auxiliary_condition_29 exists_bihomogeneous_coordinates prime_residue_condition_57
  have comparison_condition_13 : Order.finite_boundary_section_exceptions := o.comparison_condition_13 exists_bihomogeneous_coordinates auxiliary_condition_29 differential_condition_3 finite_index_condition_32
  have shrink : Order.weighted_polynomial_condition := o.shrink exists_bihomogeneous_coordinates
  have gauge : Order.WeightedRingFiltration := o.gauge exists_bihomogeneous_coordinates auxiliary_condition_29 initial_hypothesis_2 partition
  have connection : Order.exists_boundary_pairing_of_invariant_potential := o.connection auxiliary_condition_29 initial_hypothesis_2
  have structural_condition_19 : Order.meromorphic_extension_condition := o.structural_condition_19 exists_bihomogeneous_coordinates auxiliary_condition_29
  have matrix_index_bound_1 : Order.meromorphic_domain_condition := o.matrix_index_bound_1 exists_bihomogeneous_coordinates auxiliary_condition_29 structural_condition_19
  have real_continuity_condition : Order.meromorphic_continuity_condition := o.real_continuity_condition
  have discriminant_and_growth_bounds : proper_flat_model_field_range_extension := h.discriminant_and_growth_bounds
  have meromorphic_condition : meromorphic_continuity_condition_1 := h.meromorphic_condition exists_bihomogeneous_coordinates
  have continuous_integrable_eq : period_integral_error_bound := h.continuous_integrable_eq exists_bihomogeneous_coordinates structural_condition_19 matrix_index_bound_1
  have filter_eq_1 : window_error_bound_for_grouped_weights := h.filter_eq_1 exists_bihomogeneous_coordinates structural_condition_19 real_continuity_condition continuous_integrable_eq
  have continuous_measure_eq : abs_sum_frame_shifts_le_twice_delta := h.continuous_measure_eq exists_bihomogeneous_coordinates auxiliary_condition_29 gauge connection structural_condition_19 diagonal_growth_bound_3 filter_eq_1
  have meromorphic_continuity_eq : residue_degree_le_twice_of_equivariant_lifts := h.meromorphic_continuity_eq exists_bihomogeneous_coordinates comparison_condition_13 shrink continuous_measure_eq
  have submodule_continuity_eq : exists_nonzero_boundary_flag_function := h.submodule_continuity_eq exists_bihomogeneous_coordinates weierstrass_bound_1 finite_condition_of_fiber_closure limit discriminant_and_growth_bounds
  have continuous_map_eq : meromorphic_extension_property := h.continuous_map_eq exists_bihomogeneous_coordinates prime_residue_condition_57 tangent_finrank_eq_trdeg_of_adjoin_eq_top discriminant_and_growth_bounds meromorphic_condition meromorphic_continuity_eq submodule_continuity_eq
  have continuous_function_eq : meromorphic_continuation_condition_1 := h.continuous_function_eq exists_bihomogeneous_coordinates meromorphic_condition
  have complex_continuity_eq : analytic_function_differentiability := h.complex_continuity_eq
  have topological_group_condition_1 : analytic_derivative_bound_6 := h.topological_group_condition_1 group_condition_2 complex_continuity_eq
  have continuity_condition : analytic_regularity_condition_1 := h.continuity_condition
  have differential_continuity_law : analytic_function_derivative_condition := h.differential_continuity_law topological_group_condition_1 continuity_condition
  have analytic_continuity_eq_2 : matrix_orbit_order_growth := h.analytic_continuity_eq_2 exists_bihomogeneous_coordinates meromorphic_condition
  have meromorphic_analytic_eq : exists_differentiable_chart_factorization_test := h.meromorphic_analytic_eq exists_bihomogeneous_coordinates meromorphic_condition
  have metric_eq : analytic_convergence_condition_1 := h.metric_eq differential_continuity_law analytic_continuity_eq_2
  have finite_index_eq : analytic_derivative_condition_20 := h.finite_index_eq discriminant_and_growth_bounds analytic_continuity_eq_2 meromorphic_analytic_eq metric_eq
  have ennreal_nnreal_eq : analytic_differentiation_property := h.ennreal_nnreal_eq exists_bihomogeneous_coordinates h_arg_10946 h_arg_10264 discriminant_and_growth_bounds differential_continuity_law analytic_continuity_eq_2
  exact ⟨discriminant_and_growth_bounds, meromorphic_condition, continuous_map_eq, continuous_function_eq, finite_index_eq, ennreal_nnreal_eq, topological_group_condition_1, continuity_condition⟩

end w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
