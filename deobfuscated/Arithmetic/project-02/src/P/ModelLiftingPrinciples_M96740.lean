import P.NumberFieldCoordinateConditions_M73489

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
open Order FiniteGroupBounds FiltrationBreakpoints

def regularity_condition_3 : Prop := directional_finite_norm_condition → commute_and_diagonal_germ

def comparison_bound_condition_1 : Prop := finite_norm_condition → permutation_induction_by_adjacent_swaps → dedekind_prime_ideal_condition_2

def auxiliary_condition_5 : Prop := dedekind_prime_ideal_condition_2 → analytic_differentiation_condition → analytic_function_condition_3

def effective_growth_condition_1 : Prop := analytic_differentiation_condition → analytic_splitting_after_power_substitution

def iteration_condition : Prop := commute_and_diagonal_germ → analytic_differentiation_condition → IndexedCoordinateData → rotating_roots_preserve_coloring → differentiability_condition_4

def effective_bound_condition_8 : Prop := analytic_differentiation_condition → analytic_derivative_condition_9

def structural_condition_10 : Prop := analytic_differentiation_condition → analytic_derivative_condition_9 → IndexedResidueComparison

def uniform_arithmetic_estimate_1 : Prop := analytic_derivative_condition_9 → IndexedResidueComparison → frame_nonempty_of_pos

def comparison_hypothesis_4 : Prop := IndexedResidueComparison → small_range_local_constancy

def uniform_bound_condition_10 : Prop := IndexedResidueComparison → small_range_local_constancy → same_cycle_connected_component

def growth_base_condition : Prop := IndexedResidueComparison → small_range_local_constancy → exists_locally_constant_label_extension

def polynomial_system_of_core_hypotheses : Prop := analytic_differentiation_condition → divisor_space_polynomial_system_condition

def basic_hypothesis : Prop := EquivariantRadialContraction → IndexedResidueComparison → analytic_order_by_discriminant_vanishing

def core_hypothesis : Prop := CarryLiftHypotheses → IndexedResidueComparison → small_range_local_constancy → same_cycle_connected_component → analytic_extension_condition_5

def comparison_estimate : Prop := CarryLiftHypotheses → IndexedResidueComparison → small_range_local_constancy → analytic_differential_condition_1

def scale_hierarchy_condition : Prop := CarryLiftHypotheses → directional_finite_norm_condition → analytic_differential_condition_1 → analytic_differentiability_condition_7

def secondary_hypothesis : Prop := analytic_differentiation_condition → IndexedResidueComparison → divisor_space_polynomial_system_condition → differential_extension_condition

def auxiliary_bound : Prop := CarryLiftHypotheses → analytic_differentiation_condition → IndexedResidueComparison → small_range_local_constancy → same_cycle_connected_component → analytic_growth_estimate_2

def height_bound_hypothesis_1 : Prop := IndexedCoordinateData → analytic_derivative_bound_1

def dedekind_arithmetic_condition_3 : Prop := IndexedResidueComparison → analytic_regularity_hypothesis_2

def normalization_condition_2 : Prop := CarryLiftHypotheses → analytic_differentiation_condition → IndexedResidueComparison → small_range_local_constancy → same_cycle_connected_component → exists_locally_constant_label_extension → analytic_regularity_hypothesis_2 → dis_100

def auxiliary_estimate_1 : Prop := CarryLiftHypotheses → analytic_growth_estimate_2 → dis_100 → analytic_derivative_comparison

def reduction_condition_2 : Prop := CarryLiftHypotheses → commute_and_diagonal_germ → divisor_space_polynomial_system_condition → prime_power_window_differential_condition → analytic_differential_condition_1 → differential_extension_condition → analytic_growth_estimate_2 → analytic_derivative_bound_1 → analytic_derivative_extension

def structural_bound_1 : Prop := analytic_differentiation_condition → prime_power_window_differential_condition → analytic_derivative_bound_6 → analytic_regularity_condition_1 → analytic_derivative_extension → analytic_derivative_identity_1

def chart_condition : Prop := commute_and_diagonal_germ → analytic_differentiation_condition → IndexedCoordinateData → rotating_roots_preserve_coloring → divisor_space_polynomial_system_condition → prime_power_window_differential_condition → differential_extension_condition → analytic_growth_estimate_2 → analytic_derivative_bound_1 → analytic_derivative_comparison → analytic_regularity_5

def arithmetic_hypothesis_4 : Prop := CarryLiftHypotheses → commute_and_diagonal_germ → analytic_splitting_after_power_substitution → differentiability_condition_4 → divisor_space_polynomial_system_condition → prime_power_window_differential_condition → differential_extension_condition → analytic_growth_estimate_2 → differentiability_condition_3

def structural_condition_4 : Prop := divisor_space_polynomial_system_condition → prime_power_window_differential_condition → analytic_derivative_extension → analytic_derivative_identity_1 → analytic_regularity_5 → differentiability_condition_3 → analytic_derivative_regular

def local_bound_condition_1 : Prop := analytic_function_condition_3 → frame_nonempty_of_pos → analytic_extension_condition_5 → subadditive_functional_transfer → analytic_differentiability_condition_7 → analytic_derivative_regular → analytic_continuity_bound

structure ModelLiftingPrinciples : Prop where
  real_spec : regularity_condition_3
  geometric_matrix_result : comparison_bound_condition_1
  analytic_continuity_eq_1 : analytic_differentiation_condition
  polynomial_finset_eq_1 : auxiliary_condition_5
  indexed_block_matrix : IndexedCoordinateData
  finite_index_eq_3 : rotating_roots_preserve_coloring
  analytic_fin_spec : effective_growth_condition_1
  nested : iteration_condition
  infinity : effective_bound_condition_8
  complex_real_eq : structural_condition_10
  continuous_polynomial_eq : uniform_arithmetic_estimate_1
  polynomial_continuity_spec : comparison_hypothesis_4
  polynomial_continuity_6 : uniform_bound_condition_10
  continuous_polynomial_law : growth_base_condition
  valued_polynomial_data : polynomial_system_of_core_hypotheses
  continuous_polynomial_of_radial_contraction : basic_hypothesis
  real_continuity : prime_power_window_differential_condition
  filter_continuity : subadditive_functional_transfer
  polynomial_property : core_hypothesis
  continuous_finset_eq : comparison_estimate
  finite_index_condition_6 : scale_hierarchy_condition
  residue_fiber_index : secondary_hypothesis
  polynomial_finset_spec : auxiliary_bound
  finite_continuity_eq : height_bound_hypothesis_1
  generated_cotangent_of_homogeneous_system : dedekind_arithmetic_condition_3
  separated : normalization_condition_2
  finite_index_law : auxiliary_estimate_1
  continuity_eq : reduction_condition_2
  polynomial_continuity_11 : structural_bound_1
  continuous_map_condition_3 : chart_condition
  complex_identity : arithmetic_hypothesis_4
  analytic_property : structural_condition_4
  log_continuity : local_bound_condition_1

theorem analytic_polynomial_conditions (exists_bihomogeneous_coordinates : EquivariantRadialContraction) (o : Order.ModelLiftingPrinciples) (group_bound_data : CarryLiftHypotheses) (topological_group_condition_1 : analytic_derivative_bound_6)
    (continuity_condition : analytic_regularity_condition_1) (h : ModelLiftingPrinciples) : analytic_continuity_bound ∧ analytic_order_by_discriminant_vanishing ∧ IndexedResidueComparison ∧ divisor_space_polynomial_system_condition ∧ analytic_differentiation_condition := by
  have finite_index_condition_8 : Order.finite_norm_condition := o.finite_index_condition_8
  have finite_coordinate_condition_6 : Order.permutation_induction_by_adjacent_swaps := o.finite_coordinate_condition_6
  have group_condition_2 : Order.directional_finite_norm_condition := o.group_condition_2
  have real_spec : commute_and_diagonal_germ := h.real_spec group_condition_2
  have geometric_matrix_result : dedekind_prime_ideal_condition_2 := h.geometric_matrix_result finite_index_condition_8 finite_coordinate_condition_6
  have analytic_continuity_eq_1 : analytic_differentiation_condition := h.analytic_continuity_eq_1
  have polynomial_finset_eq_1 : analytic_function_condition_3 := h.polynomial_finset_eq_1 geometric_matrix_result analytic_continuity_eq_1
  have indexed_block_matrix : IndexedCoordinateData := h.indexed_block_matrix
  have finite_index_eq_3 : rotating_roots_preserve_coloring := h.finite_index_eq_3
  have analytic_fin_spec : analytic_splitting_after_power_substitution := h.analytic_fin_spec analytic_continuity_eq_1
  have nested : differentiability_condition_4 := h.nested real_spec analytic_continuity_eq_1 indexed_block_matrix finite_index_eq_3
  have infinity : analytic_derivative_condition_9 := h.infinity analytic_continuity_eq_1
  have complex_real_eq : IndexedResidueComparison := h.complex_real_eq analytic_continuity_eq_1 infinity
  have continuous_polynomial_eq : frame_nonempty_of_pos := h.continuous_polynomial_eq infinity complex_real_eq
  have polynomial_continuity_spec : small_range_local_constancy := h.polynomial_continuity_spec complex_real_eq
  have polynomial_continuity_6 : same_cycle_connected_component := h.polynomial_continuity_6 complex_real_eq polynomial_continuity_spec
  have continuous_polynomial_law : exists_locally_constant_label_extension := h.continuous_polynomial_law complex_real_eq polynomial_continuity_spec
  have valued_polynomial_data : divisor_space_polynomial_system_condition := h.valued_polynomial_data analytic_continuity_eq_1
  have continuous_polynomial_of_radial_contraction : analytic_order_by_discriminant_vanishing := h.continuous_polynomial_of_radial_contraction exists_bihomogeneous_coordinates complex_real_eq
  have real_continuity : prime_power_window_differential_condition := h.real_continuity
  have filter_continuity : subadditive_functional_transfer := h.filter_continuity
  have polynomial_property : analytic_extension_condition_5 := h.polynomial_property group_bound_data complex_real_eq polynomial_continuity_spec polynomial_continuity_6
  have continuous_finset_eq : analytic_differential_condition_1 := h.continuous_finset_eq group_bound_data complex_real_eq polynomial_continuity_spec
  have finite_index_condition_6 : analytic_differentiability_condition_7 := h.finite_index_condition_6 group_bound_data group_condition_2 continuous_finset_eq
  have residue_fiber_index : differential_extension_condition := h.residue_fiber_index analytic_continuity_eq_1 complex_real_eq valued_polynomial_data
  have polynomial_finset_spec : analytic_growth_estimate_2 := h.polynomial_finset_spec group_bound_data analytic_continuity_eq_1 complex_real_eq polynomial_continuity_spec polynomial_continuity_6
  have finite_continuity_eq : analytic_derivative_bound_1 := h.finite_continuity_eq indexed_block_matrix
  have generated_cotangent_of_homogeneous_system : analytic_regularity_hypothesis_2 := h.generated_cotangent_of_homogeneous_system complex_real_eq
  have separated : dis_100 := h.separated group_bound_data analytic_continuity_eq_1 complex_real_eq polynomial_continuity_spec polynomial_continuity_6 continuous_polynomial_law generated_cotangent_of_homogeneous_system
  have finite_index_law : analytic_derivative_comparison := h.finite_index_law group_bound_data polynomial_finset_spec separated
  have continuity_eq : analytic_derivative_extension := h.continuity_eq group_bound_data real_spec valued_polynomial_data real_continuity continuous_finset_eq residue_fiber_index polynomial_finset_spec finite_continuity_eq
  have polynomial_continuity_11 : analytic_derivative_identity_1 := h.polynomial_continuity_11 analytic_continuity_eq_1 real_continuity topological_group_condition_1 continuity_condition continuity_eq
  have continuous_map_condition_3 : analytic_regularity_5 := h.continuous_map_condition_3 real_spec analytic_continuity_eq_1 indexed_block_matrix finite_index_eq_3 valued_polynomial_data real_continuity residue_fiber_index polynomial_finset_spec finite_continuity_eq finite_index_law
  have complex_identity : differentiability_condition_3 := h.complex_identity group_bound_data real_spec analytic_fin_spec nested valued_polynomial_data real_continuity residue_fiber_index polynomial_finset_spec
  have analytic_property : analytic_derivative_regular := h.analytic_property valued_polynomial_data real_continuity continuity_eq polynomial_continuity_11 continuous_map_condition_3 complex_identity
  have log_continuity : analytic_continuity_bound := h.log_continuity polynomial_finset_eq_1 continuous_polynomial_eq polynomial_property filter_continuity finite_index_condition_6 analytic_property
  exact ⟨log_continuity, continuous_polynomial_of_radial_contraction, complex_real_eq, valued_polynomial_data, analytic_continuity_eq_1⟩

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
