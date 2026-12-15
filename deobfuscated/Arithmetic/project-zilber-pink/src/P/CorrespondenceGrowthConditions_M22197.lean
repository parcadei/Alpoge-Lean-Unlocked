import P.ExistsAnalyticInverseAdd_M88610
import P.ArithmeticBoundOfLocalComparison_M21172
import P.SiegelGeometryOfLocalCompatibility_M50447
import P.IntegralSubmoduleComparison_M73751

set_option autoImplicit false

namespace differentiable_function_integral_estimate.J
open SiegelGeometry BasicData

theorem finite_submodule_property_1 : is_admissible_matrix.invariant_submodule_condition := fun κ _ R a b => (is_admissible_matrix.period_coordinate_list.pointed_submodule_finiteness κ R a b).imp fun _ x => ⟨PolynomialMatrix_4.up x.1, x.2⟩

theorem polynomial_relation_of_analytic_bounds : is_admissible_matrix.galois_equivariant_correspondence_growth.bounded_pair_realization_and_transformed_span :=
  is_admissible_matrix.galois_equivariant_correspondence_growth.tensor_derivative_estimate (differential_generating_system_of_paired_core ⟨⟩) (period_coordinates_of_paired ⟨⟩) (exponential_coordinates_of_paired_core ⟨⟩) (lie_trace_nondegeneracy_of_paired_core ⟨⟩) (mv_polynomial_matrix_of_core ⟨⟩) (dedekind_valuation_of_paired_core ⟨⟩)
    (siegel_sequence_estimate_of_paired_core ⟨⟩) (dependence_and_separation_of_paired_core ⟨⟩) (analytic_condition_of_paired_core_1 ⟨⟩) (complex_real_of_core ⟨⟩) (analytic_derivation_of_core ⟨⟩) (admissible_forms_polynomial_condition ⟨⟩)
    (differential_extension_of_core ⟨⟩) (admissible_forms_analytic_continuity_1 ⟨⟩) (admissible_analytic_property_of_core ⟨⟩) (admissible_form_field_condition ⟨⟩) (integral_polynomial_of_paired_core ⟨⟩) (admissible_forms_continuity_1 ⟨⟩)
    (fixed_subfield_of_paired_core ⟨⟩) (continuation_of_paired_core ⟨⟩) (polynomial_correspondence_of_core ⟨⟩) (is_admissible_matrix.PointedDifferentialAlgebra.special_linear_dimension_bound) (is_admissible_matrix.galois_equivariant_correspondence_growth.submodule_comparison_of_finite_property finite_submodule_property_1) (is_admissible_matrix.galois_equivariant_correspondence_growth.integral_submodule_comparison analytic_submodule_compatibility)

theorem correspondence_growth_conditions (subgroup_of_coordinate_polynomial : is_admissible_matrix.galois_equivariant_correspondence_growth.lattice_spanning_of_ratio_criterion) : is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_lift_of_level_without_equivariance ∧ is_admissible_matrix.galois_equivariant_correspondence_growth.height_alternative_or_witt_coordinate_bound ∧ is_admissible_matrix.galois_equivariant_correspondence_growth.bounded_period_of_witt_coordinate_bound :=
  is_admissible_matrix.galois_equivariant_correspondence_growth.siegel_geometry_of_local_compatibility (valuation_growth_of_paired_core ⟨⟩) (complex_matrix_identities ⟨⟩) (differential_generating_system_of_paired_core ⟨⟩) (period_coordinates_of_paired ⟨⟩) (exponential_coordinates_of_paired_core ⟨⟩) (lie_trace_nondegeneracy_of_paired_core ⟨⟩)
    (polynomial_continuity_of_core_1 ⟨⟩) (N.number_field_polynomial_condition_holds_15) (analytic_condition_of_paired_core_1 ⟨⟩) (differential_extension_of_core ⟨⟩) (siegel_condition_of_paired_core ⟨⟩) (tensor_lattice_of_paired_core ⟨⟩)
    (matrix_vector_submodule_of_paired_core ⟨⟩) (admissible_weight_of_core ⟨⟩) (finite_variable_family_of_paired_core ⟨⟩) (number_field_valuation_of_paired_core_2 ⟨⟩) (valuation_growth_of_paired_core_1 ⟨⟩) (galois_module_condition ⟨⟩)
    (polynomial_growth_of_core ⟨⟩) (algebra_extension_of_core ⟨⟩) (finite_field_condition_of_core_1 ⟨⟩) (prime_field_condition_of_core ⟨⟩) (valuation_comparison_of_paired_core ⟨⟩)
    (polynomial_valuation_of_core ⟨⟩) (galois_valuation_growth ⟨⟩) (algebra_valuation_of_core ⟨⟩) (galois_valuation_comparison ⟨⟩) (valuation_extension_hypothesis_of_paired_core ⟨⟩)
    (weighted_degree_of_paired_core_2 ⟨⟩) (valuation_polynomial_of_paired_core ⟨⟩) (norm_group_of_paired_core ⟨⟩) (finite_condition_of_paired_core ⟨⟩) (scalar_extension_field_of_core ⟨⟩) (valuation_compatibility_of_paired_core ⟨⟩)
    (prime_field_of_paired_core_1 ⟨⟩) (arithmetic_valuation_of_paired_core_1 ⟨⟩) (weighted_degree_sequence_condition.exists_dimension_bound weighted_degree_sequence_condition.G.germ_polynomial_compatibility_laws) (PolynomialMatrix_4.scalar_extension_polynomial_property) (PolynomialMatrix_4.scalar_extension_valuation_property) (weighted_degree_sequence_condition.I.norm_bound_of_valuation_condition
    (PairedCoreConstructions.scaled_corrections_mem_of_paired_core ⟨⟩) (scalar_extension_field_of_core ⟨⟩)) (weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.weight_valuation_extension_1) (finite_submodule_property_1) (analytic_submodule_compatibility) (matrix_submodule_of_analytic_compatibility) (is_admissible_matrix.galois_equivariant_correspondence_growth.prime_polynomial_bound_14) (polynomial_relation_of_analytic_bounds) (subgroup_of_coordinate_polynomial)

theorem number_field_condition_of_orbit_comparison (n : is_admissible_matrix.galois_equivariant_correspondence_growth.lattice_spanning_of_ratio_criterion) {j : ℕ} (hj : j ≤ 55)
    (local_orbit_comparison : ∀ g M, Ari_100 8 g M → ∀ r R, rep_top_eq_smul g r M R → is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_level_bound g r M (PolynomialMatrix_4.E j R)) :
    square_corner_number_field_condition :=
  is_admissible_matrix.PointedDifferentialAlgebra.arithmetic_bound_of_local_comparison (complex_span_extension ⟨⟩) (tensor_lattice_of_paired_core ⟨⟩) (finite_variable_family_of_paired_core ⟨⟩) (number_field_valuation_of_core_3 ⟨⟩) (continuation_of_paired_core_1 ⟨⟩) (correspondence_growth_conditions n).1
    (correspondence_growth_conditions n).2.1 (correspondence_growth_conditions n).2.2 (is_admissible_matrix.PointedDifferentialAlgebra.number_field_bound_of_nonzero (complex_span_extension ⟨⟩) (analytic_extension_of_core ⟨⟩) (continuation_of_paired_core_1 ⟨⟩) (analytic_polynomial_bound_of_paired_core ⟨⟩)
    (tensor_lattice_of_paired_core ⟨⟩) (intermediate_field_relation_of_paired_core ⟨⟩) (galois_field_condition_of_paired_core ⟨⟩) (finite_matrix_span_condition ⟨⟩)) hj ranked_value_space_of_polynomial_relations local_orbit_comparison

end differentiable_function_integral_estimate.J
