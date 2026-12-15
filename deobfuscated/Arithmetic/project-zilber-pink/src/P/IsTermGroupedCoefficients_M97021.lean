import P.WeightedOrbitAddSubmonoid_M24019
import P.PairedCoreHypotheses_M10066

set_option autoImplicit false
namespace BasicConstructions

theorem quadratic_growth_remainder_bounds : finite_scale_index.WeightedAutomorphyFactor.RationalMatrixAlgebraConditions :=
  have o : PairedCoreHypotheses := ⟨⟩
  ⟨exists_symplectic_shift_of_paired_core o, complex_norm_condition_of_paired_core o, finite_field_condition_of_paired_core_2 o, siegel_finiteness_of_paired_core o, prime_level_of_paired_core o, binary_polynomial_of_paired_core o, chordal_distance_properties_of_core o, zilber_pink_height_bound_of_paired_core_1 o, admissible_complex_tuple_of_core o,
    finite_count_bound_of_paired_core o, siegel_condition_of_paired_core o, siegel_condition_of_paired_core_1 o, canonical_heights_of_paired_core_1 o, lie_trace_nondegenerate_of_core o, polynomial_continuity_of_paired_core_1 o, lie_normalizer_reduction_of_paired_core o, polynomial_matrix_property_of_paired_core o, module_condition_of_paired_core_1 o,
    continuous_polynomial_condition_of_paired_core o, polynomial_atlas_of_paired_core o, analytic_matrix_condition_of_paired_core_2 o, abs_value_condition_of_paired_core o, finite_field_condition_of_core_2 o, valuation_condition_of_paired_core_1 o, valuation_reduction_of_paired_core_1 o, differential_condition_of_paired_core o, special_locus_height_of_core o,
    paired_core_implies_box_condition o, approximation_of_paired_core o, box_approximation_of_paired o, box_approximation_of_paired_core_1 o, dehomogenization_coeff_of_paired_core o, valuative_field_theorem o, finite_fiber_closure_of_paired o, finite_fiber_of_paired_core_1 o,
    stabilizer_compatibility_of_core o, fiber_condition_of_paired_core o⟩
theorem complex_of_rooted_direction_system (h : ∀ S, finite_scale_index.is_admissible_theta_system S) : ∃ S, finite_scale_index.theta_relations_field_condition S := Nonempty.elim (valuative_matrix_of_paired_core ⟨⟩) fun S =>
  ⟨S, intermediate_field_of_paired_core_2 ⟨⟩ S (h S) (polynomial_methods_of_core ⟨⟩ S (h S)) (polynomial_core_of_paired_core ⟨⟩ S)⟩

theorem box_divisibility_of_separation (h : ∀ S, finite_scale_index.is_admissible_theta_system S) : finite_scale_index.integral_extension_absolute_height_bound := finite_scale_index.WeightedAutomorphyFactor.weighted_orbit_add_submonoid quadratic_growth_remainder_bounds (box_approximation_of_paired_core ⟨⟩) (affine_height_le_of_pullback_vanishes h) (complex_of_rooted_direction_system h)
theorem is_term_grouped_coefficients (h : ∀ S, finite_scale_index.is_admissible_theta_system S) : finite_scale_index.polynomial_degree_condition_1 := finite_scale_index.WeightedAutomorphyFactor.finiteness quadratic_growth_remainder_bounds (box_approximation_of_paired_core ⟨⟩) (affine_height_le_of_pullback_vanishes h) (complex_of_rooted_direction_system h)

end BasicConstructions
