module
public import P.HomCongruenceOfTraceNondegenerate_M87273

@[expose] public section

namespace w_arith.V.number_field_polynomial_2.exponential_integrability_inequality

theorem specialization_of_degree_and_derivation (exists_supported_symplectic_reduction : is_degree_preserving) (cut : polynomial_identity_condition_7) (small : is_adapted_specialization) (step : cone_tangent_specialization_condition)
    (levels : degree_growth_bounds) (field_tower_derivation_property_of_uniformity : genus_power_bound_2) (adjoin_ratios_of_span : coefficient_bound_6) (reachable_vertex_lift : valued_derivation_of_siegel_generator_step) (final : local_derivation_condition) : section_frame_number_field_adjoin_condition :=
  fun h_loc_11894 reg above => final reg above (reachable_vertex_lift (step exists_supported_symplectic_reduction (cut h_loc_11894) small) levels (adjoin_ratios_of_span levels field_tower_derivation_property_of_uniformity))

end w_arith.V.number_field_polynomial_2.exponential_integrability_inequality
