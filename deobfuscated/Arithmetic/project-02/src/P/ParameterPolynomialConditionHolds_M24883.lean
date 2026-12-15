import P.FinsumPlacesEqSum_M80689
noncomputable section
namespace w_arith.EffectiveForm_1
open IntermediateFieldIndependence_2 FiniteGenerators

theorem parameter_polynomial_condition_holds : parameter_polynomial_condition := by
  intro L dl tendsto_coeff_sum_smul pl fd _ kl pb
  exact ⟨pb,
    fun hc hR => place_family_pullback_condition pb hc hR,
    fun hc hR => matrix_bound_of_family_compatible dl pb hc hR,
    fun hc hQ hQ' => compatible_places_matrix_bound fd dl kl pb hc hQ hQ',
    fun hc hQ hφ => scalar_family_of_compatible_section L dl tendsto_coeff_sum_smul kl pb hc hQ hφ,
    fun hc hQ hφ => matrix_bound_of_value_one L dl fd kl pb hc hQ hφ,
    fun hc first_factor_relation_of_product hQ hφ => compatible_section_order_condition L dl fd kl pb hc first_factor_relation_of_product hQ hφ,
    fun hc cartan_sum_bracket_generators hφ => frobenius_filtration_bound_of_section L dl pl fd kl pb hc cartan_sum_bracket_generators hφ,
    fun hc hX hQ => matrix_bound_of_compatible_places L dl fd kl pb hc hX hQ,
    fun hc hX exists_ring_maps_with_nilpotent_images hφ => bounded_section_compatibility L dl fd kl pb hc hX exists_ring_maps_with_nilpotent_images hφ,
    fun hc hX exists_ring_maps_with_nilpotent_images blo_104 hφ => bounded_frame_interpolation L dl fd kl pb hc hX exists_ring_maps_with_nilpotent_images blo_104 hφ,
    fun hc tg => minpoly_invariant_eq_genus L dl fd kl pb hc tg,
    fun hc hφ h0 hψ => compatible_section_of_interpolation L dl tendsto_coeff_sum_smul pl fd kl pb hc hφ h0 hψ⟩

end w_arith.EffectiveForm_1
