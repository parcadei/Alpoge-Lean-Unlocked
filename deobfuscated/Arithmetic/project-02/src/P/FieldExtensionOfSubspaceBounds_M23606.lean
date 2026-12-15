import P.ExistsPeriodEndomorphism_M18374
import P.ValuationIntegralityCriterion_M91614

namespace w_arith.UniformTestBounds
open ValuationRingExtension

theorem field_extension_of_subspace_bounds (h : GeneratedSubspaceBounds) : field_extension_type := by
  intro K L _ _ _ _ _ _ W hW f hf
  have hb := (h.basic K L W hW).2.2.1
  have g : value_group_and_coefficient_integrality W f := fun V hV => ⟨(hb V).2.1, ((hb V).2.2.2 f hV).2⟩
  have ne := valuation_cover_nonempty h.hypersurface_valuation_condition_4 W hf
  have := has_bounded_polynomial_representation.V.finite_dimensional_adjoin_transcendental hf
  obtain ⟨R, hR⟩ := exists_valuation_extension_of_independent hf g ne
  have g' : ValuationIntegralityCriterion W f R := ⟨ne.imp fun V hV => ⟨hV, (hR _).2 ⟨V, hV, rfl⟩⟩, fun x => (is_integral_iff_mem_all_valuation_rings hR).2⟩
  refine ⟨finite_set hR, ne, exists_uniform_rep_norm_bound h hW f, section_norm_sq_le_chart_integrals f, exists_chart_uniform_small h hW hf g', little_o_of_local_representation h hW hf g', exists_unit_valued_denominator h hW hf g',
    fun V hV x hx => ?_, exists_compatible_valuation_family_2 hR⟩
  obtain ⟨s, h1, h2, h3⟩ := exists_common_denominator_unit hR hV hx
  exact valuation_cover_localization g (exists_unit_valued_denominator h hW hf g') hV h1 h2 h3

end w_arith.UniformTestBounds
