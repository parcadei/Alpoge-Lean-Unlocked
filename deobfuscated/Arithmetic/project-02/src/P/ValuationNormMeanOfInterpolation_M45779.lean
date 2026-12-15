import P.CommonValuationCriteria_M26430

namespace w_arith.IntermediateFieldIndependence_2

theorem valuation_norm_mean_of_interpolation (s : CommonValuationCriteria) (c : Bou_101) : ValuationNormMeanHypotheses := by
  have h_loc_2809 : exists_adapted_valued_spanning_family := s.sub
  have h_loc_7941 : valued_family_determinant_formula := s.intermediate_field_valuation_bound_18
  have h_loc_9628 : exists_common_scaled_family_with_drop := s.common h_loc_2809 h_loc_7941
  have h_loc_1372 : valued_field_extension := s.inter h_loc_9628
  have h_loc_14193 : valued_field_hypothesis := s.valuation_extension_condition_128 h_loc_2809
  have h_loc_16692 : valued_field_restriction := s.valuation_restriction_condition_11 h_loc_2809 h_loc_7941 h_loc_9628 h_loc_14193
  have h_loc_18987 : valued_field_embedding := s.intermediate_field_valuation_compatibility h_loc_7941 h_loc_9628
  have h_loc_21793 : valuation_tower_compatibility_5 := s.level
  have h_loc_3058 : exists_translated_weighted_extension := s.move
  have h_loc_10379 : exists_weighted_extension_realizing_place := s.extend c h_loc_21793
  have h_loc_15875 : valuation_descent_condition_5 := s.restr c h_loc_10379
  have h_loc_3340 : positive_generator_of_restricted_values := s.eventually_norm_sub_fderiv_le_second_variable c h_loc_15875
  have h_loc_12822 : common_valuation_ring_condition := s.residue c h_loc_15875
  have h_loc_19702 : translated_frame_of_same_power_classes := s.conj c h_loc_21793 h_loc_15875
  have h_loc_181 : uniform_extension_property_and := s.both c h_loc_21793 h_loc_15875 h_loc_3340
  have h_loc_14318 : compatible_valuations := s.map₂ h_loc_21793 h_loc_181
  have h_loc_15109 : valuation_restriction_condition_4 := s.off c h_loc_15875 h_loc_3340
  have h_loc_12312 : valuation_extension_condition_224 := s.finite c h_loc_21793 h_loc_15875
  have h_loc_21104 : positive_place_of_trivial_reduction := s.valuation_extension_condition_77 c h_loc_21793 h_loc_15875 h_loc_3340 h_loc_12312 h_loc_15109
  have h_loc_17597 : intermediate_field_valuation_condition_57 := s.sum c h_loc_15875 h_loc_3340 h_loc_15109 h_loc_21104
  have h_loc_24157 : valued_field_tower := s.frame c h_loc_15875 h_loc_3340
  have h_loc_21839 : bounded_valuations := s.product c h_loc_21793 h_loc_15875 h_loc_3340 h_loc_21104 h_loc_17597
  have h_loc_3183 : discrete_valuation_condition := s.inv c h_loc_21793 h_loc_15875 h_loc_3340 h_loc_3058 h_loc_19702 h_loc_12312 h_loc_21104 h_loc_17597
  have h_loc_7520 : common_residue_field_condition := s.inertia_action_of_finite_order c h_loc_21793 h_loc_15875 h_loc_3340 h_loc_19702
  have h_loc_9069 : valuation_extension_criterion := by
    intro Ω V V' _ _ _ _ _ b
    exact ⟨h_loc_2809 Ω V b, h_loc_7941 Ω V b, h_loc_9628 Ω V b, h_loc_1372 Ω V b, h_loc_14193 Ω V V' b, h_loc_16692 Ω V b,
      h_loc_18987 Ω V b⟩
  have h_loc_3280 : valued_extension_principle := by
    intro L Ω _ _ _ t hb
    exact { valuation_extension_condition_77 := h_loc_21104 L Ω t hb, map₂ := h_loc_14318 L Ω t hb, both := h_loc_181 L Ω t hb, off := h_loc_15109 L Ω t hb
            finite := h_loc_12312 L Ω t hb, product := h_loc_21839 L Ω t hb, move := h_loc_3058 L Ω t hb
            conj := h_loc_19702 L Ω t hb, inv := h_loc_3183 L Ω t hb, residue := h_loc_12822 L Ω t hb
            eventually_norm_sub_fderiv_le_second_variable := h_loc_3340 L Ω t hb, level := h_loc_21793 L Ω t hb, inertia_action_of_finite_order := h_loc_7520 L Ω t hb
            exists_finsupp_finite_place_exponents := fun N => by
              obtain ⟨hc, π, hπ⟩ := h_loc_15875 L Ω t hb N
              exact ⟨hc, π, hπ.1, hπ.2.1, hπ.2.2, h_loc_17597 L Ω t hb N π hπ, h_loc_24157 L Ω t hb N π hπ⟩ }
  have h_loc_23826 : bounded_subspace_of_le := s.valuation_comparison_1 h_loc_9069 h_loc_3280
  have h_loc_9483 : valuation_field_condition := s.valuation_transfer_condition_7 h_loc_9069 h_loc_3280 h_loc_23826
  have h_loc_11693 : line_height_eq_size_of_mem_bounded_subspace := s.valuation_extension_bound_4 h_loc_9069 h_loc_3280 h_loc_23826 h_loc_9483
  have h_loc_10971 : weighted_subspace_height_sub_formula := s.valuation_restriction_bound_3 h_loc_9069 h_loc_3280 h_loc_9483
  have h_loc_3419 : intermediate_place_condition_2 := s.dProd h_loc_9069 h_loc_3280 h_loc_9483
  have h_loc_24774 : frame_valuation_condition := s.valuation_invariance_1 h_loc_9069 h_loc_3280 h_loc_23826 h_loc_9483 h_loc_10971
  have h_loc_9888 : valued_extension_law := s.base_valuation_condition h_loc_9069 h_loc_3280 h_loc_23826 h_loc_9483 h_loc_24774
  have h_loc_8959 : weighted_subspace_height_supermodular := s.intermediate_field_place_condition h_loc_9069 h_loc_3280 h_loc_23826 h_loc_9483 h_loc_3419 h_loc_24774 h_loc_9888
  have h_loc_13470 : valued_extension_descent_condition := s.valuation_transfer_bound h_loc_9069 h_loc_3280 h_loc_23826 h_loc_9483 h_loc_11693
  have h_loc_9782 : intermediate_place_condition := s.valuation_extension_compatibility_7 h_loc_9069 h_loc_3280
  have h_loc_7628 : residue_degree_bound_1 := s.valuation_restriction_compatibility h_loc_9069 h_loc_3280 c h_loc_23826 h_loc_9483 h_loc_9782
  have h_loc_10502 : exists_larger_field_with_weighted_basis_bound := s.valuation_embedding_condition h_loc_9069 h_loc_3280 h_loc_23826 h_loc_9483 h_loc_9782
  have h_loc_4105 : exists_nonzero_span_vector_with_size_bound := s.field_valuation_condition_9 h_loc_9069 h_loc_3280 c h_loc_23826 h_loc_9483 h_loc_11693
  have h_loc_12780 : valuation_ascent_condition := s.valuation_comparison_bound_3 h_loc_9069 h_loc_3280 c h_loc_23826 h_loc_9483 h_loc_11693 h_loc_10502 h_loc_4105
  have h_loc_5399 : relative_valuation_bound_1 := s.valuation_transfer_compatibility h_loc_9069 h_loc_3280 h_loc_23826 h_loc_9483 h_loc_11693 h_loc_24774 h_loc_13470 h_loc_8959 h_loc_12780
  have h_loc_15759 : common_residue_extension_condition := s.residue_differential h_loc_9069 h_loc_3280 h_loc_23826 h_loc_9483 h_loc_11693 h_loc_24774 h_loc_9888 h_loc_13470 h_loc_5399
  refine ⟨h_loc_9069, h_loc_3280, ?_⟩
  intro L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _
  exact ⟨h_loc_23826 L Ω t hb V V' V'', h_loc_9483 L Ω t hb V V' V'', h_loc_11693 L Ω t hb V V' V'',
    h_loc_10971 L Ω t hb V V' V'', h_loc_24774 L Ω t hb V V' V'', h_loc_9888 L Ω t hb V V' V'',
    h_loc_8959 L Ω t hb V V' V'', h_loc_3419 L Ω t hb V V' V'', h_loc_5399 L Ω t hb V V' V'',
    h_loc_13470 L Ω t hb V V' V'', h_loc_15759 L Ω t hb V V' V'', h_loc_9782 L Ω t hb V V' V'',
    h_loc_7628 L Ω t hb V V' V''⟩

end w_arith.IntermediateFieldIndependence_2
