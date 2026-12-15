import P.EvaluationLogHeightSum_M91223

noncomputable section
namespace w_arith.V.number_field_polynomial_2.ExponentialHeightBounds.LogarithmicGrowth
open MvPolynomial NumberField Module Matrix w_arith.V.number_field_polynomial_2

theorem height_bound_of_dimension_and_coordinates (dim : germ_size_and_index_card_sq_bounds) (coord : has_height_bound) (basis : germ_derivation_bound_of_embedding) (ext : has_bounded_height)
    (val : germ_aeval_mem_and_map) (eventually_uniform_galois_estimate : evaluation_log_height_sum) (ready : wronskian_and_arithmetic_scale_step) (lift : arithmetic_reconstruction_condition) (level : complementary_minor_base_change_condition)
    (short : independent_lattice_frame_of_minor_bounds) (evaluation_at_injective_places : arithmetic_polynomial_transfer) (reindex : field_polynomial_system_condition) (mono : place_element_condition_mono) (scale_separation_estimates_1 : quadratic_growth_log_budget) :
    binary_polynomial_decomposition_of_place_bounds := by
  intro hreg ring_hom_ext_of_surjective_mod h_loc_2456 hph hra hll hfb hpr F σ _ _ _ a β X L r J 𝒢 𝒢' ε c ξ hcard hle_126 hT hc hsurj h_le_4107 halg
  obtain ⟨hs, hγ⟩ := dim ℚ 𝒢 σ (finrank ℚ F) a c hcard hT
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  have ha : 1 ≤ a := by omega
  have hX : 2 ≤ X := hle_126.2.2.2.1
  have h_loc_18930 : quadratic_growth_sequence a β ≤ L := hle_126.2.1
  obtain ⟨m, hm, -⟩ := hle_126.2.2.2.2
  obtain ⟨blo_104, h_le_5243, hΛ⟩ := scale_separation_estimates_1 h_loc_2456 a β X L m (finrank ℚ F) J ha (by omega) hX h_loc_18930 hm
  obtain ⟨h_arg_9716, h_loc_20059⟩ := ready hreg h_loc_2456 𝒢 a β X L J hs hle_126
  obtain ⟨N, τ, hτ, hU, hli, hlifts⟩ := lift hll hra hreg ring_hom_ext_of_surjective_mod coord basis F σ a β X L r 𝒢 𝒢' ε c ξ hX hs hγ
    h_arg_9716 hT (fun k => (hc k).1) hsurj h_le_4107 halg
  obtain ⟨h_loc_13319, h_arg_8040, com_102, hrows⟩ := level hreg eventually_uniform_galois_estimate ext val F σ a β X L N J 𝒢 𝒢' ε c τ hph blo_104 hs hγ h_loc_18930
    h_loc_20059 hc hτ hU hli
  obtain ⟨e₀, dif_105, hball⟩ := short hreg hfb 𝒢 a β X L N J _ ha hs hle_126 h_loc_13319 h_arg_8040
  obtain ⟨e, h_arg_11197, he⟩ := reindex F 𝒢.s 𝒢'.s (σ ⊕ Fin r) ε.e (𝒢'.exists_complementary_rank_minor 𝒢'.D ξ) e₀ ⟨ε.e.injective, hsurj⟩ dif_105
  refine ⟨e, h_arg_11197, fun s I => ?_⟩
  obtain ⟨I₀, hI⟩ := he s I
  have hM : 2 ≤ X ^ size (L + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1 + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 6) :=
    hX.trans (Nat.le_self_pow (by unfold size; positivity) X)
  obtain ⟨N', hN', exh_100, h_loc_23654⟩ := evaluation_at_injective_places hpr F 𝒢' (σ ⊕ Fin r) 𝒢.s N (quadratic_growth_sequence a β) _ _ ξ _ (𝒢'.D ∘ ε.e) _ _ e₀ hM
    hlifts (fun l => ⟨(h_loc_13319.1.2 l).2, com_102 l⟩) hrows hball s I₀
  refine ⟨N', hN', exh_100.trans h_le_5243, ?_⟩
  rw [hI]
  exact mono F s (σ ⊕ Fin r) N' _ _ _ _ hΛ h_loc_23654

end w_arith.V.number_field_polynomial_2.ExponentialHeightBounds.LogarithmicGrowth
