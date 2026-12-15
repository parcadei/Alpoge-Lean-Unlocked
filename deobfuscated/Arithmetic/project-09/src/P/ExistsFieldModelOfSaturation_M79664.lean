import P.PolynomialMatrixComplexityBounds_M27574

noncomputable section

namespace w_arith.SearchHeights_1

open MvPolynomial V.SchemeSetting_1 V.EffectiveForm_1

namespace integral_valuation_implication

lemma exists_search_procedure_aeval (hC : bombieri_lang_height_bound_2) {N : ℕ} (f : MvPolynomial (Fin N) ℤ) :
    ∃ U : Sea_100, ∀ η, ev N U η = aeval (fun i : Fin N => η i) f := by
  obtain ⟨r, hr, -⟩ := (hC [] []).2.2.2.2.2.2 (rename Fin.val f)
  refine ⟨r, fun η => ?_⟩
  unfold ev
  rw [(hC r []).2.2.2.2.2.1 ℂ (exists_independent_subfamily_span_eq (List.range N) η), hr, aeval_rename,
    show exists_independent_subfamily_span_eq (List.range N) η ∘ Fin.val = fun i : Fin N => η i from funext fun i => by simp [range_restriction_apply, i.2]]

lemma ev_nil (N : ℕ) (η : ℕ → ℂ) : ev N [] η = 0 := by simp [ev, Sea_100.val]

lemma valuation_degree_bound_aux (N : ℕ) (η : ℕ → ℂ) : ev N [(false, [])] η = 1 := by simp [ev, Sea_100.val]

lemma sound (h_loc_18780 : ComputablePredicateClosure) (hB : bombieri_lang_height_conjecture_1) (h_loc_10555 : exists_filtered_model_lift_1) {σ : List ℕ × The_100 → ℕ}
    (hσ : ∀ G : ℕ → ℕ, exceptional_or_specialization_height_bound_1 G → ∀ N T c η x s, (∀ i ∈ T, i < N) → DifferentialCoordinateSystem T η →
      The_100.theta_value_entry_nonvanishing c N T η → rooted_direction_relation N η x → σ (T, c) ≤ s →
        ideal_pair_compatibility (G s + s) T x ∨ wit_100 (fun d => d * G (s + d)) N x)
    {N : ℕ} {E : List Sea_100} {T : List ℕ} {Q : List Sea_100} {s : ℕ} (hT : ∀ i ∈ T, i < N) {w : ChainParameterIdentities}
    (hw : valuation_sequence_condition_2 σ ((((N, E), T, Q), s), w)) (G : ℕ → ℕ) (hG : exceptional_or_specialization_height_bound_1 G) (hnd : T.Nodup) (x : ℕ → ℂ)
    (hx : siegel_scale_estimate E x) (hr : OrderedRootData N T Q x) : ideal_pair_compatibility (G s + s) T x ∨ wit_100 (fun d => d * G (s + d)) N x := by
  dsimp only [valuation_sequence_condition_2] at hw
  obtain ⟨tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient, h_le_6298⟩ := hw
  by_cases hz : ∃ L ∈ w.2.1, ∀ U ∈ L, ev N U x = 0
  · left
    have hD : w.2.2.val (exists_independent_subfamily_span_eq T x) = 0 := by
      by_contra eva_108
      exact h_le_6298 x ⟨⟨hx, hr, hz⟩, eva_108⟩
    exact ideal_pair_compatible_of_relation h_loc_18780 hB (s := G s + s) w.2.2 (twm_100.trans (Nat.le_add_left _ _)) analytic_tensor_entry hD
  · obtain ⟨η, h_le_3525, h_loc_13140, h_le_7752⟩ := h_loc_10555 N T Q x hnd hT hr
    have hc : ∃ c ∈ w.1, c.theta_value_entry_nonvanishing N T η := by
      by_contra hno
      refine invariant_period_coefficient η ⟨h_loc_13140, fun L hL => ?_, fun c hc wed_100 => hno ⟨c, hc, wed_100⟩⟩ h_le_3525
      by_contra szp_100
      exact hz ⟨L, hL, fun U hU => by_contra fun eva_108 => szp_100 ⟨U, hU, fun h0 => eva_108 (lift_preserves_vanishing h_le_7752 U h0)⟩⟩
    obtain ⟨c, hc, wed_100⟩ := hc
    exact hσ G hG N T c η x s hT h_le_3525 wed_100 h_le_7752 (tez_100 c hc)

lemma exists_field_model_of_saturation (hC : bombieri_lang_height_bound_2) (hD : ComputablePredicateRules) (hT : ComputableRingExprRules) (nonvanishing_on_closed_ball_of_frequently : chart_good_locus) (hV : finite_place_uniformity_condition_1)
    (h_loc_15241 : exists_normalized_gap_basis_1) (h_loc_21030 : polynomial_size_arithmetic_bound_1) (σ : List ℕ × The_100 → ℕ) {N : ℕ} {E : List Sea_100} {T : List ℕ}
    {Q : List Sea_100} (hT' : ∀ i ∈ T, i < N) (eva_108 : T ≠ []) (hgen : ∀ x, siegel_scale_estimate E x → projective_valuation_matrix_condition (embedding_subfield N x)) :
    ∃ w : ChainParameterIdentities, ∀ s, (w.1.map fun c => σ (T, c)).sum + size w.2.2 ≤ s → valuation_sequence_condition_2 σ ((((N, E), T, Q), s), w) := by
  classical
  obtain ⟨⟨Z, int_109⟩, hiso⟩ := h_loc_21030 N T Q hT'
  let good : (ℕ → ℂ) → Prop := fun ρ =>
    ∃ x, siegel_scale_estimate E x ∧ DifferentialCoordinateSystem T x ∧ OrderedRootData N T Q x ∧ rooted_direction_relation N x ρ ∧ rooted_direction_relation N ρ x
  obtain ⟨repeated_block_matrix, -, h_loc_8440⟩ := exists_list_of_witnesses Z.toList (fun ζ ρ =>
      (∃ η, DifferentialCoordinateSystem T η ∧ OrderedRootData N T Q η ∧ rooted_direction_relation N η ζ ∧ rooted_direction_relation N ζ η) →
        DifferentialCoordinateSystem T ρ ∧ OrderedRootData N T Q ρ ∧ rooted_direction_relation N ρ ζ ∧ rooted_direction_relation N ζ ρ) fun ζ _ => by
    by_cases h : ∃ η, DifferentialCoordinateSystem T η ∧ OrderedRootData N T Q η ∧ rooted_direction_relation N η ζ ∧ rooted_direction_relation N ζ η
    · obtain ⟨η, hη⟩ := h
      exact ⟨η, fun _ => hη⟩
    · exact ⟨ζ, fun h' => absurd h' h⟩
  have h_mem_1036 : ∀ η, DifferentialCoordinateSystem T η → OrderedRootData N T Q η →
      ∃ ρ ∈ repeated_block_matrix, DifferentialCoordinateSystem T ρ ∧ OrderedRootData N T Q ρ ∧ rooted_direction_relation N ρ η ∧ rooted_direction_relation N η ρ := by
    intro η hg hr
    obtain ⟨ζ, hζ, h1, h2⟩ := int_109 η hg hr
    obtain ⟨ρ, hρ, hp⟩ := h_loc_8440 ζ (Finset.mem_toList.2 hζ)
    obtain ⟨hg', hr', h3, h4⟩ := hp ⟨η, hg, hr, h1, h2⟩
    exact ⟨ρ, hρ, hg', hr', filtered_model_lift_trans h3 h2, filtered_model_lift_trans h1 h4⟩
  obtain ⟨cs, -, hcs⟩ := exists_list_of_witnesses repeated_block_matrix (fun ρ (c : The_100) => good ρ →
      ∃ x, siegel_scale_estimate E x ∧ DifferentialCoordinateSystem T x ∧ OrderedRootData N T Q x ∧ rooted_direction_relation N x ρ ∧ rooted_direction_relation N ρ x ∧ c.theta_value_entry_nonvanishing N T x) fun ρ _ => by
    by_cases h : good ρ
    · obtain ⟨x, hx, hg, hr, h1, h2⟩ := h
      obtain ⟨c, hc⟩ := h_loc_15241 N T Q x eva_108 hT' hg hr (hgen x hx)
      exact ⟨c, fun _ => ⟨x, hx, hg, hr, h1, h2, hc⟩⟩
    · exact ⟨default, fun h' => absurd h' h⟩
  have hsep : ∀ ρ ρ', OrderedRootData N T Q ρ → ¬ good ρ → good ρ' → ∃ U : Sea_100, ev N U ρ = 0 ∧ ¬ ev N U ρ' = 0 := by
    rintro ρ ρ' hr hb ⟨x', hx', hg', hr', h1, h2⟩
    have hnb : ¬ rooted_direction_relation N ρ ρ' := by
      intro h
      obtain ⟨τ, hτ⟩ := hiso ρ x' hg' hr (filtered_model_lift_trans h h2)
      exact hb ⟨x', hx', hg', hr', filtered_model_lift_of_embedding τ hτ, filtered_model_lift_trans h h2⟩
    obtain ⟨f, eq_zero_of_rat_mul_integral, hf1⟩ : ∃ f : MvPolynomial (Fin N) ℤ,
        aeval (fun i : Fin N => ρ i) f = 0 ∧ ¬ aeval (fun i : Fin N => ρ' i) f = 0 := by
      by_contra hno
      exact hnb fun f hf => by_contra fun h1 => hno ⟨f, hf, h1⟩
    obtain ⟨U, hU⟩ := exists_search_procedure_aeval hC f
    exact ⟨U, (hU ρ).trans eq_zero_of_rat_mul_integral, fun h => hf1 ((hU ρ').symm.trans h)⟩
  obtain ⟨translation_domain_condition, h_loc_24511, h_le_973⟩ := exists_list_of_witnesses repeated_block_matrix (fun ρ (L : List Sea_100) =>
      ((OrderedRootData N T Q ρ ∧ ¬ good ρ) → ∀ U ∈ L, ev N U ρ = 0) ∧
        ∀ ρ' ∈ repeated_block_matrix, good ρ' → ∃ U ∈ L, ¬ ev N U ρ' = 0) fun ρ _ => by
    by_cases h : OrderedRootData N T Q ρ ∧ ¬ good ρ
    · obtain ⟨L, coefficient_norm_4, hL2⟩ := exists_list_of_witnesses repeated_block_matrix (fun ρ' (U : Sea_100) =>
          ev N U ρ = 0 ∧ (good ρ' → ¬ ev N U ρ' = 0)) fun ρ' _ => by
        by_cases h' : good ρ'
        · obtain ⟨U, dedekind_valuation, double_le_scaled_pow⟩ := hsep ρ ρ' h.1 h.2 h'
          exact ⟨U, dedekind_valuation, fun _ => double_le_scaled_pow⟩
        · exact ⟨[], ev_nil N ρ, fun h'' => absurd h'' h'⟩
      refine ⟨L, fun _ U hU => ?_, fun ρ' h_loc_17569 hg => ?_⟩
      · obtain ⟨_, _, h1, _⟩ := coefficient_norm_4 U hU
        exact h1
      · obtain ⟨U, hU, _, h2⟩ := hL2 ρ' h_loc_17569
        exact ⟨U, hU, h2 hg⟩
    · refine ⟨[[(false, [])]], fun h' => absurd h' h, fun ρ' _ _ => ⟨_, List.mem_singleton_self _, ?_⟩⟩
      rw [valuation_degree_bound_aux]
      exact one_ne_zero
  obtain ⟨valuation_subring_tuple_condition, -, h_loc_19097⟩ := chain_parameter_predicate hD hT hV
  have hB' : ∀ x, search_procedure_sequence_condition N E T Q translation_domain_condition x ↔ siegel_scale_estimate (valuation_subring_tuple_condition ((((N, E), T, Q), 0), ([], translation_domain_condition, []))) x := fun x => h_loc_19097 ((((N, E), T, Q), 0), ([], translation_domain_condition, [])) x
  obtain ⟨D, hD0, hDz⟩ := nonvanishing_on_closed_ball_of_frequently (valuation_subring_tuple_condition ((((N, E), T, Q), 0), ([], translation_domain_condition, []))) T fun x hx hg => by
    obtain ⟨hxE, hxr, L, hL, h_loc_23182⟩ := (hB' x).2 hx
    obtain ⟨ρ, hρ, _, _, h1, h2⟩ := h_mem_1036 x hg hxr
    obtain ⟨family_projection_1, -, -, hL2⟩ := h_loc_24511 L hL
    obtain ⟨U, hU, eva_108⟩ := hL2 ρ hρ ⟨x, hxE, hg, hxr, h2, h1⟩
    exact eva_108 (lift_preserves_vanishing h2 U (h_loc_23182 U hU))
  refine ⟨(cs, translation_domain_condition, D), fun s hs => ?_⟩
  dsimp only at hs
  have hsum : (cs.map fun c => σ (T, c)).sum ≤ s := le_trans (Nat.le_add_right _ _) hs
  refine ⟨fun c hc => le_trans (List.le_sum_of_mem (List.mem_map_of_mem (f := fun c => σ (T, c)) hc)) hsum,
    le_trans (Nat.le_add_left _ _) hs, hD0, ?_, ?_⟩
  · rintro η ⟨hr, hU, hc⟩ hg
    obtain ⟨ρ, hρ, _, hρr, h1, _⟩ := h_mem_1036 η hg hr
    by_cases hgd : good ρ
    · obtain ⟨c, hc', hgx⟩ := hcs ρ hρ
      obtain ⟨x, -, -, hxr, hx1, -, wed_100⟩ := hgx hgd
      obtain ⟨τ, hτ⟩ := hiso x η hg hxr (filtered_model_lift_trans hx1 h1)
      exact hc c hc' (normalized_gap_basis_map_1 hD hV c hT' τ hτ wed_100)
    · obtain ⟨L, hL, coefficient_norm_4, -⟩ := h_le_973 ρ hρ
      obtain ⟨U, hU', eva_108⟩ := hU L hL
      exact eva_108 (lift_preserves_vanishing h1 U (coefficient_norm_4 ⟨hρr, hgd⟩ U hU'))
  · rintro x ⟨hx, eva_108⟩
    exact eva_108 (hDz x ((hB' x).1 hx))

end integral_valuation_implication

open integral_valuation_implication in
theorem integral_valuation_implication_holds : integral_valuation_implication := by
  intro hC hB h_loc_18780 hE hD hT nonvanishing_on_closed_ball_of_frequently h_loc_3361 hV h_le_3214 h_loc_15241 h_loc_10555 h_loc_21030
  obtain ⟨σ, h_cont_80, hσ⟩ := h_le_3214
  refine ⟨fun z => ∃ w : ChainParameterIdentities, valuation_sequence_condition_2 σ (z, w), re_pred_exists_valuation_sequence hC h_loc_18780 hD hT hE h_loc_3361 hV h_cont_80, fun N E T Q hT' => ⟨?_, ?_⟩⟩
  · rintro s ⟨w, hw⟩ G hG hnd x hx hr
    exact sound h_loc_18780 hB h_loc_10555 hσ hT' hw G hG hnd x hx hr
  · intro eva_108 hgen
    obtain ⟨w, hw⟩ := exists_field_model_of_saturation hC hD hT nonvanishing_on_closed_ball_of_frequently hV h_loc_15241 h_loc_21030 σ hT' eva_108 hgen
    exact ⟨_, fun s hs => ⟨w, hw s hs⟩⟩

end w_arith.SearchHeights_1
