import Mathlib
import P.EquivariantCoordinateAlgebra_M59757
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric

variable {g : ℕ}

private theorem eliminant_scale (M : ℕ) (T : Finset (FiniteRelationWitnesses g M)) (τ τ' : WittCoordinateLift g) (s : ℂ)
    (h : number_field_evaluation_estimate M τ' = s • number_field_evaluation_estimate M τ) : exists_bounded_eliminant_of_invariant_family M T τ' = s ^ T.card * exists_bounded_eliminant_of_invariant_family M T τ := by
  unfold exists_bounded_eliminant_of_invariant_family
  rw [h]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const]

private theorem symmetric_evaluation_on_weight_submonoid (analytic_independence_3 : analytic_independence_condition_2) (M : ℕ) (c : FiniteRelationWitnesses g M) :
    AnalyticOnNhd ℂ (fun v : invariant_forms_submodule g => number_field_evaluation_estimate M (sym v) c) (weight_submonoid g) :=
  (analytic_independence_3 g fun i => ((c i : ℕ) : ℚ) / M).1.1

private theorem analytic_theta_sym (analytic_independence_3 : analytic_independence_condition_2) (M : ℕ) (T : Finset (FiniteRelationWitnesses g M)) :
    AnalyticOnNhd ℂ (fun v : invariant_forms_submodule g => exists_bounded_eliminant_of_invariant_family M T (sym v)) (weight_submonoid g) := fun v wed_100 => by
  unfold exists_bounded_eliminant_of_invariant_family
  exact Finset.analyticAt_fun_prod T fun c _ => symmetric_evaluation_on_weight_submonoid analytic_independence_3 M c v wed_100

private theorem theta_evaluation_weight_bound (analytic_independence_3 : analytic_independence_condition_2) (M : ℕ) :
    ContinuousOn (fun v : invariant_forms_submodule g => number_field_evaluation_estimate M (sym v)) (weight_submonoid g) :=
  continuousOn_pi.2 fun c => (symmetric_evaluation_on_weight_submonoid analytic_independence_3 M c).continuousOn

private theorem continuous_scalar_tower_polynomial_comparison : Continuous (scalar_tower_polynomial_comparison (g := g)) := by
  unfold scalar_tower_polynomial_comparison
  fun_prop

theorem prime_nonneg_real_criterion : lie_word_functionals_of_exponents := by
  intro a2 loc deriv_eq_sub_base_value analytic_criterion tensor_valuation_bound analytic_independence_3 ad_cube_apply_eq_ad_apply g M 𝒯 hL c₀ T hT
  have hcard : T.card = 4 ^ g := by
    obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := id hL
    exact hB.card T hT
  refine ⟨⟨trace_span_of_paired_scalars g M, characteristic_locus M c₀ T, invariant_form_coefficient M c₀ T, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · have h1 := (symmetric_evaluation_on_weight_submonoid analytic_independence_3 M c₀).continuousOn
    have h2 := (analytic_theta_sym analytic_independence_3 M T).continuousOn
    have h := (h1.mul h2).isOpen_inter_preimage (tensor_valuation_bound g).1 (isOpen_compl_singleton (x := (0 : ℂ)))
    convert h using 1
    ext v
    simp only [characteristic_locus, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_singleton_iff,
      Pi.mul_apply, mul_ne_zero_iff]
  · intro γ _ v wed_100
    exact ((deriv_eq_sub_base_value g).2.2.2 γ v wed_100.1).1
  · intro γ hγ v wed_100
    obtain ⟨h_mem_40, h0, hχ⟩ := wed_100
    have hd := (deriv_eq_sub_base_value g).2.2.2 γ v h_mem_40
    have hsym : sym (act_on_analytic_coordinates γ v) = arithmeticAction_1 γ.1 (sym v) := ((analytic_criterion g v).2 γ hd.1).2.1
    obtain ⟨s, hs, intermediate_field_valuation_condition_holds_3⟩ := ((a2 g M 𝒯 hL).1 γ).1 hγ (sym v) h_mem_40
    have hn : number_field_evaluation_estimate M (sym (act_on_analytic_coordinates γ v)) = s • number_field_evaluation_estimate M (sym v) := by rw [hsym, intermediate_field_valuation_condition_holds_3]
    have hχ' := eliminant_scale M T _ _ s hn
    have hc0 : number_field_evaluation_estimate M (sym (act_on_analytic_coordinates γ v)) c₀ = s * number_field_evaluation_estimate M (sym v) c₀ := by rw [hn]; rfl
    refine ⟨⟨hd.2.1, ?_, ?_⟩, ?_⟩
    · rw [hc0]; exact mul_ne_zero hs h0
    · rw [hχ']; exact mul_ne_zero (pow_ne_zero _ hs) hχ
    · funext j
      cases j with
      | none =>
        simp only [invariant_form_coefficient, Option.elim, hc0, hχ', hcard]
        rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ hs)]
      | some c =>
        simp only [invariant_form_coefficient, Option.elim, tangent_minor_cross_identity, hn, Pi.smul_apply, smul_eq_mul]
        rw [mul_div_mul_left _ _ hs]
  · intro v wed_100
    obtain ⟨h_mem_40, h0, hχ⟩ := wed_100
    rw [analyticAt_pi_iff]
    intro j
    cases j with
    | none =>
      exact ((symmetric_evaluation_on_weight_submonoid analytic_independence_3 M c₀ v h_mem_40).pow _).div (analytic_theta_sym analytic_independence_3 M T v h_mem_40) hχ
    | some c =>
      exact (symmetric_evaluation_on_weight_submonoid analytic_independence_3 M c v h_mem_40).div (symmetric_evaluation_on_weight_submonoid analytic_independence_3 M c₀ v h_mem_40) h0
  · intro v wed_100
    obtain ⟨f, hf⟩ := ad_cube_apply_eq_ad_apply g M 𝒯 hL c₀ v wed_100.1 wed_100.2.1
    exact ⟨fun p => some (f p), hf⟩
  · intro K hK
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
    set R : ℝ := max R₀ 1
    have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
    obtain ⟨K₀, h_subset_28, h_arg_815, hK₀⟩ := loc g M 𝒯 hL (R ^ (4 ^ g + 1))⁻¹ (by positivity)
    have hS : IsCompact (scalar_tower_polynomial_comparison '' K₀) := h_arg_815.image continuous_scalar_tower_polynomial_comparison
    have h_loc_3168 : scalar_tower_polynomial_comparison '' K₀ ⊆ weight_submonoid g := by
      rintro _ ⟨τ, hτ, rfl⟩
      show sym (scalar_tower_polynomial_comparison τ) ∈ exi_130 g
      rw [(deriv_eq_sub_base_value g).1 τ (h_subset_28 hτ)]
      exact h_subset_28 hτ
    let F : invariant_forms_submodule g → ℝ := fun w => (R * ‖number_field_evaluation_estimate M (sym w) c₀‖ - ‖number_field_evaluation_estimate M (sym w)‖) ⊓
      (R * ‖exists_bounded_eliminant_of_invariant_family M T (sym w)‖ - ‖number_field_evaluation_estimate M (sym w) c₀‖ ^ 4 ^ g)
    have hF : ContinuousOn F (weight_submonoid g) := by
      have h1 := (symmetric_evaluation_on_weight_submonoid analytic_independence_3 M c₀).continuousOn
      have h2 := (analytic_theta_sym analytic_independence_3 M T).continuousOn
      have h3 := theta_evaluation_weight_bound analytic_independence_3 M (g := g)
      exact ContinuousOn.inf ((continuousOn_const.mul h1.norm).sub h3.norm)
        ((continuousOn_const.mul h2.norm).sub (h1.norm.pow _))
    refine ⟨scalar_tower_polynomial_comparison '' K₀ ∩ F ⁻¹' Set.Ici 0, ?_, ?_, ?_⟩
    · rintro w ⟨hw, h_loc_4252⟩
      have hwH := h_loc_3168 hw
      simp only [F, Set.mem_preimage, Set.mem_Ici, le_inf_iff, sub_nonneg] at h_loc_4252
      obtain ⟨hθ, hχ⟩ := h_loc_4252
      have eva_108 : number_field_evaluation_estimate M (sym w) ≠ 0 := (a2 g M 𝒯 hL).2.2.2.1 (sym w) hwH
      have h0 : number_field_evaluation_estimate M (sym w) c₀ ≠ 0 := by
        intro h
        rw [h, norm_zero, mul_zero] at hθ
        exact eva_108 (norm_le_zero_iff.1 hθ)
      refine ⟨hwH, h0, fun h => ?_⟩
      rw [h, norm_zero, mul_zero] at hχ
      have hz : ‖number_field_evaluation_estimate M (sym w) c₀‖ ^ 4 ^ g = 0 := le_antisymm hχ (by positivity)
      exact h0 (norm_eq_zero.1 ((pow_eq_zero_iff').1 hz).1)
    · exact hS.of_isClosed_subset
        (ContinuousOn.preimage_isClosed_of_isClosed (hF.mono h_loc_3168) hS.isClosed isClosed_Ici)
        Set.inter_subset_left
    · intro v wed_100 hxK
      obtain ⟨h_mem_40, h0, hχ⟩ := wed_100
      have hb : ∀ j, ‖invariant_form_coefficient M c₀ T v j‖ ≤ R := fun j =>
        (norm_le_pi_norm _ j).trans ((hR₀ _ hxK).trans (le_max_left _ _))
      have hθ : ‖number_field_evaluation_estimate M (sym v)‖ ≤ R * ‖number_field_evaluation_estimate M (sym v) c₀‖ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_
        have := hb (some c)
        simp only [invariant_form_coefficient, Option.elim, tangent_minor_cross_identity, norm_div] at this
        rwa [div_le_iff₀ (norm_pos_iff.2 h0)] at this
      have h_le_6613 : ‖number_field_evaluation_estimate M (sym v) c₀‖ ^ 4 ^ g ≤ R * ‖exists_bounded_eliminant_of_invariant_family M T (sym v)‖ := by
        have := hb none
        simp only [invariant_form_coefficient, Option.elim, norm_div, norm_pow] at this
        rwa [div_le_iff₀ (norm_pos_iff.2 hχ)] at this
      have hε : (R ^ (4 ^ g + 1))⁻¹ * ‖number_field_evaluation_estimate M (sym v)‖ ^ 4 ^ g ≤ ‖exists_bounded_eliminant_of_invariant_family M T (sym v)‖ := by
        rw [inv_mul_le_iff₀ (by positivity)]
        calc ‖number_field_evaluation_estimate M (sym v)‖ ^ 4 ^ g ≤ (R * ‖number_field_evaluation_estimate M (sym v) c₀‖) ^ 4 ^ g :=
              pow_le_pow_left₀ (norm_nonneg _) hθ _
          _ = R ^ 4 ^ g * ‖number_field_evaluation_estimate M (sym v) c₀‖ ^ 4 ^ g := mul_pow _ _ _
          _ ≤ R ^ 4 ^ g * (R * ‖exists_bounded_eliminant_of_invariant_family M T (sym v)‖) :=
              mul_le_mul_of_nonneg_left h_le_6613 (by positivity)
          _ = R ^ (4 ^ g + 1) * ‖exists_bounded_eliminant_of_invariant_family M T (sym v)‖ := by ring
      obtain ⟨γ, hγ, τ', h_arg_3082, hτ⟩ := hK₀ T hT (sym v) h_mem_40 hε
      have h_loc_15286 := h_subset_28 h_arg_3082
      have hw : sym (scalar_tower_polynomial_comparison τ') = τ' := (deriv_eq_sub_base_value g).1 τ' h_loc_15286
      have hwH : scalar_tower_polynomial_comparison τ' ∈ weight_submonoid g := by
        show sym (scalar_tower_polynomial_comparison τ') ∈ exi_130 g
        rw [hw]
        exact h_loc_15286
      have hact : act_on_analytic_coordinates γ (scalar_tower_polynomial_comparison τ') = v := by
        unfold act_on_analytic_coordinates
        rw [hw, ← hτ]
        exact ((deriv_eq_sub_base_value g).2.1 v).1
      refine ⟨γ⁻¹, inv_mem hγ, ?_⟩
      have hinv : act_on_analytic_coordinates γ⁻¹ v = scalar_tower_polynomial_comparison τ' := by
        rw [← hact, ← ((deriv_eq_sub_base_value g).2.2.2 γ (scalar_tower_polynomial_comparison τ') hwH).2.2.2 γ⁻¹, inv_mul_cancel, (deriv_eq_sub_base_value g).2.2.1 _ hwH]
      rw [hinv]
      obtain ⟨s, hs, intermediate_field_valuation_condition_holds_3⟩ := ((a2 g M 𝒯 hL).1 γ).1 hγ τ' h_loc_15286
      rw [← hτ] at intermediate_field_valuation_condition_holds_3
      have hχs := eliminant_scale M T _ _ s intermediate_field_valuation_condition_holds_3
      have hs0 : 0 < ‖s‖ := norm_pos_iff.2 hs
      refine ⟨⟨τ', h_arg_3082, rfl⟩, ?_⟩
      simp only [F, Set.mem_preimage, Set.mem_Ici, le_inf_iff, sub_nonneg]
      rw [hw]
      rw [intermediate_field_valuation_condition_holds_3, norm_smul, Pi.smul_apply, smul_eq_mul, norm_mul] at hθ
      rw [intermediate_field_valuation_condition_holds_3, hχs, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_pow, hcard, mul_pow] at h_le_6613
      constructor
      · refine le_of_mul_le_mul_left ?_ hs0
        calc ‖s‖ * ‖number_field_evaluation_estimate M τ'‖ ≤ R * (‖s‖ * ‖number_field_evaluation_estimate M τ' c₀‖) := hθ
          _ = ‖s‖ * (R * ‖number_field_evaluation_estimate M τ' c₀‖) := by ring
      · refine le_of_mul_le_mul_left ?_ (pow_pos hs0 (4 ^ g))
        calc ‖s‖ ^ 4 ^ g * ‖number_field_evaluation_estimate M τ' c₀‖ ^ 4 ^ g ≤ R * (‖s‖ ^ 4 ^ g * ‖exists_bounded_eliminant_of_invariant_family M T τ'‖) := h_le_6613
          _ = ‖s‖ ^ 4 ^ g * (R * ‖exists_bounded_eliminant_of_invariant_family M T τ'‖) := by ring

end SiegelGeometry.holds_for_admissible_forms
