import Mathlib
import P.AnalyticCriterionOfFieldTower_M84265
import P.ArithmeticPolynomialHypothesisHolds_M01882
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelGeometry.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem analytic_coordinates_on.exists_residue_linear_action {E d d' : Type} {D : Set E} {a : E → d → ℂ} (h : analytic_coordinates_on D a) {φ : d' → d}
    (hφ : Function.Injective φ) : analytic_coordinates_on D fun w k => a w (φ k) := fun P hP =>
  MvPolynomial.rename_injective φ hφ (by
    rw [map_zero]
    exact h _ fun w hw => by rw [MvPolynomial.eval_rename]; exact hP w hw)

theorem has_polynomial_relation_on.analytic_coordinates_of_reindex {E d d' : Type} {D : Set E} {a : E → d → ℂ} {f : E → ℂ} {φ : d' → d}
    (hφ : Function.Injective φ) (h : has_polynomial_relation_on D (fun w k => a w (φ k)) f) : has_polynomial_relation_on D a f := by
  obtain ⟨P, hP, h0⟩ := h
  refine ⟨P.map (MvPolynomial.rename φ).toRingHom,
    (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective φ hφ)).2 hP, fun w hw => ?_⟩
  have := h0 w hw
  unfold residue_weighted_subobject at this ⊢
  rw [Polynomial.map_map]
  convert this using 3
  ext <;> simp

theorem analytic_polynomial_continuity : continuous_chart_condition_2 := by
  intro field_tower_polynomial_criterion deriv_eq_sub_base_value analytic_criterion analytic_independence_condition_4 analytic_matrix_independence_1 dot_product_singleton_words ad_cube_apply_eq_ad_apply analytic_compatibility h_arg_10135 h_arg_4085 g M 𝒯 hL c₀ v1 wed_100 h0
  obtain ⟨L₁, W, coefficient_norm_4, hW, dif_105, h_loc_11455⟩ := analytic_independence_condition_4 g (fun i => ((c₀ i : ℕ) : ℚ) / M) v1 wed_100 h0
  obtain ⟨M₀, first_period_eq, h_loc_9611⟩ := field_tower_polynomial_criterion g
  have hk : 0 < M₀ * L₁ := Nat.mul_pos first_period_eq coefficient_norm_4
  obtain ⟨h_arg_14064, hL'⟩ := h_loc_9611 (M * (M₀ * L₁)) (Nat.mul_pos hL.1 hk) ⟨M * L₁, by ring⟩
  let up : FiniteRelationWitnesses g M → FiniteRelationWitnesses g (M * (M₀ * L₁)) := fun c i => ⟨c i * (M₀ * L₁), Nat.mul_lt_mul_of_pos_right (c i).2 hk⟩
  have height_linear_forms_le : ∀ τ c, number_field_evaluation_estimate (M * (M₀ * L₁)) τ (up c) = number_field_evaluation_estimate M τ c := fun τ c => by
    unfold number_field_evaluation_estimate
    congr 1
    funext i
    have : ((M₀ * L₁ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    simp only [up]
    rw [Nat.cast_mul, Nat.cast_mul M, mul_div_mul_right _ _ this]
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := id hL'
  obtain ⟨T, hT, hχ⟩ := hB.exists_bounded_eliminant_of_invariant_family _ wed_100
  obtain ⟨U, hU⟩ := dot_product_singleton_words g _ h_arg_14064 hL' (up c₀) T hT
  obtain ⟨f, hf⟩ := ad_cube_apply_eq_ad_apply g M 𝒯 hL c₀ v1 wed_100 h0
  obtain ⟨𝓜, hM, orbit_height, hinv⟩ := analytic_compatibility g _ h_arg_14064 hL' (up c₀) T hT U hU fun p => up (f p)
  obtain ⟨n, hn, hw⟩ := analytic_matrix_independence_1 g _ h_arg_14064 hL'
  obtain ⟨hΓ, h_mem_2487, hx⟩ := hU
  have hxr : ∀ v p, U.x v (some (up (f p))) = tangent_minor_cross_identity M c₀ (sym v) (f p) := fun v p => by
    rw [hx]
    simp only [invariant_form_coefficient, Option.elim, tangent_minor_cross_identity, height_linear_forms_le]
  have hmem : ∀ v ∈ U.Ω, v ∈ weight_submonoid g ∧ number_field_evaluation_estimate M (sym v) c₀ ≠ 0 := fun v h => by
    rw [h_mem_2487] at h
    exact ⟨h.1, height_linear_forms_le _ _ ▸ h.2.1⟩
  have hv1 : v1 ∈ U.Ω := by
    rw [h_mem_2487]
    exact ⟨wed_100, by rw [height_linear_forms_le]; exact h0, hχ⟩
  simp only [height_linear_forms_le] at hinv
  obtain ⟨X, G, hF⟩ := h_arg_10135 g _ U _ 𝓜 hM v1 hv1 (fun v => (number_field_evaluation_estimate M (sym v) c₀)⁻¹ • W v)
    (fun v => (number_field_evaluation_estimate M (sym v) c₀)⁻¹ ^ (2 * n)) n hn (fun i j => 𝓜.mul_mem hinv (orbit_height _ (hW i j)))
    (𝓜.pow_mem hinv _) (by rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) dif_105)
    (pow_ne_zero _ (inv_ne_zero h0)) (fun γ hγ => by
      have hγ' : γ ∈ trace_span_of_paired_scalars g (M * (M₀ * L₁)) := hΓ ▸ hγ
      have hd : ((2 * L₁ : ℕ) : ℤ) ∣ ((2 * (M * (M₀ * L₁)) : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.2 ⟨M * M₀, by ring⟩
      obtain ⟨ε, hε, hl⟩ := h_loc_11455 γ ((hB.symplectic_phase_eq γ hγ').imp (fun h i j => hd.trans (h i j)) fun h i j => hd.trans (h i j))
      refine ⟨ε, hε, fun v wed_100 => ?_⟩
      obtain ⟨h1, h2⟩ := hmem v wed_100
      have h3 := (hmem _ (U.der_100 γ hγ v wed_100).1).2
      have h4 : number_field_evaluation_estimate M (sym v) c₀ • W (act_on_analytic_coordinates γ v) =
        (ε * number_field_evaluation_estimate M (sym (act_on_analytic_coordinates γ v)) c₀) • (den γ.1 (sym v) * W v) := hl v h1
      constructor
      · rw [show W (act_on_analytic_coordinates γ v) = (number_field_evaluation_estimate M (sym v) c₀)⁻¹ • number_field_evaluation_estimate M (sym v) c₀ • W (act_on_analytic_coordinates γ v) from
          (inv_smul_smul₀ h2 _).symm, h4, Matrix.mul_smul, smul_smul, smul_smul, smul_smul]
        congr 1
        field_simp
      · have h5 := hw γ hγ' _ h1 (up c₀)
        rw [height_linear_forms_le, height_linear_forms_le, ← ((analytic_criterion g v).2 γ (U.valuation_compatibility_holds_2 γ hγ v wed_100)).2.1] at h5
        have abv_100 := U.valuation_compatibility_holds_2 γ hγ v wed_100
        rw [inv_pow, inv_pow, h5]
        field_simp)
  obtain ⟨C, hC, -⟩ := h_arg_4085 g _ U _ 𝓜 hM v1 hv1 (by simpa only [hxr] using hf) X G hF
  exact ⟨_, U, C, f, fun v h => (hmem v h).1, fun v p => by rw [hC]; exact hxr v p⟩

theorem coordinate_composition_expansion {g : ℕ} (τ : WittCoordinateLift g) : dist_le_of_approximates_linear τ = pp (coordinate_relation_set τ) := by
  unfold dist_le_of_approximates_linear pp
  rw [add_comm]
  rfl

theorem card_le_of_local_family_growth {ι κ : Type} (s : Finset ι) (F : ℂ → ι → ℂ) (hF : complex_family_condition_1 0 fun u (i : s) => F u i.1)
    (t : Finset ι) (ht : t ⊆ s) (r : ℕ) (f : ℂ → κ → ℂ) (hr : complex_family_growth r f)
    (h : ∀ i ∈ t, ∃ k, ∀ u ∈ ball (0 : ℂ) 1, F u i = f u k) : t.card ≤ r := by
  by_contra hc
  obtain ⟨e⟩ : Nonempty (Fin (r + 1) ↪ t) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  choose k hk using h
  obtain ⟨P, hP, h0⟩ := hr fun i => k _ (e i).2
  let φ : Fin (r + 1) → s := fun i => ⟨(e i).1, ht (e i).2⟩
  have hφ : Function.Injective φ := fun i j hij => e.injective (Subtype.ext (congrArg (fun x : s => x.1) hij))
  refine hP (MvPolynomial.rename_injective φ hφ ?_)
  rw [map_zero]
  refine hF _ (Filter.mem_of_superset (ball_mem_nhds 0 one_pos) fun u hu => ?_)
  have := h0 u hu
  simp only [← hk _ _ u hu] at this
  show MvPolynomial.eval _ _ = 0
  rw [MvPolynomial.eval_rename]
  exact this

theorem analytic_continuity_condition_holds_1 : admissible_forms_of_analytic_hypotheses := by
  intro field_tower_polynomial_criterion deriv_eq_sub_base_value analytic_extension_condition_73 matrix_submodule_bound_combined conn analytic_condition_of_core_2 g
  classical
  obtain ⟨M₀, first_period_eq, h_loc_9611⟩ := field_tower_polynomial_criterion g
  refine ⟨M₀, first_period_eq, fun M hM hd τ c₀ ⟨integral_of_derivation_valuation_bounds, hs, t1, mem_base_of_mem_dvr_localizations, eva_108⟩ h0 => ?_⟩
  obtain ⟨𝒯, hL⟩ := h_loc_9611 M hM hd
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (scalar_tower_polynomial_comparison (τ t)) = τ t := fun t ht => (deriv_eq_sub_base_value g).1 _ (hs t ht)
  have hH : ∀ t ∈ ball (0 : ℂ) 1, scalar_tower_polynomial_comparison (τ t) ∈ weight_submonoid g := fun t ht => by
    show sym _ ∈ exi_130 g
    rw [hsym t ht]
    exact hs t ht
  have blo_104 : ∀ t ∈ ball (0 : ℂ) 1, lift_paired_indices (scalar_tower_polynomial_comparison (τ t)) = complex_of_rooted_direction_system (τ t) := fun t ht => by
    unfold lift_paired_indices
    rw [hsym t ht]
    rfl
  have han : AnalyticOnNhd ℂ (fun t => scalar_tower_polynomial_comparison (τ t)) (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (integral_of_derivation_valuation_bounds p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨L, U, C, f, hU, hx⟩ := conn g M 𝒯 hL c₀ (scalar_tower_polynomial_comparison (τ 0)) (hH 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  obtain ⟨𝔫, commuting_matrix_polynomial_relation, h_loc_12790, exi_115, s, hind, hdim⟩ := analytic_condition_of_core_2 g _ U (fun t => scalar_tower_polynomial_comparison (τ t)) C hU (han 0 hz) (fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h mem_base_of_mem_dvr_localizations
    exact eva_108 (by rw [← hsym _ mem_base_of_mem_dvr_localizations, ← hsym _ hz]; exact congrArg sym this))
  have h3 := matrix_submodule_bound_combined g _ _ _ (convex_ball _ _).isPreconnected han hH 0 hz h_loc_12790 (analytic_extension_condition_73 g 𝔫).1 exi_115
  refine ⟨𝔫, ⟨hs 0 hz, commuting_matrix_polynomial_relation, fun A hA => ?_⟩, fun t ht => ⟨hs t ht, ?_⟩, fun a b ha hb => ?_⟩
  · rw [← blo_104 0 hz]
    exact h_loc_12790 _ (Submodule.subset_span ⟨A, hA, rfl⟩)
  · rw [← blo_104 0 hz, ← blo_104 t ht]
    exact (h3 t ht).2.1
  · have h1 := card_le_of_local_family_growth s _ hind (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a _ ha (by
      rintro (p | p) hp
      · exact ⟨p.1, fun u _ => rfl⟩
      · simp at hp)
    have h2 := card_le_of_local_family_growth s _ hind (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
      rintro (p | p) hp
      · simp at hp
      · exact ⟨f p, fun u hu => by simp only [Sum.elim_inr, hx, hsym u hu]⟩)
    have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
    have h5 : pp (lift_paired_indices (scalar_tower_polynomial_comparison (τ 0))) = dist_le_of_approximates_linear (τ 0) := by rw [coordinate_composition_expansion, lift_paired_indices, hsym 0 hz]
    unfold dyadic_quadratic_valuation_bound derivation_residue_set
    rw [← h5]
    beta_reduce at hdim
    omega

end SiegelGeometry.holds_for_admissible_forms
