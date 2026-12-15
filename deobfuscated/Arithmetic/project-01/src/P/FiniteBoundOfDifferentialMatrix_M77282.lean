import P.ExistsMultipleOfEigenvalueMem_M99354
import P.MapMemFiltrationOfWeightLe_M61738

set_option autoImplicit false

noncomputable section

open Filter Topology UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem finite_bound_of_differential_matrix : ExtendedDifferentialHypotheses → differential_regularity_condition → differential_extension_condition_4 → continuous_differential_condition_1 → lifted_basis_differential_height_condition := by
  intro h v2 v3 h_loc_6176 n V _ _ _ G Z₀ B _ _ _ O Z Φ μ 𝓢 hm t₀ ht₀ K₁ r b₁ h_arg_10168 v₀
  classical
  obtain ⟨K₀⟩ := (h.finite_witnesses_for_derivation_defect_drop n V G Z₀).1
  obtain ⟨K, rfl⟩ : ∃ K : ∀ t, ProjectiveImageCriterion G (Z t), K t₀ = K₁ :=
    ⟨Function.update (fun t => (h.finite_witnesses_for_derivation_defect_drop n V G (Z t)).1.some) t₀ K₁, Function.update_self ..⟩
  have hV := h.half_support_integral n Z₀ B O Z Φ μ 𝓢 hm
  have he : ∀ t, ∃ e : (K t).S →L[ℂ] K₀.S, ∀ ht : t ∈ O, projective_pullback_compatible K₀ (K t) (Φ ⟨t, ht⟩) e := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨e, he, -⟩ := h.BinaryPolynomial_1 n V G (Z t) (K t) Z₀ K₀ (Φ ⟨t, ht⟩) (hV ⟨t, ht⟩).1
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  have lie_bracket_eq_zero_of_ne : ∀ t, ∃ e : K₀.S →L[ℂ] (K t).S, ∀ ht : t ∈ O, projective_pullback_compatible (K t) K₀ (Φ ⟨t, ht⟩).symm e := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨e, he, -⟩ := h.BinaryPolynomial_1 n V G Z₀ K₀ (Z t) (K t) (Φ ⟨t, ht⟩).symm
        ((h.scaled_corrections_mem_valuation_subring n Z₀ (Z t) (Φ ⟨t, ht⟩)).1 (hV ⟨t, ht⟩).1).1
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose e he using he
  choose e' lie_bracket_eq_zero_of_ne using lie_bracket_eq_zero_of_ne
  have hp : ∀ t : O, projective_pullback_compatible K₀ (K t) (Φ t) (e t) ∧ projective_pullback_compatible (K t) K₀ (Φ t).symm (e' t) := fun t => ⟨he t t.2, lie_bracket_eq_zero_of_ne t t.2⟩
  have exists_integral_regular_representation : ∀ t, (K t).P.commuting_lefschetz_and_bounded_operators := fun t => ((h.finite_witnesses_for_derivation_defect_drop n V G (Z t)).2 (K t)).1
  obtain ⟨h_arg_10496, b₀, h_arg_9465⟩ := (h.finite_witnesses_for_derivation_defect_drop n V G Z₀).2 K₀
  have iso : ∀ t ∈ O, (K t).P.ContinuousOperatorIsomorphism K₀.P (e t) (e' t) := fun t ht =>
    (h.finite_place_chordal_distance_properties n V G (Z t) (K t) Z₀ K₀ (Φ ⟨t, ht⟩) (hV ⟨t, ht⟩).1 (e t) (e' t) (he t ht) (lie_bracket_eq_zero_of_ne t ht)).1
  have tr := fun t (ht : t ∈ O) (r : ℕ) (b : Fin r → Completion (K t).S) (fr : (K t).P.IntegralDifferentialBasis b) =>
    h.analytic_slice_decomposition (K t).S (K t).P K₀.S K₀.P (e t) (e' t) r K₀.exi_111 b b₀ (exists_integral_regular_representation t) h_arg_10496 (iso t ht) fr h_arg_9465
  have translated_coordinate_estimate := fun t (ht : t ∈ O) v => h.K1 n V G (Z t) (K t) (μ t v) ((hV ⟨t, ht⟩).2.1 v)
  obtain rfl : r = K₀.exi_111 := (tr t₀ ht₀ r b₁ h_arg_10168).1
  have hb : ∀ t, ∃ b : Fin K₀.exi_111 → Completion (K t).S, t ∈ O → (K t).P.IntegralDifferentialBasis b := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨-, b, fr⟩ := (h.finite_witnesses_for_derivation_defect_drop n V G (Z t)).2 (K t)
      have e1 := (tr t ht _ b fr).1
      generalize (K t).exi_111 = k at b fr e1
      subst e1
      exact ⟨b, fun _ => fr⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose b' fr' using hb
  obtain ⟨b, rfl, fr⟩ : ∃ b : ∀ t, Fin K₀.exi_111 → Completion (K t).S, b t₀ = b₁ ∧ ∀ t ∈ O, (K t).P.IntegralDifferentialBasis (b t) := by
    refine ⟨Function.update b' t₀ b₁, Function.update_self .., fun t ht => ?_⟩
    by_cases q : t = t₀
    · subst q
      rw [Function.update_self]
      exact h_arg_10168
    · rw [Function.update_of_ne q]
      exact fr' t ht
  have hx : ∀ t, ∃ l : B →ₗ[ℂ] (K t).S →L[ℂ] (K t).S, t ∈ O → ∀ v, l v = (K t).translated_coordinate_estimate (μ t v) := by
    intro t
    by_cases ht : t ∈ O
    · obtain ⟨l, hl⟩ := SmoothCoordinates.exists_linear_map_of_smul_add (fun v => (K t).translated_coordinate_estimate (μ t v)) fun a v w => by
        refine (h.ContinuousDifferentiation n V G (Z t) (K t)).2.1 _ _ fun s x => ?_
        have h1 := (translated_coordinate_estimate t ht v).1 s x
        have h2 := (translated_coordinate_estimate t ht w).1 s x
        have h3 := SmoothCoordinates.translated_coordinate_add_smul G a _ _ _ ((hV ⟨t, ht⟩).2.2 a v w x)
        dsimp only at h1 h2 h3 ⊢
        rw [h3, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add, map_smul, Pi.add_apply,
          Pi.smul_apply, h1, h2, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose l hl using hx
  have hθ : ∀ t ∈ O, ∀ v, (completion_tuple (b t) ∘ₗ l t) v = completion_tuple (b t) ((K t).translated_coordinate_estimate (μ t v)) := fun t ht v => by
    rw [LinearMap.comp_apply, hl t ht v]
  have pro_100 : HilbertFamilyComparison O (fun t => (K t).P) (fun t v => (K t).translated_coordinate_estimate (μ t v)) (fun t v => (K t).section_operator (μ t v)) K₀.P e e' :=
    ⟨hm.isOpen, h_arg_10496, fun t _ => exists_integral_regular_representation t, iso,
      fun t ht => h.height_condition_finitely_generated_subfield n V G (Z t) (K t) Z₀ K₀ (Φ ⟨t, ht⟩) (hV ⟨t, ht⟩).1 (e t) (e' t) (he t ht) (lie_bracket_eq_zero_of_ne t ht) (hm.cls ⟨t, ht⟩),
      v2 n V G Z₀ K₀ B O Z K Φ μ 𝓢 e e' hm hp, fun t ht v => (translated_coordinate_estimate t ht v).2.2.2.1, fun t ht v => (translated_coordinate_estimate t ht v).2.2.2.2.1,
      v3 n V G Z₀ K₀ B O Z K Φ μ 𝓢 e e' hm hp⟩
  have eve_101 := h.LocalCoordinates B K₀.S K₀.P O (fun t => (K t).S) (fun t => (K t).P) (fun t v => (K t).translated_coordinate_estimate (μ t v))
    (fun t v => (K t).section_operator (μ t v)) e e' K₀.exi_111 b b₀ pro_100 fr h_arg_9465 (fun t => completion_tuple (b t) ∘ₗ l t) hθ fun s hs =>
      ⟨‖LinearMap.toContinuousLinearMap (l s)‖, fun v => by
        have := (LinearMap.toContinuousLinearMap (l s)).le_opNorm v
        rwa [LinearMap.coe_toContinuousLinearMap', hl s hs v] at this⟩
  have w := eve_101.wt t₀ ht₀ v₀
  rw [hθ t₀ ht₀ v₀] at w
  exact w

end ProjectiveVarieties_1.centralizes_rational_vector
