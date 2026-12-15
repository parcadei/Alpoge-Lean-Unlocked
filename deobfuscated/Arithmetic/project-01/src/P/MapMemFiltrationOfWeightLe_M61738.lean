import P.IsIntegralOfPrimeLocalTests_M62199

set_option autoImplicit false

noncomputable section

open Filter Topology UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace

namespace ProjectiveVarieties_1.centralizes_rational_vector

namespace SmoothCoordinates

theorem mono {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {n r : ℕ} {O : Set B}
    {θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ} {H H' : B → Set (B → Fin r → ℂ)} (h : CommutingNilpotentFamily n r O θ H)
    (hs : ∀ s ∈ O, H' s ⊆ H s) : CommutingNilpotentFamily n r O θ H' := by
  refine ⟨h.isOpen, h.comm, h.nil, h.transfer_invariant_valuation_predicate, fun s hO => ?_⟩
  obtain ⟨C, A, Y, h1, h2, h3, h4, h5, abv_100⟩ := h.frame s hO
  exact ⟨C, A, Y, h1, h2, h3, h4, h5, fun Ω h_mem_2487 => abv_100 Ω (hs s hO h_mem_2487)⟩

theorem translated_coordinate_add_smul {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ExteriorOperatorData n V) (a : ℂ)
    (X Y Z : E n →L[ℝ] E n) (h : dist_le_of_approximates_linear Z = a • dist_le_of_approximates_linear X + dist_le_of_approximates_linear Y) : G.translated_coordinate_estimate Z = a • G.translated_coordinate_estimate X + G.translated_coordinate_estimate Y := by
  unfold ExteriorOperatorData.translated_coordinate_estimate
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : derivation_eq_on_transcendence_basis j ∘L dist_le_of_approximates_linear Z = a • (derivation_eq_on_transcendence_basis j ∘L dist_le_of_approximates_linear X) + derivation_eq_on_transcendence_basis j ∘L dist_le_of_approximates_linear Y := by
    rw [h]
    exact ContinuousLinearMap.ext fun y => rfl
  rw [this, map_add, map_smul, add_mul, smul_mul_assoc]

theorem map_mem_filtration_of_weight_le {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] (P : ComplexOperatorData S) : P.T ∈ P.hypersurface_bound_of_jacobian := by
  have h : ∀ y ∈ ({P.N, P.L, P.Λ} : Set (S →L[ℂ] S)), y ∈ P.hypersurface_bound_of_jacobian := fun y hy => Algebra.subset_adjoin hy
  exact P.hypersurface_bound_of_jacobian.add_mem (h _ (by simp)) (P.hypersurface_bound_of_jacobian.smul_mem (P.hypersurface_bound_of_jacobian.sub_mem (h _ (by simp)) (h _ (by simp))) _)

theorem exists_linear_map_of_smul_add {B F : Type} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F] (f : B → F)
    (h : ∀ (a : ℂ) v w, f (a • v + w) = a • f v + f w) : ∃ l : B →ₗ[ℂ] F, ∀ v, l v = f v := by
  have h0 : f 0 = 0 := by
    have := h 1 0 0
    simpa using this
  refine ⟨⟨⟨f, fun v w => ?_⟩, fun a v => ?_⟩, fun _ => rfl⟩
  · simpa using h 1 v w
  · simpa [h0] using h a v 0

theorem differentiable_at_coordinates {B S : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    {r : ℕ} (b : Fin r → Completion S) (f : B → S) (t : B) (h : DifferentiableAt ℂ f t) :
    DifferentiableAt ℂ (fun t => co b (f t : Completion S)) t := by
  refine differentiableAt_pi.2 fun i => ?_
  exact ((innerSL ℂ (b i)).comp (Completion.toComplL : S →L[ℂ] Completion S)).differentiableAt.comp t h

theorem completion_coordinate_smul {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {r : ℕ} (b : Fin r → Completion S) (c : ℂ)
    (s : S) : co b ((c • s : S) : Completion S) = c • co b (s : Completion S) := by
  funext i
  simp [co, Completion.coe_smul, inner_smul_right]

end SmoothCoordinates

theorem finite_matrix_of_extended_differential : ExtendedDifferentialHypotheses → differential_regularity_condition → differential_extension_condition_4 → smooth_coordinate_condition_1 → continuous_differential_condition_1 := by
  intro h v2 v3 le_mul_pow_succ_of_div_le n V _ _ _ G Z₀ K₀ B _ _ _ O Z K Φ μ 𝓢 hm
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
  refine ⟨fun t ht => ⟨?_, (hV ⟨t, ht⟩).2.1⟩, fun r b fr => ?_⟩
  · obtain ⟨-, b, fr⟩ := (h.finite_witnesses_for_derivation_defect_drop n V G (Z t)).2 (K t)
    exact (tr t ht _ b fr).1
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
  refine ⟨fun t => completion_tuple (b t) ∘ₗ l t, hθ, ?_⟩
  rcases O.eq_empty_or_nonempty with hO | ⟨t₀, ht₀⟩
  · have no : ∀ t, t ∉ O := fun t => by simp [hO]
    exact ⟨hm.isOpen, fun t ht => absurd ht (no t), fun t ht => absurd ht (no t), fun t ht => absurd ht (no t),
      fun t ht => absurd ht (no t)⟩
  obtain rfl : r = K₀.exi_111 := (tr t₀ ht₀ r (b t₀) (fr t₀ ht₀)).1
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
  refine SmoothCoordinates.mono (h.local_section_differentiability_condition B n K₀.exi_111 O _ _ _ _ eve_101) ?_
  rintro s hs x ⟨Ω, h_mem_2487, rfl⟩
  have top := fun t (ht : t ∈ O) => h.DifferentiableMaps_2 n V G (Z t) (K t) (Ω t) (hm.top Ω h_mem_2487 t ht)
  have hO : ∀ᶠ t in 𝓝 s, t ∈ O := hm.isOpen.mem_nhds hs
  refine ⟨hO.mono fun t ht => ?_, hO.mono fun t ht => ?_⟩
  · have h1 := ((h.number_field_dedekind_domain_condition_1 (K t).S (K t).P (exists_integral_regular_representation t) _ (b t) (fr t ht)).2.2.1 _ (SmoothCoordinates.map_mem_filtration_of_weight_le (K t).P)).2
      (((K t).top (Ω t) : (K t).S) : Completion (K t).S)
    have h2 : (K t).P.T.completion (((K t).top (Ω t) : (K t).S) : Completion (K t).S) =
        (((n : ℂ) • (K t).top (Ω t) : (K t).S) : Completion (K t).S) := by
      rw [← (top t ht).2.2.2.1]
      simp
    rw [h2, SmoothCoordinates.completion_coordinate_smul] at h1
    exact h1.symm
  · have h_loc_12522 : O ∈ 𝓝 t := hm.isOpen.mem_nhds ht
    have h1 := SmoothCoordinates.differentiable_at_coordinates b₀ _ t ((le_mul_pow_succ_of_div_le n V G Z₀ K₀ B O Z K Φ μ 𝓢 e e' hm hp Ω h_mem_2487).differentiableAt h_loc_12522)
    refine h1.congr_of_eventuallyEq (Filter.eventually_of_mem h_loc_12522 fun u hu => ?_)
    exact ((tr u hu _ (b u) (fr u hu)).2.2.2.2.1 _ (top u hu).2.1).symm

end ProjectiveVarieties_1.centralizes_rational_vector
