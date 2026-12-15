import P.IsIntegralOfPrimeLocalTests_M62199
set_option autoImplicit false

noncomputable section
open Filter Topology

namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace finite_place_chordal_distance_properties
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {G : ExteriorOperatorData n V} {Z₀ Z : CompactChartedSpace n}

theorem section_transport_symm_transport (Φ : Z₀.M ≃ₜ Z.M) (c : AnalyticLocalSection n Z.M) : adjoin_generator_comparison Φ.symm (adjoin_generator_comparison Φ c) = c :=
  OpenPartialHomeomorph.ext _ _ (fun x => congrArg c (Φ.apply_symm_apply x)) (fun y => Φ.apply_symm_apply (c.symm y))
    (Set.ext fun x => ⟨fun h => Φ.apply_symm_apply x ▸ h.2.2, fun h => ⟨trivial, trivial, by
      show Φ (Φ.symm x) ∈ c.source
      rwa [Φ.apply_symm_apply]⟩⟩)

theorem rational_bound_of_scaled_adjoint_pair (Φ : Z₀.M ≃ₜ Z.M) {c : AnalyticLocalSection n Z.M} {x : Z₀.M} (h : Φ x ∈ c.source) : x ∈ (adjoin_generator_comparison Φ c).source := ⟨trivial, h⟩
theorem exists_siegel_step_lift (Φ : Z₀.M ≃ₜ Z.M) {c : AnalyticLocalSection n Z.M} {y : E n} (h : y ∈ c.target) : y ∈ (adjoin_generator_comparison Φ c).target := ⟨h, trivial⟩

theorem section_eq_of_local_eq (C : DifferentialHypotheses) (K : ProjectiveImageCriterion G Z) {s s' : K.S}
    (h : ∀ x, ∃ c, is_regular_section c ∧ x ∈ c.source ∧ G.rep (K.ι s) c (c x) = G.rep (K.ι s') c (c x)) : s = s' :=
  K.inj (funext fun x => by
    obtain ⟨c, hc, hx, e⟩ := h x
    rw [(((C.D2 n V G Z).1 (K.ι s) x).2 c hc hx).1, (((C.D2 n V G Z).1 (K.ι s') x).2 c hc hx).1, e])

theorem eq_of_generator_rep_eq (C : DifferentialHypotheses) (K₀ : ProjectiveImageCriterion G Z₀) {Φ : Z₀.M ≃ₜ Z.M} (hΦ : chart_homeomorphism_compatible Φ) {s s' : K₀.S}
    (h : ∀ c, is_regular_section c → ∀ y ∈ c.target, G.rep (K₀.ι s) (adjoin_generator_comparison Φ c) y = G.rep (K₀.ι s') (adjoin_generator_comparison Φ c) y) : s = s' :=
  section_eq_of_local_eq C K₀ fun x => ⟨_, hΦ (Φ x), rational_bound_of_scaled_adjoint_pair Φ (mem_chart_source _ _),
    h _ ((C.D1 n Z).1 _ (Z.integral_of_derivation_valuation_bounds (Φ x))).1 _ (mem_chart_target _ _)⟩

theorem left (C : DifferentialHypotheses) {K₀ : ProjectiveImageCriterion G Z₀} {K : ProjectiveImageCriterion G Z} {Φ : Z₀.M ≃ₜ Z.M} (hΦ : chart_homeomorphism_compatible Φ) {e : K.S →L[ℂ] K₀.S}
    {e' : K₀.S →L[ℂ] K.S} (he : projective_pullback_compatible K₀ K Φ e) (lie_bracket_eq_zero_of_ne : projective_pullback_compatible K K₀ Φ.symm e') (u : K.S) : e' (e u) = u :=
  section_eq_of_local_eq C K fun z => by
    have hc := ((C.D1 n Z).1 _ (Z.integral_of_derivation_valuation_bounds z)).1
    have h := lie_bracket_eq_zero_of_ne _ (hΦ z) (e u) _ (exists_siegel_step_lift Φ (mem_chart_target (E n) z))
    rw [section_transport_symm_transport, he _ hc u _ (mem_chart_target (E n) z)] at h
    exact ⟨_, hc, mem_chart_source _ _, h⟩

theorem rep_apply_of_differential_action (C : DifferentialHypotheses) {K : ProjectiveImageCriterion G Z} {X : K.S →L[ℂ] K.S} {a : Z.M → V →L[ℂ] V} (h : K.ContinuousAutomorphismLift X a) {c : AnalyticLocalSection n Z.M}
    (hc : is_regular_section c) {y : E n} (hy : y ∈ c.target) (s : K.S) : G.rep (K.ι (X s)) c y = G.section_operator_1 a c y (G.rep (K.ι s) c y) := by
  rw [show K.ι (X s) = fun x => a x (K.ι s x) from funext (h s)]
  exact (((C.number_field_extension_property n V G Z).2.1 c hc y hy).1 a).2.1 _

theorem finrank_adjoin_le_card_of_galois_labels (C : DifferentialHypotheses) (K : ProjectiveImageCriterion G Z) {c : AnalyticLocalSection n Z.M} (hc : is_regular_section c) {y : E n} (hy : y ∈ c.target) (s : K.S) :
    G.rep (K.ι (K.P.h s)) c y = G.h (G.rep (K.ι s) c y) := by
  have h : K.ContinuousAutomorphismLift K.P.h fun _ => G.h := (C.ContinuousDifferentiation n V G Z K).1 _
    ((C.number_field_extension_property n V G Z).2.2.2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [rep_apply_of_differential_action C h hc hy, ((C.number_field_extension_property n V G Z).2.1 c hc y hy).2.2.1]

theorem abs_val_form_le (C : DifferentialHypotheses) (K : ProjectiveImageCriterion G Z) {c : AnalyticLocalSection n Z.M} (hc : is_regular_section c) {y : E n} (hy : y ∈ c.target) (s : K.S) :
    G.rep (K.ι (K.d s)) c y = G.deriv_adjoint_exponential (G.rep (K.ι s) c) y := by
  rw [K.d_eq]
  exact (((C.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c hc y hy).2

omit [FiniteDimensional ℂ V] in
theorem deriv_adjoint_exponential_congr {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.deriv_adjoint_exponential f y = G.deriv_adjoint_exponential f' y := by
  have e : fderiv ℝ f y = fderiv ℝ f' y := h.fderiv_eq
  simp only [ExteriorOperatorData.deriv_adjoint_exponential, ExteriorOperatorData.transform_function_at, ExteriorOperatorData.extend_finsupp_equiv, dependent_pair_germ_bound, exists_simple_lie_algebra_realization, e]
end finite_place_chordal_distance_properties

open finite_place_chordal_distance_properties in
theorem norm_filter_of_differential_control : DifferentialHypotheses → smooth_continuity_condition → projective_pullback_section_transport := by
  intro C valuation_bound_polynomial_eval n V _ _ _ G Z K Z₀ K₀ Φ hΦ e e' he lie_bracket_eq_zero_of_ne
  obtain ⟨h_analytic_55, hb⟩ := (C.scaled_corrections_mem_valuation_subring n Z₀ Z Φ).1 hΦ
  have definable_coordinate_bounds : ∀ u, e (e' u) = u := left C h_analytic_55 lie_bracket_eq_zero_of_ne he
  refine ⟨⟨rfl, left C hΦ he lie_bracket_eq_zero_of_ne, definable_coordinate_bounds, fun u => ?_, fun u => ?_, fun u v => ?_⟩, fun X a hX c c₀ hc hc₀ x hx hx' s => ?_⟩
  · refine eq_of_generator_rep_eq C K₀ hΦ fun c hc y hy => (he c hc _ y hy).trans ((abs_val_form_le C K hc hy u).trans
      (Eq.trans ?_ (abs_val_form_le C K₀ (hb c hc) (exists_siegel_step_lift Φ hy) (e u)).symm))
    exact deriv_adjoint_exponential_congr (eventually_of_mem (c.open_target.mem_nhds hy) fun z hz => (he c hc u z hz).symm)
  · refine eq_of_generator_rep_eq C K₀ hΦ fun c hc y hy => ?_
    rw [he c hc _ y hy, finrank_adjoin_le_card_of_galois_labels C K hc hy, finrank_adjoin_le_card_of_galois_labels C K₀ (hb c hc) (exists_siegel_step_lift Φ hy), he c hc u y hy]
  · obtain ⟨e₁, h1, h2⟩ := valuation_bound_polynomial_eval n V G Z K Z₀ K₀ Φ hΦ
    have h3 : ∀ u, e u = e₁ u := fun u => eq_of_generator_rep_eq C K₀ hΦ fun c hc y hy => (he c hc u y hy).trans (h1 c hc u y hy).symm
    rw [h3, h3, h2]
  · have hy := c.map_source hx'
    have h1 : G.rep (K₀.ι (e (X (e' s)))) c₀ (c₀ x) =
        G.Γ (trdeg_of_independent_coordinate_polynomials c₀ (adjoin_generator_comparison Φ c) (c₀ x)) (G.rep (K₀.ι (e (X (e' s)))) (adjoin_generator_comparison Φ c) (c (Φ x))) :=
      (((C.D2 n V G Z₀).1 _ x).2 c₀ hc₀ hx).2 _ (hb c hc) (rational_bound_of_scaled_adjoint_pair Φ hx')
    have h2 : G.rep (K₀.ι s) (adjoin_generator_comparison Φ c) (c (Φ x)) = G.Γ (trdeg_of_independent_coordinate_polynomials (adjoin_generator_comparison Φ c) c₀ (c (Φ x))) (G.rep (K₀.ι s) c₀ (c₀ x)) :=
      (((C.D2 n V G Z₀).1 _ x).2 _ (hb c hc) (rational_bound_of_scaled_adjoint_pair Φ hx')).2 c₀ hc₀ hx
    rw [he c hc _ _ hy, rep_apply_of_differential_action C hX hc hy, ← he c hc (e' s) _ hy, definable_coordinate_bounds, h2] at h1
    exact h1

end ProjectiveVarieties_1.centralizes_rational_vector
