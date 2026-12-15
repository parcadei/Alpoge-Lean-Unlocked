import P.IsIntegralOfPrimeLocalTests_M62199

set_option autoImplicit false

noncomputable section

open Filter Topology
open scoped ContDiff

namespace ProjectiveVarieties_1.centralizes_rational_vector

namespace real_regularity_at
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ExteriorOperatorData n V)

theorem deriv_adjoint_exponential_congr {f g : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] g) : G.deriv_adjoint_exponential f y = G.deriv_adjoint_exponential g y := by
  simp only [ExteriorOperatorData.deriv_adjoint_exponential, ExteriorOperatorData.transform_function_at, ExteriorOperatorData.extend_finsupp_equiv, dependent_pair_germ_bound, exists_simple_lie_algebra_realization, h.fderiv_eq]

theorem reduce_finsupp_one_point (y : E n) : G.deriv_adjoint_exponential (fun _ => 0) y = 0 := by
  simp [ExteriorOperatorData.deriv_adjoint_exponential, ExteriorOperatorData.transform_function_at, ExteriorOperatorData.extend_finsupp_equiv, dependent_pair_germ_bound, exists_simple_lie_algebra_realization]

theorem mab_100 {M : Type} [TopologicalSpace M] (c : AnalyticLocalSection n M) {x : M} (hx : x ∈ c.source) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∀ᶠ z in 𝓝 (c x), z ∈ c.target ∧ c.symm z ∈ U := by
  have h1 : ContinuousAt c.symm (c x) := c.continuousAt_symm (c.map_source hx)
  have h2 : U ∈ 𝓝 (c.symm (c x)) := by rwa [c.left_inv hx]
  exact (show ∀ᶠ z in 𝓝 (c x), z ∈ c.target from c.open_target.mem_nhds (c.map_source hx)).and (h1 h2)

end real_regularity_at

open real_regularity_at in
theorem dedekind_of_polynomial_bound : AnalyticHypotheses → polynomial_bound_condition_3 → chart_representation_and_extension_laws := by
  intro l hC n V _ _ _ G Z
  obtain ⟨g1, g2, -⟩ := l.G2 n V G
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, -⟩ := hC n Z
  have lift_compatibility_of_intertwining : ∀ A B v, G.Γ B (G.Γ A v) = G.Γ (A ∘L B) v := fun A B v => by rw [g2]; rfl
  have level_subgroup_of_matrix_and_polynomial : ∀ v, G.Γ (ContinuousLinearMap.id ℝ (E n)) v = v := fun v => by rw [g1]; rfl
  have cont_diff_at_smul_fderiv_apply : ∀ x : Z.M, is_regular_section (chartAt (E n) x) := fun x => (c1 _ (Z.integral_of_derivation_valuation_bounds x)).1
  have b : ∀ (u : Z.M → V) x (c : AnalyticLocalSection n Z.M), is_regular_section c → x ∈ c.source → u x = G.Γ (section_linearization c (c x)) (G.rep u c (c x)) := by
    intro u x c hc hx
    rw [ExteriorOperatorData.rep, lift_compatibility_of_intertwining, (curve_point_vanishing_of_fiber_hypotheses c hc _ (c.map_source hx)).1, level_subgroup_of_matrix_and_polynomial, c.left_inv hx]
  have t : ∀ (u : Z.M → V) x (c c' : AnalyticLocalSection n Z.M), is_regular_section c → x ∈ c.source → is_regular_section c' → x ∈ c'.source →
      G.rep u c (c x) = G.Γ (trdeg_of_independent_coordinate_polynomials c c' (c x)) (G.rep u c' (c' x)) := by
    intro u x c c' hc hx hc' hx'
    rw [ExteriorOperatorData.rep, ExteriorOperatorData.rep, lift_compatibility_of_intertwining, (integer_ring_criterion_of_saturation c c' hc hc' x ⟨hx, hx'⟩).2.2.1, c.left_inv hx, c'.left_inv hx']
  have aeval_mem_span_of_quotient_span : ∀ (u : Z.M → V) x (c c' : AnalyticLocalSection n Z.M), is_regular_section c → x ∈ c.source → is_regular_section c' → x ∈ c'.source →
      ContDiffAt ℝ ∞ (G.rep u c') (c' x) → ContDiffAt ℝ ∞ (G.rep u c) (c x) ∧
        G.deriv_adjoint_exponential (G.rep u c) (c x) = G.Γ (trdeg_of_independent_coordinate_polynomials c c' (c x)) (G.deriv_adjoint_exponential (G.rep u c') (c' x)) := by
    intro u x c c' hc hx hc' hx' h
    have e0 : (c' ∘ c.symm) (c x) = c' x := congrArg c' (c.left_inv hx)
    have e : G.rep u c =ᶠ[𝓝 (c x)] fun z => G.Γ (fderiv ℝ (c' ∘ c.symm) z) (G.rep u c' ((c' ∘ c.symm) z)) := by
      filter_upwards [mab_100 c hx (c'.open_source.mem_nhds hx')] with z hz
      have := t u (c.symm z) c c' hc (c.map_target hz.1) hc' hz.2
      rw [c.right_inv hz.1] at this
      exact this
    obtain ⟨h1, h2⟩ := l.E2 n V G (G.rep u c') (c' ∘ c.symm) (c x) (integer_ring_criterion_of_saturation c c' hc hc' x ⟨hx, hx'⟩).1 (by rw [e0]; exact h)
    refine ⟨h1.congr_of_eventuallyEq e, ?_⟩
    rw [deriv_adjoint_exponential_congr G e, h2, e0]
    rfl
  have all : ∀ u : Z.M → V, (∀ x, ∃ c, is_regular_section c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep u c) (c x)) →
      ∀ c, is_regular_section c → ∀ y ∈ c.target, ContDiffAt ℝ ∞ (G.rep u c) y := by
    intro u h c hc y hy
    obtain ⟨c', hc', hx', h'⟩ := h (c.symm y)
    have := (aeval_mem_span_of_quotient_span u _ c c' hc (c.map_target hy) hc' hx' h').1
    rwa [c.right_inv hy] at this
  have two : ∀ u : Z.M → V, (∀ x, ∃ c, is_regular_section c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep u c) (c x)) → locally_smooth_in_sections (G.rep u) := by
    intro u h x
    refine ⟨chartAt (E n) x, Z.integral_of_derivation_valuation_bounds x, mem_chart_source _ x, ?_⟩
    filter_upwards [mab_100 _ (mem_chart_source (E n) x) univ_mem] with z hz
    exact all u h _ (cont_diff_at_smul_fderiv_apply x) z hz.1
  have three : ∀ u : Z.M → V, locally_smooth_in_sections (G.rep u) → ∀ c, is_regular_section c → ∀ y ∈ c.target,
      ContDiffAt ℝ ∞ (G.rep u c) y ∧ G.rep (G.matrix_directional_derivative u) c y = G.deriv_adjoint_exponential (G.rep u c) y := by
    intro u h c hc y hy
    have ha := all u fun x => by
      obtain ⟨c', h1, h2, h3⟩ := h x
      exact ⟨c', (c1 c' h1).1, h2, h3.self_of_nhds⟩
    refine ⟨ha c hc y hy, ?_⟩
    have := (aeval_mem_span_of_quotient_span u (c.symm y) c _ hc (c.map_target hy) (cont_diff_at_smul_fderiv_apply _) (mem_chart_source _ _)
      (ha _ (cont_diff_at_smul_fderiv_apply _) _ (mem_chart_target _ _))).2
    rw [c.right_inv hy] at this
    rw [this]
    rfl
  refine ⟨fun u x => ⟨?_, fun c hc hx => ⟨b u x c hc hx, fun c' hc' hx' => t u x c c' hc hx hc' hx'⟩⟩, two,
    fun u h => ⟨two _ fun x => ⟨chartAt (E n) x, cont_diff_at_smul_fderiv_apply x, mem_chart_source _ x, ?_⟩, three u h⟩, fun c K f hc hK hf => ?_⟩
  · rw [ExteriorOperatorData.rep, (c2 x).1, level_subgroup_of_matrix_and_polynomial, (chartAt (E n) x).left_inv (mem_chart_source _ x)]
  · obtain ⟨h1, h2, -⟩ := l.decode_assignment n V G _ _ (three u h _ (cont_diff_at_smul_fderiv_apply x) _ (mem_chart_target _ x)).1
    refine (h1.add h2).congr_of_eventuallyEq ?_
    filter_upwards [mab_100 _ (mem_chart_source (E n) x) univ_mem] with z hz
    exact (three u h _ (cont_diff_at_smul_fderiv_apply x) z hz.1).2
  · have r : ∀ y ∈ c.target, G.rep (G.ext c f) c y = f y := by
      intro y hy
      rw [ExteriorOperatorData.rep, ExteriorOperatorData.ext, Set.indicator_of_mem (c.map_target hy), c.right_inv hy, lift_compatibility_of_intertwining, (curve_point_vanishing_of_fiber_hypotheses c hc y hy).2.1, level_subgroup_of_matrix_and_polynomial]
    have r' : ∀ x ∈ c.source, G.rep (G.ext c f) c =ᶠ[𝓝 (c x)] f := fun x hx => by
      filter_upwards [mab_100 c hx univ_mem] with z hz
      exact r z hz.1
    have nonvanishing_on_closed_ball_of_frequently : IsClosed (c.symm '' K) := (hf.1.image_of_continuousOn (c.continuousOn_symm.mono hK)).isClosed
    have z : ∀ x ∉ c.source, G.rep (G.ext c f) (chartAt (E n) x) =ᶠ[𝓝 (chartAt (E n) x x)] fun _ => 0 := by
      intro x hx
      have hx' : (c.symm '' K)ᶜ ∈ 𝓝 x := nonvanishing_on_closed_ball_of_frequently.isOpen_compl.mem_nhds <| by
        rintro ⟨y, hy, rfl⟩
        exact hx (c.map_target (hK hy))
      filter_upwards [mab_100 _ (mem_chart_source (E n) x) hx'] with w hw
      have : G.ext c f ((chartAt (E n) x).symm w) = 0 := by
        by_cases hs : (chartAt (E n) x).symm w ∈ c.source
        · rw [ExteriorOperatorData.ext, Set.indicator_of_mem hs, hf.2.2 _ fun hk => hw.2 ⟨_, hk, c.left_inv hs⟩, map_zero]
        · rw [ExteriorOperatorData.ext, Set.indicator_of_notMem hs]
      rw [ExteriorOperatorData.rep, this, map_zero]
    have separating_coordinates_smul : locally_smooth_in_sections (G.rep (G.ext c f)) := two _ fun x => by
      by_cases hx : x ∈ c.source
      · exact ⟨c, hc, hx, hf.2.1.contDiffAt.congr_of_eventuallyEq (r' x hx)⟩
      · exact ⟨_, cont_diff_at_smul_fderiv_apply x, mem_chart_source _ x, contDiffAt_const.congr_of_eventuallyEq (z x hx)⟩
    refine ⟨separating_coordinates_smul, r, funext fun x => ?_⟩
    by_cases hx : x ∈ c.source
    · rw [b (G.matrix_directional_derivative (G.ext c f)) x c hc hx, (three _ separating_coordinates_smul c hc _ (c.map_source hx)).2, deriv_adjoint_exponential_congr G (r' x hx), ExteriorOperatorData.ext,
        Set.indicator_of_mem hx]
    · rw [ExteriorOperatorData.matrix_directional_derivative, deriv_adjoint_exponential_congr G (z x hx), reduce_finsupp_one_point, ExteriorOperatorData.ext, Set.indicator_of_notMem hx]

end ProjectiveVarieties_1.centralizes_rational_vector
