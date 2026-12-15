import P.IsIntegralOfPrimeLocalTests_M62199

noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace height_condition_finitely_generated_subfield
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ExteriorOperatorData n V) {y : E n}

theorem deriv_adjoint_exponential_congr {f f' : E n → V} (h : f =ᶠ[𝓝 y] f') : G.deriv_adjoint_exponential f y = G.deriv_adjoint_exponential f' y := by
  simp only [ExteriorOperatorData.deriv_adjoint_exponential, ExteriorOperatorData.transform_function_at, ExteriorOperatorData.extend_finsupp_equiv, dependent_pair_germ_bound, exists_simple_lie_algebra_realization, h.fderiv_eq]

theorem deriv_adjoint_exponential_sub_add {f₁ f₂ f₃ : E n → V} (h₁ : ContDiffAt ℝ ∞ f₁ y) (h₂ : ContDiffAt ℝ ∞ f₂ y) (h₃ : ContDiffAt ℝ ∞ f₃ y) :
    G.deriv_adjoint_exponential (fun z => f₁ z - f₂ z + f₃ z) y = G.deriv_adjoint_exponential f₁ y - G.deriv_adjoint_exponential f₂ y + G.deriv_adjoint_exponential f₃ y := by
  have h : fderiv ℝ (fun z => f₁ z - f₂ z + f₃ z) y = fderiv ℝ f₁ y - fderiv ℝ f₂ y + fderiv ℝ f₃ y :=
    (((h₁.differentiableAt (by simp)).hasFDerivAt.sub (h₂.differentiableAt (by simp)).hasFDerivAt).add
      (h₃.differentiableAt (by simp)).hasFDerivAt).fderiv
  have a : ∀ j, dependent_pair_germ_bound j (fun z => f₁ z - f₂ z + f₃ z) y = dependent_pair_germ_bound j f₁ y - dependent_pair_germ_bound j f₂ y + dependent_pair_germ_bound j f₃ y := fun j => by
    simp only [dependent_pair_germ_bound, h, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
    module
  have b : ∀ j, exists_simple_lie_algebra_realization j (fun z => f₁ z - f₂ z + f₃ z) y = exists_simple_lie_algebra_realization j f₁ y - exists_simple_lie_algebra_realization j f₂ y + exists_simple_lie_algebra_realization j f₃ y := fun j => by
    simp only [exists_simple_lie_algebra_realization, h, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
    module
  simp only [ExteriorOperatorData.deriv_adjoint_exponential, ExteriorOperatorData.transform_function_at, ExteriorOperatorData.extend_finsupp_equiv, a, b, map_add, map_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

theorem cont_diff_at_composed_evaluation {ξ : E n → E n →L[ℝ] ℂ} (h : ContDiffAt ℝ ∞ ξ y) : ContDiffAt ℝ ∞ (fun z => G.e (ξ z)) y :=
  (G.e.contDiff.restrict_scalars ℝ).contDiffAt.comp y h

theorem smooth_exponential_action {ξ : E n → E n →L[ℝ] ℂ} {f : E n → V} (h : ContDiffAt ℝ ∞ ξ y) (hf : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (fun z => G.e (ξ z) (f z)) y :=
  ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := V) (F := V)).contDiff.restrict_scalars ℝ).contDiffAt.comp y ((cont_diff_at_composed_evaluation G h).prodMk hf)

theorem cont_diff_at_sum_smul {θ : E n → Fin n → ℂ} {ζ : Fin n → E n → E n →L[ℝ] ℂ} (h : ContDiffAt ℝ ∞ θ y) (h' : ∀ j, ContDiffAt ℝ ∞ (ζ j) y) :
    ContDiffAt ℝ ∞ (fun z => ∑ j, θ z j • ζ j z) y := ContDiffAt.sum fun j _ => (contDiffAt_pi.1 h j).smul (h' j)

theorem smooth_fderiv_1 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {τ : E n → F} (h : ContDiffAt ℝ ∞ τ y) : ContDiffAt ℝ ∞ (fderiv ℝ τ) y :=
  h.fderiv_right (by simp)

theorem linear_differential_operator_identity (A : E n →L[ℝ] E n) (θ : Fin n → ℂ) (v : V) : G.e (∑ j, θ j • (derivation_eq_on_transcendence_basis j ∘L A)) (G.Γ A v) = G.Γ A (G.e (∑ j, θ j • derivation_eq_on_transcendence_basis j) v) := by
  rw [show ∑ j, θ j • (derivation_eq_on_transcendence_basis j ∘L A) = (∑ j, θ j • derivation_eq_on_transcendence_basis j) ∘L A by ext; simp]
  exact (congrArg (· v) (G.gamma_intertwines A _)).symm

theorem exists_quartic_duplication_matrix [FiniteDimensional ℂ V] (e1 : differential_continuity_condition_3) (e2 : differential_continuity_condition_5) (differential_control_of_integrality : continuous_differentiability_condition_3) {τ : E n → E n} {f f' : E n → V} {g g₀ : E n → transform_compatible n}
    {θ measure_parameter : E n → Fin n → ℂ} {ψ : E n → ℂ} {ξ : E n → E n →L[ℝ] ℂ} (hτ : ContDiffAt ℝ ∞ τ y) (hf' : ContDiffAt ℝ ∞ f' (τ y))
    (hf : ∀ᶠ z in 𝓝 y, f z = G.Γ (fderiv ℝ τ z) (f' (τ z))) (p : local_matrix_coordinate_condition g θ (τ y)) (p₀ : local_matrix_coordinate_condition g₀ measure_parameter y) (hψ : ContDiffAt ℝ ∞ ψ y)
    (hξ : ∀ᶠ z in 𝓝 y, ξ z = ∑ j, θ (τ z) j • (derivation_eq_on_transcendence_basis j ∘L fderiv ℝ τ z) - ∑ j, measure_parameter z j • derivation_eq_on_transcendence_basis j + fderiv ℝ ψ z) :
    G.deriv_adjoint_exponential (fun z => G.e (ξ z) (f z)) y + G.e (ξ y) (G.deriv_adjoint_exponential f y) =
      I • (G.Γ (fderiv ℝ τ y) (G.L (g (τ y)) (f' (τ y))) - G.L (g₀ y) (f y)) := by
  obtain ⟨s1, d1⟩ := e2 n V G f' τ y hτ hf'
  have sf : ContDiffAt ℝ ∞ f y := s1.congr_of_eventuallyEq hf
  obtain ⟨s2, d2⟩ := e2 n V G _ τ y hτ (smooth_exponential_action G (cont_diff_at_sum_smul p.self_of_nhds.1 fun j => contDiffAt_const (c := derivation_eq_on_transcendence_basis j)) hf')
  have a := ((((differential_control_of_integrality n V G).1 g θ _ p).self_of_nhds).2 f' hf').1
  have a₀ := ((((differential_control_of_integrality n V G).1 g₀ measure_parameter _ p₀).self_of_nhds).2 f sf).1
  have b := ((e1 n V G f y sf).2.2.2.2.2.2.2.2.2.1 ψ hψ).2
  have l := deriv_adjoint_exponential_sub_add G s2 (smooth_exponential_action G (cont_diff_at_sum_smul p₀.self_of_nhds.1 fun j => contDiffAt_const (c := derivation_eq_on_transcendence_basis j)) sf) (smooth_exponential_action G (smooth_fderiv_1 hψ) sf)
  have c : G.e (∑ j, θ (τ y) j • (derivation_eq_on_transcendence_basis j ∘L fderiv ℝ τ y)) (G.deriv_adjoint_exponential f y) = _ := (congrArg _ ((deriv_adjoint_exponential_congr G hf).trans d1)).trans (linear_differential_operator_identity G _ _ _)
  rw [deriv_adjoint_exponential_congr G ((hf.and hξ).mono fun z h => ?_), l, d2, b, hξ.self_of_nhds, smul_sub, ← map_smul, ← a, ← a₀, map_add, map_add, map_sub,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, c]
  · abel
  · beta_reduce
    rw [h.2, map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ← linear_differential_operator_identity, ← h.1]

end height_condition_finitely_generated_subfield
open height_condition_finitely_generated_subfield

theorem norm_continuity_of_filter_control : DifferentialHypotheses → projective_pullback_section_transport → smooth_action_condition := by
  intro C iso n V _ _ _ G Z K Z₀ K₀ Φ hΦ e e' he lie_bracket_eq_zero_of_ne ⟨η, hη⟩
  have definable_coordinate_bounds := (iso n V G Z K Z₀ K₀ Φ hΦ e e' he lie_bracket_eq_zero_of_ne).1.right
  have tau : ∀ {c₀ : AnalyticLocalSection n Z₀.M} {c : AnalyticLocalSection n Z.M} {x}, differentiable_chart_transitions c₀ → differentiable_chart_transitions c → x ∈ c₀.source → Φ x ∈ c.source →
      ContDiffAt ℝ ∞ (adjoin_generator_comparison Φ c ∘ c₀.symm) (c₀ x) ∧ (adjoin_generator_comparison Φ c ∘ c₀.symm) (c₀ x) = c (Φ x) := fun {c₀ c x} h₀ h m₀ m =>
    ⟨((C.D1 n Z₀).2.2.2.1 c₀ _ ((C.D1 n Z₀).1 c₀ h₀).1 (((C.scaled_corrections_mem_valuation_subring n Z₀ Z Φ).1 hΦ).2 c ((C.D1 n Z).1 c h).1) x ⟨m₀, trivial, m⟩).1,
      congrArg (fun z => c (Φ z)) (c₀.left_inv m₀)⟩
  have separating_coordinates_smul : locally_smooth_in_sections (G.section_operator_1 fun x => G.e (η x)) := (C.number_field_extension_property n V G Z₀).1 _ fun x => by
    obtain ⟨c₀, c, measure_parameter, θ, ψ, h₀, h, m₀, m, p₀, p, q⟩ := hη x
    obtain ⟨t1, t2⟩ := tau h₀ h m₀ m
    have s₀ := ((C.D1 n Z₀).1 c₀ h₀).1
    refine ⟨c₀, s₀, m₀, (cont_diff_at_composed_evaluation G (((cont_diff_at_sum_smul (ContDiffAt.comp (c₀ x) (t2 ▸ p.self_of_nhds.1) t1) fun j => (contDiffAt_const (c := derivation_eq_on_transcendence_basis j)).clm_comp (smooth_fderiv_1 t1)).sub
      (cont_diff_at_sum_smul p₀.self_of_nhds.1 fun j => contDiffAt_const (c := derivation_eq_on_transcendence_basis j))).add (smooth_fderiv_1 q.self_of_nhds.1))).congr_of_eventuallyEq ?_⟩
    filter_upwards [q, c₀.open_target.mem_nhds (c₀.map_source m₀)] with z a b
    rw [((C.number_field_extension_property n V G Z₀).2.1 c₀ s₀ z b).2.2.2, a.2]
    rfl
  have act : ∀ {Z : CompactChartedSpace n} (K : ProjectiveImageCriterion G Z) a, locally_smooth_in_sections (G.section_operator_1 a) → ∀ s c, is_regular_section c → ∀ z ∈ c.target,
      G.rep (K.ι (K.frobenius_descent_of_stable a s)) c z = G.section_operator_1 a c z (G.rep (K.ι s) c z) := fun {Z} K a l s c h z m => by
    rw [show K.ι (K.frobenius_descent_of_stable a s) = _ from funext ((C.ContinuousDifferentiation n V G Z K).1 a l s)]
    exact (((C.number_field_extension_property n V G Z).2.1 c h z m).1 a).2.1 _
  have h_loc_3128 : ∀ {Z : CompactChartedSpace n} (K : ProjectiveImageCriterion G Z) s c, differentiable_chart_transitions c → ∀ z ∈ c.target,
      G.rep (K.ι (K.P.L s)) c z = G.L (local_section_transform_3 Z.g c z) (G.rep (K.ι s) c z) := fun {Z} K s c h z m => by
    rw [← ((C.number_field_extension_property n V G Z).2.2.1 c h z m).2.2.2.1]
    exact act K _ ((C.number_field_extension_property n V G Z).2.2.2.1 _ (by simp)) s c ((C.D1 n Z).1 c h).1 z m
  have cont_diff_at_smul_fderiv_apply : ∀ {Z : CompactChartedSpace n} (K : ProjectiveImageCriterion G Z) s c, is_regular_section c → ∀ z ∈ c.target, ContDiffAt ℝ ∞ (G.rep (K.ι s) c) z ∧
      G.rep (K.ι (K.d s)) c z = G.deriv_adjoint_exponential (G.rep (K.ι s) c) z := fun {Z} K s c h z m => by
    rw [K.d_eq]
    exact ((C.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c h z m
  obtain ⟨W, hW⟩ : ∃ W, W = K₀.frobenius_descent_of_stable fun x => G.e (η x) := ⟨_, rfl⟩
  have key : ∀ s, K₀.d (W s) + W (K₀.d s) = I • (e (K.P.L (e' s)) - K₀.P.L s) := fun s => K₀.inj (funext fun x => by
    obtain ⟨c₀, c, measure_parameter, θ, ψ, h₀, h, m₀, m, p₀, p, q⟩ := hη x
    obtain ⟨t1, t2⟩ := tau h₀ h m₀ m
    have s₀ := ((C.D1 n Z₀).1 c₀ h₀).1
    have s₁ := ((C.D1 n Z).1 c h).1
    have y₀ := c₀.map_source m₀
    have y₁ : (adjoin_generator_comparison Φ c ∘ c₀.symm) (c₀ x) ∈ c.target := t2 ▸ c.map_source m
    have pl : ∀ t, ∀ᶠ z in 𝓝 (c₀ x), G.rep (K₀.ι (e t)) c₀ z =
        G.Γ (fderiv ℝ (adjoin_generator_comparison Φ c ∘ c₀.symm) z) (G.rep (K.ι t) c ((adjoin_generator_comparison Φ c ∘ c₀.symm) z)) := fun t => by
      have o : (adjoin_generator_comparison Φ c).source ∈ 𝓝 (c₀.symm (c₀ x)) := by
        rw [c₀.left_inv m₀]
        exact (adjoin_generator_comparison Φ c).open_source.mem_nhds ⟨trivial, m⟩
      filter_upwards [c₀.open_target.mem_nhds y₀, (c₀.continuousAt_symm y₀).preimage_mem_nhds o] with z a b
      have := (((C.D2 n V G Z₀).1 (K₀.ι (e t)) (c₀.symm z)).2 c₀ s₀ (c₀.map_target a)).2 _ (((C.scaled_corrections_mem_valuation_subring n Z₀ Z Φ).1 hΦ).2 c s₁) b
      rw [c₀.right_inv a] at this
      exact this.trans (congrArg _ (he c s₁ t _ (c.map_source b.2)))
    have w : ∀ t, ∀ z ∈ c₀.target, G.rep (K₀.ι (W t)) c₀ z = G.e (local_section_differential_1 η c₀ z) (G.rep (K₀.ι t) c₀ z) := fun t z a => by
      rw [hW, act K₀ _ separating_coordinates_smul t c₀ s₀ z a, ((C.number_field_extension_property n V G Z₀).2.1 c₀ s₀ z a).2.2.2]
    have w' : G.rep (K₀.ι (W s)) c₀ =ᶠ[𝓝 (c₀ x)] fun z => G.e (local_section_differential_1 η c₀ z) (G.rep (K₀.ι s) c₀ z) := by
      filter_upwards [c₀.open_target.mem_nhds y₀] using w s
    have p' : local_matrix_coordinate_condition (local_section_transform_3 Z.g c) θ ((adjoin_generator_comparison Φ c ∘ c₀.symm) (c₀ x)) := by rw [t2]; exact p
    have k := exists_quartic_duplication_matrix G C.decode_assignment C.E2 C.E8 (ξ := local_section_differential_1 η c₀) (f := G.rep (K₀.ι (e (e' s))) c₀) t1 (cont_diff_at_smul_fderiv_apply K (e' s) c s₁ _ y₁).1 (pl (e' s)) p' p₀
      q.self_of_nhds.1 (q.mono fun z a => a.2)
    rw [← h_loc_3128 K _ c h _ y₁, ← (pl _).self_of_nhds, definable_coordinate_bounds, ← h_loc_3128 K₀ s c₀ h₀ _ y₀, ← (cont_diff_at_smul_fderiv_apply K₀ s c₀ s₀ _ y₀).2, ← w _ _ y₀,
      ← deriv_adjoint_exponential_congr G w', ← (cont_diff_at_smul_fderiv_apply K₀ _ c₀ s₀ _ y₀).2] at k
    have r := fun u => (((C.D2 n V G Z₀).1 (K₀.ι u) x).2 c₀ s₀ m₀).1
    refine (r _).trans ((congrArg _ ?_).trans (r _).symm)
    simpa only [ExteriorOperatorData.rep, map_add, map_smul, map_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply] using k)
  refine ⟨-I • W, LinearMap.ext fun s => ?_⟩
  change e (K.P.L (e' s)) - K₀.P.L s = K₀.d (-I • W s) + -I • W (K₀.d s)
  rw [map_smul, ← smul_add, key, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]

end ProjectiveVarieties_1.centralizes_rational_vector
