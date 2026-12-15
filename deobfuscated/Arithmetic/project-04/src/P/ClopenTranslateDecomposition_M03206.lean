import P.ExistsValuationAdaptedCoordinates_M66415
import P.SpanComparisonOfJointInjectivity_M31508

noncomputable section

open MeasureTheory Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.Core.MeasureContinuity_7
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {Y : Type} [TopologicalSpace Y] {N : ℕ}

private def pullback_on_set (Ω₀ : Set Y) (e : Y → Y) : (Y → ℂ) →ₗ[ℂ] (Y → ℂ) where
  toFun f := Ω₀.indicator (f ∘ e)
  map_add' f g := by
    ext y
    by_cases hy : y ∈ Ω₀ <;> simp [hy]
  map_smul' c f := by
    ext y
    by_cases hy : y ∈ Ω₀ <;> simp [hy]

omit [TopologicalSpace Y] in
private lemma restricted_comp_eq_indicator (Ω₀ : Set Y) (e : Y → Y) (f : Y → ℂ) (y : Y) :
    pullback_on_set Ω₀ e f y = Ω₀.indicator (f ∘ e) y := rfl

private lemma evaluation_chart_comp (V : BoundaryClosedFlags Y N) {e : Y → Y} (hc : Continuous e)
    (hp : ∀ y, V.p (e y) = V.p y) (h_mem_2487 : ∀ y ∈ V.Ω, e y ∈ V.Ω) {O : Set (Space_1 N)} {σ : Space_1 N → Y}
    (h : V.evaluation_chart_condition O σ) : V.evaluation_chart_condition O (e ∘ σ) :=
  ⟨h.1, hc.comp_continuousOn h.2.1, fun ξ hξ => ⟨h_mem_2487 _ (h.2.2 ξ hξ).1, by
    simp only [Function.comp_apply, hp, (h.2.2 ξ hξ).2]⟩⟩

omit [TopologicalSpace Y] in
private lemma vanishes_off_span {s : Set Y} {A : Set (Y → ℂ)} (hA : ∀ f ∈ A, ∀ y ∉ s, f y = 0) :
    ∀ f ∈ Submodule.span ℂ A, ∀ y ∉ s, f y = 0 := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hA x hx
  | zero => intro y _; rfl
  | add x y _ _ hx hy => intro z hz; simp [hx z hz, hy z hz]
  | smul a x _ hx => intro z hz; simp [hx z hz]

section
variable (V : BoundaryClosedFlags Y N) (Ω₀ : Set Y)

private lemma differentiable_germ_restricted_comp {e : Y → Y} (hc : Continuous e) (hp : ∀ y, V.p (e y) = V.p y)
    (h_mem_2487 : ∀ y ∈ Ω₀, e y ∈ V.Ω) {f : Y → ℂ} (hf : V.DifferentiablePointGerm f) :
    (BoundaryClosedFlags.mk Ω₀ V.p V.Δ).DifferentiablePointGerm (pullback_on_set Ω₀ e f) := by
  intro O σ hσ
  have hs : V.evaluation_chart_condition O (e ∘ σ) := ⟨hσ.1, hc.comp_continuousOn hσ.2.1, fun ξ hξ =>
    ⟨h_mem_2487 _ (hσ.2.2 ξ hξ).1, by simp only [Function.comp_apply, hp]; exact (hσ.2.2 ξ hξ).2⟩⟩
  refine (hf O (e ∘ σ) hs).congr fun ξ hξ => ?_
  simp only [Function.comp_apply, restricted_comp_eq_indicator]
  rw [indicator_of_mem (hσ.2.2 ξ hξ).1]
  rfl

private lemma differentiable_germ_of_zero_outside (nonvanishing_on_closed_ball_of_frequently : IsClopen ((↑) ⁻¹' Ω₀ : Set V.Ω)) {g : Y → ℂ}
    (hg : (BoundaryClosedFlags.mk Ω₀ V.p V.Δ).DifferentiablePointGerm g) (hz : ∀ y ∉ Ω₀, g y = 0) : V.DifferentiablePointGerm g := by
  obtain ⟨W, hW, h_loc_4569⟩ := isOpen_induced_iff.mp nonvanishing_on_closed_ball_of_frequently.isOpen
  obtain ⟨W', hW', h_loc_17487⟩ := isOpen_induced_iff.mp nonvanishing_on_closed_ball_of_frequently.isClosed.isOpen_compl
  have mem_sup_multiples_iff : ∀ y ∈ V.Ω, y ∈ W → y ∈ Ω₀ := fun y hy h_loc_1835 => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' W : Set V.Ω) := h_loc_1835
    rw [h_loc_4569] at this
    exact this
  have h_mem_1 : ∀ y ∈ V.Ω, y ∈ W' → y ∉ Ω₀ := fun y hy h_loc_1835 => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' W' : Set V.Ω) := h_loc_1835
    rw [h_loc_17487] at this
    exact this
  have coefficient_hom : ∀ y ∈ V.Ω, y ∈ Ω₀ → y ∈ W := fun y hy hy0 => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' Ω₀ : Set V.Ω) := hy0
    rw [← h_loc_4569] at this
    exact this
  have h_mem_959 : ∀ y ∈ V.Ω, y ∉ Ω₀ → y ∈ W' := fun y hy hy0 => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' Ω₀ : Set V.Ω)ᶜ := hy0
    rw [← h_loc_17487] at this
    exact this
  intro O σ hσ ξ hξ
  obtain ⟨hO, h_cont_80, h_loc_19032⟩ := hσ
  by_cases h0 : σ ξ ∈ Ω₀
  · have h_loc_11790 : IsOpen (O ∩ σ ⁻¹' W) := h_cont_80.isOpen_inter_preimage hO hW
    have h_loc_16821 : ξ ∈ O ∩ σ ⁻¹' W := ⟨hξ, coefficient_hom _ (h_loc_19032 ξ hξ).1 h0⟩
    have hs : (BoundaryClosedFlags.mk Ω₀ V.p V.Δ).evaluation_chart_condition (O ∩ σ ⁻¹' W) σ :=
      ⟨h_loc_11790, h_cont_80.mono inter_subset_left, fun ζ hζ =>
        ⟨mem_sup_multiples_iff _ (h_loc_19032 ζ hζ.1).1 hζ.2, (h_loc_19032 ζ hζ.1).2⟩⟩
    exact ((hg _ σ hs ξ h_loc_16821).differentiableAt (h_loc_11790.mem_nhds h_loc_16821)).differentiableWithinAt
  · have h_loc_12713 : IsOpen (O ∩ σ ⁻¹' W') := h_cont_80.isOpen_inter_preimage hO hW'
    have h_loc_21874 : ξ ∈ O ∩ σ ⁻¹' W' := ⟨hξ, h_mem_959 _ (h_loc_19032 ξ hξ).1 h0⟩
    have exi_115 : (g ∘ σ) =ᶠ[𝓝 ξ] fun _ => (0 : ℂ) :=
      Filter.mem_of_superset (h_loc_12713.mem_nhds h_loc_21874) fun ζ hζ =>
        hz _ (h_mem_1 _ (h_loc_19032 ζ hζ.1).1 hζ.2)
    exact ((differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq exi_115).differentiableWithinAt

end

theorem clopen_translate_decomposition (V : BoundaryClosedFlags Y N) (Ω₀ : Set Y) {K : Type}
    [Fintype K] (E : K → Y ≃ₜ Y) (hp : ∀ k y, V.p (E k y) = V.p y) (h_mem_2487 : ∀ k y, E k y ∈ V.Ω ↔ y ∈ V.Ω)
    (h0 : Ω₀ ⊆ V.Ω) (nonvanishing_on_closed_ball_of_frequently : IsClopen ((↑) ⁻¹' Ω₀ : Set V.Ω))
    (hdisj : ∀ k k' y y', y ∈ Ω₀ → y' ∈ Ω₀ → E k y = E k' y' → k = k')
    (hcov : ∀ y ∈ V.Ω, ∃ k, ∃ y₀ ∈ Ω₀, E k y₀ = y) (φ : Y → ℝ) (hφ : ∀ k y, φ (E k y) = φ y) :
    dim (V.derivation_coordinate_valuation φ) = Fintype.card K * dim ((BoundaryClosedFlags.mk Ω₀ V.p V.Δ).derivation_coordinate_valuation φ) ∧
      dim (V.exists_spanning_families_of_power_bound φ) = Fintype.card K * dim ((BoundaryClosedFlags.mk Ω₀ V.p V.Δ).exists_spanning_families_of_power_bound φ) := by
  set V₀ : BoundaryClosedFlags Y N := BoundaryClosedFlags.mk Ω₀ V.p V.Δ with h_ne_zero_1096
  have hps : ∀ k y, V.p ((E k).symm y) = V.p y := fun k y => by
    simpa using (hp k ((E k).symm y)).symm
  have h_loc_17991 : ∀ k y, (E k).symm y ∈ V.Ω ↔ y ∈ V.Ω := fun k y => by
    simpa using (h_mem_2487 k ((E k).symm y)).symm
  have h_surj_15 : ∀ k y, φ ((E k).symm y) = φ y := fun k y => by
    simpa using (hφ k ((E k).symm y)).symm
  let T : K → (Y → ℂ) →ₗ[ℂ] (Y → ℂ) := fun k => pullback_on_set Ω₀ (E k)
  let X' : K → (Y → ℂ) →ₗ[ℂ] (Y → ℂ) := fun k => LinearMap.funLeft ℂ ℂ (E k).symm
  have h_loc_23501 : ∀ k g y, X' k g y = g ((E k).symm y) := fun _ _ _ => rfl
  have h_loc_2477 : ∀ k f, V.DifferentiablePointGerm f → V₀.DifferentiablePointGerm (T k f) := fun k f hf =>
    differentiable_germ_restricted_comp V Ω₀ (E k).continuous (hp k) (fun y hy => (h_mem_2487 k y).2 (h0 hy)) hf
  have h_loc_12757 : ∀ k g, V₀.DifferentiablePointGerm g → (∀ y ∉ Ω₀, g y = 0) → V.DifferentiablePointGerm (X' k g) := fun k g hg hz O σ hσ =>
    differentiable_germ_of_zero_outside V Ω₀ nonvanishing_on_closed_ball_of_frequently hg hz O ((E k).symm ∘ σ)
      (evaluation_chart_comp V (E k).symm.continuous (hps k) (fun y hy => (h_loc_17991 k y).2 hy) hσ)
  have h_loc_13246 : ∀ k f y, y ∉ Ω₀ → T k f y = 0 := fun k f y hy => indicator_of_notMem hy _
  have zeroX : ∀ k g, (∀ y ∉ Ω₀, g y = 0) → ∀ y ∉ V.Ω, X' k g y = 0 := fun k g hz y hy =>
    hz _ fun h => hy ((h_loc_17991 k y).1 (h0 h))
  have is_term_of_hypersurface : ∀ k f y, y ∈ Ω₀ → T k f y = f (E k y) := fun k f y hy => indicator_of_mem hy _
  have h_loc_20343 : ∀ A : Set (Y → ℂ), (∀ f ∈ A, ∀ y ∉ V.Ω, f y = 0) →
      ∀ f ∈ Submodule.span ℂ A, (∀ k, T k f = 0) → f = 0 := fun A hA f hf hT => by
    funext y
    by_cases hy : y ∈ V.Ω
    · obtain ⟨k, y₀, hy₀, rfl⟩ := hcov y hy
      have := congrFun (hT k) y₀
      rwa [is_term_of_hypersurface k f y₀ hy₀] at this
    · exact vanishes_off_span hA f hf y hy
  have h_loc_22959 : ∀ A : Set (Y → ℂ), (∀ f ∈ A, ∀ y ∉ Ω₀, f y = 0) →
      ∀ g : K → Y → ℂ, (∀ k, g k ∈ Submodule.span ℂ A) → ∑ k, X' k (g k) = 0 → ∀ k, g k = 0 := by
    intro A hA g hg hsum k
    funext y
    by_cases hy : y ∈ Ω₀
    · have := congrFun hsum (E k y)
      rw [Finset.sum_apply, Finset.sum_eq_single k] at this
      · simpa [h_loc_23501] using this
      · intro k' _ hk'
        rw [h_loc_23501]
        refine vanishes_off_span hA (g k') (hg k') _ fun hm => hk' ?_
        exact hdisj k' k _ y hm hy (by simp)
      · intro h; exact absurd (Finset.mem_univ k) h
    · exact vanishes_off_span hA (g k) (hg k) y hy
  refine ⟨FinitelyGeneratedSpans.span_comparison_of_joint_injectivity _ _ T X' ?_ ?_ (h_loc_20343 _ fun f hf => hf.2.1) (h_loc_22959 _ fun f hf => hf.2.1),
    FinitelyGeneratedSpans.span_comparison_of_joint_injectivity _ _ T X' ?_ ?_ (h_loc_20343 _ fun f hf => hf.2.1) (h_loc_22959 _ fun f hf => hf.2.1)⟩
  ·
    rintro k f ⟨hf, -, C, hC⟩
    refine ⟨h_loc_2477 k f hf, h_loc_13246 k f, C, fun y hy => ?_⟩
    have hy' : y ∈ Ω₀ := hy
    rw [is_term_of_hypersurface k f y hy', ← hφ k y]
    exact hC _ ((h_mem_2487 k y).2 (h0 hy'))
  ·
    rintro k g ⟨hg, hz, C, hC⟩
    refine ⟨h_loc_12757 k g hg hz, zeroX k g hz, max C 0, fun y hy => ?_⟩
    rw [h_loc_23501]
    by_cases hs : (E k).symm y ∈ Ω₀
    · calc ‖g ((E k).symm y)‖ ^ 2 ≤ C * Real.exp (φ ((E k).symm y)) := hC _ hs
        _ ≤ max C 0 * Real.exp (φ y) := by
          rw [h_surj_15]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · rw [hz _ hs]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  ·
    rintro k f ⟨hf, -, hm⟩
    refine ⟨h_loc_2477 k f hf, h_loc_13246 k f, lt_of_le_of_lt ?_ hm⟩
    refine lintegral_mono fun ξ => ?_
    beta_reduce
    rw [tsum_subtype (V₀.exists_nearby_value_with_bounded_finset ξ) (fun x => ‖T k f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))),
      tsum_subtype (V.exists_nearby_value_with_bounded_finset ξ) (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)))]
    conv_rhs => rw [← (E k).toEquiv.tsum_eq]
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases hy : y ∈ V₀.exists_nearby_value_with_bounded_finset ξ
    · have hy0 : y ∈ Ω₀ := hy.1
      have hE : (E k).toEquiv y ∈ V.exists_nearby_value_with_bounded_finset ξ :=
        ⟨(h_mem_2487 k y).2 (h0 hy0), by simpa [hp] using hy.2⟩
      rw [indicator_of_mem hy, indicator_of_mem hE, is_term_of_hypersurface k f y hy0]
      simp [hφ]
    · rw [indicator_of_notMem hy]; exact bot_le
  ·
    rintro k g ⟨hg, hz, hm⟩
    refine ⟨h_loc_12757 k g hg hz, zeroX k g hz, lt_of_le_of_lt ?_ hm⟩
    refine lintegral_mono fun ξ => ?_
    beta_reduce
    rw [tsum_subtype (V.exists_nearby_value_with_bounded_finset ξ) (fun x => ‖X' k g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))),
      tsum_subtype (V₀.exists_nearby_value_with_bounded_finset ξ) (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)))]
    conv_lhs => rw [← (E k).toEquiv.tsum_eq]
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases hy : (E k).toEquiv y ∈ V.exists_nearby_value_with_bounded_finset ξ
    · rw [indicator_of_mem hy]
      simp only [Homeomorph.coe_toEquiv, h_loc_23501, Homeomorph.symm_apply_apply]
      by_cases hy0 : y ∈ Ω₀
      · have hy' : y ∈ V₀.exists_nearby_value_with_bounded_finset ξ := ⟨hy0, by simpa [hp] using hy.2⟩
        rw [indicator_of_mem hy']
        simp [hφ]
      · simp [hz y hy0]
    · rw [indicator_of_notMem hy]; exact bot_le

end w_arith.PolynomialLinearAlgebra_1.Core.MeasureContinuity_7
