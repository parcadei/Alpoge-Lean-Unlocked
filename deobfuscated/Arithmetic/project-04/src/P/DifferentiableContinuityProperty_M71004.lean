import P.ModelLiftingPrinciples_M40020

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.Order

private lemma local_operator_congr {f g : ℂ → ℝ} {t : ℂ} (h : f =ᶠ[𝓝 t] g) : etale_solution_det f t = etale_solution_det g t := by
  unfold etale_solution_det
  rw [h.fderiv.fderiv_eq]

private lemma form_component_congr_germ {f g : ℂ → ℂ →L[ℝ] ℝ} {t : ℂ} (h : f =ᶠ[𝓝 t] g) : form_component f t = form_component g t := by
  unfold form_component
  rw [h.fderiv_eq]

private lemma solution_det_sum {ι : Type} (s : Finset ι) (f : ι → ℂ → ℝ) {t : ℂ}
    (h : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) t) : etale_solution_det (fun y => ∑ i ∈ s, f i y) t = ∑ i ∈ s, etale_solution_det (f i) t := by
  have hdiff : ∀ᶠ y in 𝓝 t, ∀ i ∈ s, DifferentiableAt ℝ (f i) y :=
    (eventually_all_finset s).2 fun i hi =>
      ((h i hi).eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have exi_115 : fderiv ℝ (fun y => ∑ i ∈ s, f i y) =ᶠ[𝓝 t] fun y => ∑ i ∈ s, fderiv ℝ (f i) y :=
    hdiff.mono fun y hy => by
      show fderiv ℝ (fun y => ∑ i ∈ s, f i y) y = ∑ i ∈ s, fderiv ℝ (f i) y
      rw [← Finset.sum_fn]
      exact fderiv_sum hy
  unfold etale_solution_det
  rw [exi_115.fderiv_eq, ← Finset.sum_fn, fderiv_sum fun i hi =>
    ((h i hi).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)]
  simp [Finset.sum_add_distrib]

private lemma form_component_sum {ι : Type} (s : Finset ι) (a : ι → ℂ → ℂ →L[ℝ] ℝ) {t : ℂ}
    (h : ∀ i ∈ s, DifferentiableAt ℝ (a i) t) : form_component (fun y => ∑ i ∈ s, a i y) t = ∑ i ∈ s, form_component (a i) t := by
  unfold form_component
  rw [← Finset.sum_fn, fderiv_sum h]
  simp [Finset.sum_sub_distrib]

private lemma continuous_on_etale_solution_det {f : ℂ → ℝ} {O : Set ℂ} (hO : IsOpen O) (hf : ContDiffOn ℝ 2 f O) :
    ContinuousOn (etale_solution_det f) O := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) O := hf.fderiv_of_isOpen hO (by norm_num)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ f)) O := h1.continuousOn_fderiv_of_isOpen hO le_rfl
  exact ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const).add
    ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const)

private lemma sum_over_fibers {X Z M : Type} [AddCommMonoid M] {C : BoundaryClosedFlags X 1} {π : Z → X} {k : ℕ}
    (F : X → M) (τ : Fin k → ℂ → Z) {t : ℂ} (h : BijOn (fun i => π (τ i t)) univ (C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t))) :
    ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), F x = ∑ i, F (π (τ i t)) := by
  rw [← finsum_mem_eq_of_bijOn _ h (f := fun i => F (π (τ i t))) fun _ _ => rfl, finsum_mem_univ,
    finsum_eq_sum_of_fintype]

section
variable {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]

private lemma continuous_on_of_pullback {E : Type} [TopologicalSpace E] (hL : covering_branches_off_finite_set) {C : BoundaryClosedFlags X 1} {π : Z → X}
    (hC : C.radial_contraction_condition) (hπ : IsInvariantCoveringOn G π C.Ω) (F : X → E)
    (hF : ∀ O τ, IndependentDerivationEstimates (C.pull π) O τ → ContinuousOn (fun t => F (π (τ t))) O) : ContinuousOn F C.Ω := by
  obtain ⟨-, -, -, h_arg_2999, h_loc_23921⟩ := hL X Z G C π hC hπ
  have hp : ContinuousOn (fun x => C.p x 0) C.Ω := by
    refine (continuous_apply 0).comp_continuousOn ?_
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    exact fun x => hC.2.2.1.continuousAt (hC.2.1 x x.2)
  intro x hx
  obtain ⟨z, rfl⟩ := hπ.surj x hx
  obtain ⟨O, τ, hτ, hO, hz⟩ := h_arg_2999 z hx
  have exi_115 := ((h_loc_23921 O τ hτ).2.1 _ hO).2
  rw [hz] at exi_115
  have hc : ContinuousAt (fun t => F (π (τ t))) (C.p (π z) 0) := (hF O τ hτ).continuousAt (hτ.1.mem_nhds hO)
  refine (ContinuousAt.comp_continuousWithinAt (f := fun x => C.p x 0) hc (hp _ hx)).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [exi_115] with y hy
    simp only [Function.comp_apply, hy]
  · simp only [Function.comp_apply, hz]

end

theorem differentiable_continuity_property : core_hypothesis_1 := by
  intro _ hL X Z G T _ _ _ _ _ C π c w μ a u hC hπ hconn
  obtain ⟨-, hfin, h_arg_5107, h_arg_2999, -⟩ := hL X Z G C π hC hπ
  have hμ : ∀ x ∈ C.Ω, 0 ≤ μ x := by
    intro x hx
    obtain ⟨z, rfl⟩ := hπ.surj x hx
    obtain ⟨O, τ, hτ, hO, hz⟩ := h_arg_2999 z hx
    have h := ((hconn.leaf O τ hτ).2.2.2 _ hO).2.1
    rw [hz] at h
    have : 0 ≤ 2 * Real.pi * |form_component (fun t => a (π (τ t))) (C.p (π z) 0)| := by positivity
    linarith
  have hloc : ∀ t₀ ∉ integral_family_over_fraction_field C, ∃ O ∈ 𝓝 t₀, ∃ τ : Fin C.finrank_adjoin_le_card_of_galois_labels → ℂ → Z, (∀ i, IndependentDerivationEstimates (C.pull π) O (τ i)) ∧
      ∀ t ∈ O, BijOn (fun i => π (τ i t)) univ (C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t)) := by
    intro t₀ ht₀
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl t₀ ht₀
    obtain ⟨τ, hτ, hbij⟩ := h_arg_5107 _ Metric.isOpen_ball (convex_ball t₀ r) hball
    exact ⟨_, Metric.ball_mem_nhds t₀ hr, τ, hτ, hbij⟩
  refine ⟨continuous_on_of_pullback hL hC hπ a fun O τ hτ => (hconn.leaf O τ hτ).2.1.continuousOn,
    continuous_on_of_pullback hL hC hπ μ fun O τ hτ => (continuous_on_etale_solution_det hτ.1 (hconn.leaf O τ hτ).1).congr
      fun t ht => ((hconn.leaf O τ hτ).2.2.2 t ht).1, hμ, ?_, ?_, ?_⟩
  · intro t₀ ht₀
    obtain ⟨O, hO, τ, hτ, hbij⟩ := hloc t₀ ht₀
    refine (ContDiffAt.congr_of_eventuallyEq (f := fun t => ∑ i, w (π (τ i t)))
      (ContDiffAt.sum fun i _ => (hconn.leaf O (τ i) (hτ i)).1.contDiffAt hO) ?_).contDiffWithinAt
    filter_upwards [hO] with t ht using sum_over_fibers w τ (hbij t ht)
  · intro t₀ ht₀
    obtain ⟨O, hO, τ, hτ, hbij⟩ := hloc t₀ ht₀
    refine (ContDiffAt.congr_of_eventuallyEq (f := fun t => ∑ i, a (π (τ i t)))
      (ContDiffAt.sum fun i _ => (hconn.leaf O (τ i) (hτ i)).2.1.contDiffAt hO) ?_).contDiffWithinAt
    filter_upwards [hO] with t ht using sum_over_fibers a τ (hbij t ht)
  · intro t₀ ht₀
    obtain ⟨O, hO, τ, hτ, hbij⟩ := hloc t₀ ht₀
    have h_mem_466 : t₀ ∈ O := mem_of_mem_nhds hO
    have hw : (fun t => ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), w x) =ᶠ[𝓝 t₀] fun t => ∑ i, w (π (τ i t)) := by
      filter_upwards [hO] with t ht using sum_over_fibers w τ (hbij t ht)
    have ha : (fun t => ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), a x) =ᶠ[𝓝 t₀] fun t => ∑ i, a (π (τ i t)) := by
      filter_upwards [hO] with t ht using sum_over_fibers a τ (hbij t ht)
    rw [sum_over_fibers μ τ (hbij t₀ h_mem_466)]
    constructor
    · rw [local_operator_congr hw, solution_det_sum _ _ fun i _ => (hconn.leaf O (τ i) (hτ i)).1.contDiffAt hO]
      exact Finset.sum_congr rfl fun i _ => ((hconn.leaf O (τ i) (hτ i)).2.2.2 t₀ h_mem_466).1.symm
    · rw [form_component_congr_germ ha, form_component_sum _ _ fun i _ =>
        ((hconn.leaf O (τ i) (hτ i)).2.1.contDiffAt hO).differentiableAt (by norm_num)]
      calc 2 * Real.pi * |∑ i, form_component (fun t => a (π (τ i t))) t₀|
          ≤ 2 * Real.pi * ∑ i, |form_component (fun t => a (π (τ i t))) t₀| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = ∑ i, 2 * Real.pi * |form_component (fun t => a (π (τ i t))) t₀| := Finset.mul_sum _ _ _
        _ ≤ ∑ i, μ (π (τ i t₀)) :=
            Finset.sum_le_sum fun i _ => ((hconn.leaf O (τ i) (hτ i)).2.2.2 t₀ h_mem_466).2.1

end w_arith.PolynomialLinearAlgebra_1.Order
