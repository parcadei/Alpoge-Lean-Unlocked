import Mathlib
import P.RootPairingTrichotomy_M88794

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelGeometry.holds_for_admissible_forms

private lemma linear_map_matrix_expansion {n : Type} [Fintype n] [DecidableEq n]
    (f : Matrix n n ℝ →ₗ[ℝ] ℝ) (M : Matrix n n ℝ) :
    f M = ∑ i, ∑ j, f (Matrix.single i j 1) * M i j := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℝ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

private lemma analytic_at_paired_entry (tensor_valuation_bound : continuous_derivative_bound_3) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g' : ℕ} (u : E → invariant_forms_submodule g') {v : E} (hu : AnalyticAt ℂ u v) (wed_100 : u v ∈ weight_submonoid g')
    (i j : coordinate_linear_map_2 g') : AnalyticAt ℝ (fun y => lift_paired_indices (u y) i j) v :=
  ((tensor_valuation_bound g').2.1 i j (u v) wed_100).comp hu.restrictScalars

theorem analytic_family_continuity_2 : analytic_uniformity_condition := by
  intro tensor_valuation_bound analytic_continuity_13 g d e _ _ h S Γ hcov hpc g' X L ⟨wei_121, σ, hσ, exi_115⟩ p hp p' hp'
  by_contra hnot
  obtain ⟨f, hfx, h_le_4646⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have h_mem_607 : ∀ a ∈ L, f a = 0 := fun a ha => by
    have hmem : f a ∈ L.map f := Submodule.mem_map_of_mem ha
    rwa [h_le_4646, Submodule.mem_bot] at hmem
  obtain ⟨G, hG⟩ : ∃ G : invariant_forms_submodule g' → ℝ, G = fun v => f (lift_paired_indices v) := ⟨_, rfl⟩
  have h_loc_10555 : ∀ v, G v = ∑ i, ∑ j, f (Matrix.single i j 1) * lift_paired_indices v i j := fun v => by
    rw [hG]; exact linear_map_matrix_expansion f _
  have hloc : ∀ᶠ w in 𝓝 wei_121, (w, σ w) ∈ S ∧ G (X.pr (σ w).1) = G (X.pr (σ wei_121).1) := by
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (exi_115.and hσ.eventually_analyticAt)
    have hdiff : ∀ w ∈ ball wei_121 r,
        HasFDerivAt (fun y => G (X.pr (σ y).1)) (0 : (d → ℂ) →L[ℝ] ℝ) w := by
      intro w hw
      obtain ⟨⟨hS, hL⟩, h_loc_17423⟩ := hball w hw
      have hτ : AnalyticAt ℂ (fun y => (σ y).1) w :=
        AnalyticAt.comp (f := σ) (g := Prod.fst) analyticAt_fst h_loc_17423
      have hlo_148 : AnalyticAt ℂ (fun y => X.pr (σ y).1) w :=
        AnalyticAt.comp (f := fun y => (σ y).1) (g := X.pr) (X.ana_103 _ hS).1 hτ
      have hs := HasFDerivAt.sum (u := Finset.univ) fun i _ =>
        HasFDerivAt.sum (u := Finset.univ) fun j _ =>
          ((analytic_at_paired_entry tensor_valuation_bound _ hlo_148 (X.ana_103 _ hS).2 i j).differentiableAt.hasFDerivAt).const_mul
            (f (Matrix.single i j 1))
      have h0 : (∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, f (Matrix.single i j 1) •
          fderiv ℝ (fun y => lift_paired_indices (X.pr (σ y).1) i j) w) = 0 := by
        refine ContinuousLinearMap.ext fun z => ?_
        have hz := h_mem_607 _ (hL z)
        rw [linear_map_matrix_expansion] at hz
        simpa [matrix_directional_derivative] using hz
      rw [h0] at hs
      have h_loc_24996 : (fun y => G (X.pr (σ y).1)) =
          fun y => ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ,
            f (Matrix.single i j 1) * lift_paired_indices (X.pr (σ y).1) i j := funext fun y => h_loc_10555 _
      rw [h_loc_24996]
      convert hs using 1
      ext y
      simp [Finset.sum_apply]
    have hconst : ∀ w ∈ ball wei_121 r, G (X.pr (σ w).1) = G (X.pr (σ wei_121).1) := fun w hw =>
      isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball wei_121 r).isPreconnected
        (fun y hy => (hdiff y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => (hdiff y hy).fderiv) hw (mem_ball_self hr)
    filter_upwards [ball_mem_nhds wei_121 hr] with w hw
    exact ⟨((hball w hw).1).1, hconst w hw⟩
  have h_mem_309 : ∀ q ∈ S, AnalyticAt ℝ (fun q : conjugate_point_condition g d e => G (X.pr q.2.1)) q := by
    intro q hq
    have h_loc_24996 : (fun q : conjugate_point_condition g d e => G (X.pr q.2.1)) =
        fun q => ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ,
          f (Matrix.single i j 1) * lift_paired_indices (X.pr q.2.1) i j := funext fun q => h_loc_10555 _
    have hpq : AnalyticAt ℂ (fun q : conjugate_point_condition g d e => X.pr q.2.1) q :=
      AnalyticAt.comp (f := fun q : conjugate_point_condition g d e => q.2.1) (g := X.pr) (X.ana_103 q hq).1
        (AnalyticAt.comp (f := Prod.snd) (g := Prod.fst) analyticAt_fst analyticAt_snd)
    rw [h_loc_24996]
    convert Finset.analyticAt_sum Finset.univ fun i _ => Finset.analyticAt_sum Finset.univ fun j _ =>
      (analyticAt_const (v := f (Matrix.single i j 1))).mul (analytic_at_paired_entry tensor_valuation_bound _ hpq (X.ana_103 q hq).2 i j) using 1
    ext y
    simp [Finset.sum_apply]
  have key : ∀ q ∈ S, G (X.pr q.2.1) = G (X.pr (σ wei_121).1) := by
    intro q hq
    have hF := analytic_continuity_13 g d e h S Γ hcov hpc
      (fun q => ((G (X.pr q.2.1) - G (X.pr (σ wei_121).1) : ℝ) : ℂ))
      (fun q hq => (Complex.ofRealCLM.analyticAt _).comp ((h_mem_309 q hq).sub analyticAt_const))
      ⟨wei_121, σ, hσ.continuousAt, hloc.mono fun w hw => ⟨hw.1, by simp [hw.2]⟩⟩ q hq
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hF)
  apply hfx
  have hp1 := key p hp
  have hp2 := key p' hp'
  rw [hG] at hp1 hp2
  rw [map_sub]
  simp only at hp1 hp2
  rw [hp1, hp2, sub_self]

end SiegelGeometry.holds_for_admissible_forms
