import Mathlib

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff

namespace w_arith.Hyperbolic_1.analytic_map_regularity.EuclideanExtrema

variable {d : ℕ}

private lemma differentiable_fderiv_of_smooth {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) :
    Differentiable ℝ (fderiv ℝ f) :=
  (hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)

private lemma second_fderiv_sub_1 {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (y v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (f - g)) y v v = fderiv ℝ (fderiv ℝ f) y v v - fderiv ℝ (fderiv ℝ g) y v v := by
  have h1 : fderiv ℝ (f - g) = fderiv ℝ f - fderiv ℝ g := by
    funext x
    exact fderiv_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)
  rw [h1, fderiv_sub (differentiable_fderiv_of_smooth hf y) (differentiable_fderiv_of_smooth hg y)]
  rfl

private lemma second_derivative_smul_norm_sq (c : ℝ) (y v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) => c * ‖x‖ ^ 2)) y v v = 2 * c * ‖v‖ ^ 2 := by
  have h1 : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) => c * ‖x‖ ^ 2) =
      fun x => c • fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2) x := by
    funext x
    exact fderiv_const_mul ((contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero x) c
  rw [h1, fderiv_norm_sq]
  have h2 : (fun x : EuclideanSpace ℝ (Fin d) => c • (2 • ⇑(innerSL ℝ (E := EuclideanSpace ℝ (Fin d)))) x) =
      ⇑(c • (2 • innerSL ℝ (E := EuclideanSpace ℝ (Fin d)))) := by
    funext x; simp
  rw [h2, ContinuousLinearMap.fderiv]
  simp
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  ring

private lemma second_fderiv_nonpos_of_local_max {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) {y : EuclideanSpace ℝ (Fin d)}
    (hmax : IsLocalMax f y) (v : EuclideanSpace ℝ (Fin d)) : fderiv ℝ (fderiv ℝ f) y v v ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  set c := fderiv ℝ (fderiv ℝ f) y v v
  set g : ℝ → ℝ := fun t => f (y + t • v) with h_arg_11927
  set D : ℝ → ℝ := fun t => fderiv ℝ f (y + t • v) v with h_arg_1973
  have h_loc_17868 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => y + s • v) v t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const v).const_add y
  have hg : ∀ t, HasDerivAt g (D t) t := fun t =>
    ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t (h_loc_17868 t)
  have hD : HasDerivAt D c 0 := by
    have h2 : HasFDerivAt (fun x => fderiv ℝ f x v) ((fderiv ℝ (fderiv ℝ f) y).flip v)
        (y + (0 : ℝ) • v) := by
      simp only [zero_smul, add_zero]
      exact ((differentiable_fderiv_of_smooth hf y).hasFDerivAt.clm_apply (hasFDerivAt_const v y)).congr_fderiv
        (by ext u; simp)
    exact h2.comp_hasDerivAt (0 : ℝ) (h_loc_17868 0)
  have htend : Tendsto (fun s : ℝ => y + s • v) (𝓝 0) (𝓝 y) := by
    simpa using (h_loc_17868 0).continuousAt.tendsto
  have hD0 : D 0 = 0 := by
    have h_loc_8567 : IsLocalMax g 0 := by
      simpa [IsLocalMax, IsMaxFilter, h_arg_11927] using htend.eventually hmax
    exact h_loc_8567.hasDerivAt_eq_zero (hg 0)
  have h_le_7000 := hD.tendsto_slope_zero_right
  have h_lt_42 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < D t := by
    filter_upwards [h_le_7000.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with t ht h_lt_269
    simp only [zero_add, hD0, sub_zero, smul_eq_mul] at ht
    exact (mul_pos_iff_of_pos_left (inv_pos.2 h_lt_269)).1 ht
  have h_loc_17698 : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ≤ g 0 := by
    have := (htend.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually hmax
    simpa [h_arg_11927] using this
  obtain ⟨δ, hδ, h_loc_25064⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h_lt_42.and h_loc_17698)
  obtain ⟨t, ht⟩ : (Ioo (0 : ℝ) δ).Nonempty := nonempty_Ioo.2 hδ
  obtain ⟨ξ, hξ, h_loc_10689⟩ := exists_hasDerivAt_eq_slope g D ht.1
    (fun s _ => (hg s).continuousAt.continuousWithinAt) (fun s _ => hg s)
  have h_ne_zero_305 : 0 < D ξ := (h_loc_25064 ⟨hξ.1, hξ.2.trans ht.2⟩).1
  have hgt : g t ≤ g 0 := (h_loc_25064 ht).2
  rw [h_loc_10689] at h_ne_zero_305
  have : 0 < g t - g 0 := by
    have h3 := h_ne_zero_305
    rw [lt_div_iff₀ (sub_pos.2 ht.1)] at h3
    simpa using h3
  linarith

theorem smooth_test_function_ball (hd : 0 < d) (w h : EuclideanSpace ℝ (Fin d) → ℝ) {r : ℝ}
    (hr : 0 < r) (hw : UpperSemicontinuousOn w (closedBall 0 r))
    (hsub : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r, ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y →
      0 ≤ ∑ j, fderiv ℝ (fderiv ℝ ψ) y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1))
    (hh : ContDiff ℝ ∞ h)
    (h_loc_23120 : ∀ y, ∑ j, fderiv ℝ (fderiv ℝ h) y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) = 0)
    (hle : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) r, w y ≤ h y) :
    ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) r, w y ≤ h y := by
  intro y hy
  have hq : ∀ ε : ℝ, ∀ z, ∑ j, fderiv ℝ (fderiv ℝ (h - fun x : EuclideanSpace ℝ (Fin d) => ε * ‖x‖ ^ 2)) z
      (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) = -(2 * ε * d) := by
    intro ε z
    simp_rw [second_fderiv_sub_1 hh (contDiff_const.mul (contDiff_norm_sq ℝ)), second_derivative_smul_norm_sq,
      Finset.sum_sub_distrib, h_loc_23120, PiLp.norm_single]
    simp
    ring
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (r ^ 2 + 1) with h_arg_3884
  have hε : 0 < ε := div_pos hδ (by positivity)
  have h_lt_963 : ε * r ^ 2 ≤ δ := by
    rw [h_arg_3884, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  set φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => w x + (ε * ‖x‖ ^ 2 - h x) with h_loc_3056
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) => ε * ‖x‖ ^ 2 - h x) :=
    (continuous_const.mul (continuous_norm.pow 2)).sub hh.continuous
  have hφ : UpperSemicontinuousOn φ (closedBall 0 r) :=
    hw.add (hcont.upperSemicontinuous.upperSemicontinuousOn _)
  obtain ⟨z, hz, h_arg_11476⟩ := hφ.exists_isMaxOn (nonempty_closedBall.2 hr.le) (isCompact_closedBall 0 r)
  have hzs : z ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) r := by
    by_contra hns
    have hzb : z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r := by
      rw [mem_ball_zero_iff]
      rw [mem_closedBall_zero_iff] at hz
      rw [mem_sphere_zero_iff_norm] at hns
      exact lt_of_le_of_ne hz hns
    have hloc : IsLocalMax (w - (h - fun x : EuclideanSpace ℝ (Fin d) => ε * ‖x‖ ^ 2)) z := by
      filter_upwards [isOpen_ball.mem_nhds hzb] with x hx
      have : φ x ≤ φ z := h_arg_11476 (ball_subset_closedBall hx)
      simp only [h_loc_3056] at this
      simp only [Pi.sub_apply]
      linarith
    have := hsub z hzb (h - fun x : EuclideanSpace ℝ (Fin d) => ε * ‖x‖ ^ 2) (hh.sub (contDiff_const.mul (contDiff_norm_sq ℝ))) hloc
    rw [hq] at this
    have : (0 : ℝ) < 2 * ε * d := by have : (0 : ℝ) < d := by exact_mod_cast hd
                                     positivity
    linarith
  have h1 : φ y ≤ φ z := h_arg_11476 hy
  have h2 := hle z hzs
  have hme_111 : ‖z‖ = r := mem_sphere_zero_iff_norm.1 hzs
  simp only [h_loc_3056, hme_111] at h1
  nlinarith [sq_nonneg ‖y‖, mul_nonneg hε.le (sq_nonneg ‖y‖)]


theorem harmonic_vanishing_of_sphere (hd : 0 < d) (F : EuclideanSpace ℝ (Fin d) → ℝ) {r : ℝ} (hr : 0 < r)
    (hF : ContDiff ℝ ∞ F)
    (h_loc_23120 : ∀ y, ∑ j, fderiv ℝ (fderiv ℝ F) y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) = 0)
    (h0 : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) r, F y = 0) :
    ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) r, F y = 0 := by
  have h_loc_2810 : ∀ G : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ G →
      (∀ y, ∑ j, fderiv ℝ (fderiv ℝ G) y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) = 0) →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r, ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (G - ψ) y →
      0 ≤ ∑ j, fderiv ℝ (fderiv ℝ ψ) y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) := by
    intro G hG h_loc_20603 y _ ψ hψ hmax
    have hj := fun j : Fin d => second_fderiv_nonpos_of_local_max (f := G - ψ) (hG.sub hψ) hmax (EuclideanSpace.single j 1)
    simp only [second_fderiv_sub_1 hG hψ] at hj
    have hs := Finset.sum_nonpos (fun j (_ : j ∈ Finset.univ) => hj j)
    rw [Finset.sum_sub_distrib, h_loc_20603] at hs
    linarith
  have h_loc_23187 : ContDiff ℝ ∞ (0 : EuclideanSpace ℝ (Fin d) → ℝ) := contDiff_const
  have h_loc_5130 : ∀ y, ∑ j, fderiv ℝ (fderiv ℝ (0 : EuclideanSpace ℝ (Fin d) → ℝ)) y
      (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) = 0 := by
    intro y
    have : fderiv ℝ (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by
      funext x; exact fderiv_const_apply (0 : ℝ)
    simp [this]
  have h_loc_12615 : ∀ y, ∑ j, fderiv ℝ (fderiv ℝ (-F)) y
      (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) = 0 := by
    intro y
    have hn : -F = 0 - F := (zero_sub F).symm
    rw [hn]
    simp_rw [second_fderiv_sub_1 h_loc_23187 hF, Finset.sum_sub_distrib]
    rw [h_loc_5130, h_loc_23120]; simp
  intro y hy
  have hA := smooth_test_function_ball hd F 0 hr (hF.continuous.upperSemicontinuous.upperSemicontinuousOn _)
    (h_loc_2810 F hF h_loc_23120) h_loc_23187 h_loc_5130 (fun z hz => by simp [h0 z hz]) y hy
  have hB := smooth_test_function_ball hd (-F) 0 hr (hF.neg.continuous.upperSemicontinuous.upperSemicontinuousOn _)
    (h_loc_2810 (-F) hF.neg h_loc_12615) h_loc_23187 h_loc_5130 (fun z hz => by simp [h0 z hz]) y hy
  simp only [Pi.zero_apply, Pi.neg_apply] at hA hB
  linarith


end w_arith.Hyperbolic_1.analytic_map_regularity.EuclideanExtrema
