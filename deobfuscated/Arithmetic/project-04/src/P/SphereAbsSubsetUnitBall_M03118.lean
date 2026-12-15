module
public import P.CircleAverageLogIm_M07080
public import P.AnalyticOnDiskPullback_M62057

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

private theorem analytic_on_disk_upper_half_plane_comp {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (z : ℍ) : AnalyticOnNhd ℂ (fun w ↦ F (ofComplex (upper_half_plane_factor z w))) (Metric.ball 0 1) := by
  have h₁ : DifferentiableOn ℂ (F ∘ ofComplex) {w : ℂ | 0 < w.im} := mdifferentiable_iff.mp hF
  have h₂ : DifferentiableOn ℂ ((F ∘ ofComplex) ∘ upper_half_plane_factor z) (Metric.ball 0 1) :=
    h₁.comp (analytic_on_nhd_upper_half_plane_factor z).differentiableOn
      fun w hw ↦ upper_half_plane_factor_im_pos z (mem_ball_zero_iff.mp hw)
  exact h₂.analyticOnNhd Metric.isOpen_ball

private theorem sphere_abs_subset_unit_ball {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Metric.sphere (0 : ℂ) |r| ⊆ Metric.ball 0 1 := by
  intro w hw
  rw [mem_sphere_zero_iff_norm, abs_of_nonneg hr₀] at hw
  rw [mem_ball_zero_iff, hw]
  exact hr₁

private theorem log_seminorm_factor_eq (F : ℍ → ℂ) (k : ℝ) (z : ℍ) {w : ℂ}
    (hw : ‖w‖ < 1) (hF : F (ofComplex (upper_half_plane_factor z w)) ≠ 0) :
    Real.log (truncated_series_seminorm k F (ofComplex (upper_half_plane_factor z w))) =
      Real.log ‖F (ofComplex (upper_half_plane_factor z w))‖ + k * Real.log (upper_half_plane_factor z w).im := by
  have has_fderiv_at_im_of_has_deriv_at := upper_half_plane_factor_im_pos z hw
  have hcoe : (ofComplex (upper_half_plane_factor z w)).im = (upper_half_plane_factor z w).im := by
    rw [ofComplex_apply_of_im_pos has_fderiv_at_im_of_has_deriv_at]
    rfl
  rw [truncated_series_seminorm, hcoe, Real.log_mul (norm_ne_zero_iff.mpr hF) (Real.rpow_pos_of_pos has_fderiv_at_im_of_has_deriv_at k).ne',
    Real.log_rpow has_fderiv_at_im_of_has_deriv_at]

private theorem circle_integrable_log_im_mul (k : ℝ) (z : ℍ) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr₁ : r < 1) : CircleIntegrable (fun w ↦ k * Real.log (upper_half_plane_factor z w).im) 0 r := by
  have hsub := sphere_abs_subset_unit_ball hr₀ hr₁
  refine ContinuousOn.circleIntegrable' (continuousOn_const.mul (ContinuousOn.log ?_ ?_))
  · exact Complex.continuous_im.comp_continuousOn
      ((analytic_on_nhd_upper_half_plane_factor z).continuousOn.mono hsub)
  · exact fun w hw ↦ (upper_half_plane_factor_im_pos z (mem_ball_zero_iff.mp (hsub hw))).ne'

private theorem circle_integrable_log_truncated_seminorm {F : ℍ → ℂ} (k : ℝ) (z : ℍ) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr₁ : r < 1)
    (eva_108 : ∀ᶠ w in Filter.codiscreteWithin (Metric.ball (0 : ℂ) 1),
      F (ofComplex (upper_half_plane_factor z w)) ≠ 0) :
    (fun w ↦ Real.log (truncated_series_seminorm k F (ofComplex (upper_half_plane_factor z w)))) =ᶠ[
      Filter.codiscreteWithin (Metric.sphere (0 : ℂ) |r|)]
      fun w ↦ Real.log ‖F (ofComplex (upper_half_plane_factor z w))‖ + k * Real.log (upper_half_plane_factor z w).im := by
  have hsub := sphere_abs_subset_unit_ball hr₀ hr₁
  filter_upwards [Filter.codiscreteWithin_mono hsub eva_108,
    Filter.self_mem_codiscreteWithin (Metric.sphere (0 : ℂ) |r|)] with w hw hws
  exact log_seminorm_factor_eq F k z (mem_ball_zero_iff.mp (hsub hws)) hw

theorem circle_average_log_seminorm {F : ℍ → ℂ}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (k : ℝ) (z : ℍ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    CircleIntegrable (fun w ↦ Real.log (truncated_series_seminorm k F (ofComplex (upper_half_plane_factor z w)))) 0 r := by
  rcases (analytic_on_disk_upper_half_plane_comp hF z).eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_ball (0 : ℂ) 1).isPreconnected with h0 | eva_108
  · have hsub := sphere_abs_subset_unit_ball hr₀ hr₁
    refine (circleIntegrable_congr fun w hw ↦ ?_).mpr (circleIntegrable_const 0 0 r)
    have h := h0 (hsub hw)
    simp only [Pi.zero_apply] at h
    simp [truncated_series_seminorm, h]
  · exact ((circle_integrable_log_norm_comp hF z hr₀ hr₁).add
      (circle_integrable_log_im_mul k z hr₀ hr₁)).congr_codiscreteWithin
      (circle_integrable_log_truncated_seminorm k z hr₀ hr₁ eva_108).symm

theorem log_seminorm_mean_bound {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (k : ℝ) {z : ℍ} (hz : F z ≠ 0) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Real.log (truncated_series_seminorm k F z) ≤
      Real.circleAverage (fun w ↦ Real.log (truncated_series_seminorm k F (ofComplex (upper_half_plane_factor z w)))) 0 r -
        k * Real.log (1 - r ^ 2) := by
  have com_102 : F (ofComplex (upper_half_plane_factor z 0)) = F z := by rw [upper_half_plane_factor_zero, ofComplex_apply]
  rcases hr₀.eq_or_lt with rfl | hr
  · simp [upper_half_plane_factor_zero, ofComplex_apply]
  have h_loc_20637 : Real.log (truncated_series_seminorm k F z) = Real.log ‖F z‖ + k * Real.log z.im := by
    rw [truncated_series_seminorm, Real.log_mul (norm_ne_zero_iff.mpr hz) (Real.rpow_pos_of_pos z.im_pos k).ne',
      Real.log_rpow z.im_pos]
  rcases (analytic_on_disk_upper_half_plane_comp hF z).eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_ball (0 : ℂ) 1).isPreconnected with h0 | eva_108
  · have h := h0 (Metric.mem_ball_self one_pos)
    simp only [Pi.zero_apply, com_102] at h
    exact absurd h hz
  have log_height_add_le_of_finrank_le : Real.circleAverage
      (fun w ↦ Real.log ‖F (ofComplex (upper_half_plane_factor z w))‖ + k * Real.log (upper_half_plane_factor z w).im) 0 r =
      Real.circleAverage (fun w ↦ Real.log ‖F (ofComplex (upper_half_plane_factor z w))‖) 0 r +
        Real.circleAverage (fun w ↦ k * Real.log (upper_half_plane_factor z w).im) 0 r :=
    Real.circleAverage_add (circle_integrable_log_norm_comp hF z hr₀ hr₁)
      (circle_integrable_log_im_mul k z hr₀ hr₁)
  have has_fderiv_at_im_of_has_deriv_at : Real.circleAverage (fun w ↦ k * Real.log (upper_half_plane_factor z w).im) 0 r =
      k * (Real.log z.im + Real.log (1 - r ^ 2)) := by
    rw [← circle_average_log_im z hr₀ hr₁]
    exact Real.circleAverage_fun_smul (𝕜 := ℝ) (E := ℝ) (a := k)
  have blo_104 := log_norm_le_circle_average hF hz hr₀ hr₁
  rw [Real.circleAverage_congr_codiscreteWithin (circle_integrable_log_truncated_seminorm k z hr₀ hr₁ eva_108)
    hr.ne', log_height_add_le_of_finrank_le, has_fderiv_at_im_of_has_deriv_at, h_loc_20637]
  linarith [mul_add k (Real.log z.im) (Real.log (1 - r ^ 2))]

end UpperHalfPlane
