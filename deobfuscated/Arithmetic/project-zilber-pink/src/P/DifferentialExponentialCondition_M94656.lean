import Mathlib
import P.AdjointOrbitApproximation_M06423
set_option autoImplicit false

noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1
open Matrix Complex
open Metric Filter Topology

theorem differential_exponential_condition_1 : periodic_half_plane_decay := by
  intro F s p M hs hp hF hper hM hlim
  classical
  have hUo : IsOpen {z : ℂ | -2 * s < z.im} := isOpen_lt continuous_const Complex.continuous_im
  set G : ℂ → ℂ := fun z => if -2 * s < z.im then F z else 0 with h_loc_7129
  have h_loc_22648 : Function.Periodic G (p : ℂ) := by
    intro z
    simp only [h_loc_7129, Complex.add_im, Complex.ofReal_im, add_zero]
    split_ifs with h
    · exact hper z h
    · rfl
  have h_loc_23403 : ∀ z : ℂ, -2 * s < z.im → G =ᶠ[𝓝 z] F := by
    intro z hz
    filter_upwards [hUo.mem_nhds hz] with w hw
    simp only [h_loc_7129, if_pos (show -2 * s < w.im from hw)]
  have h_loc_19712 : ∀ z : ℂ, -2 * s < z.im → DifferentiableAt ℂ G z := by
    intro z hz
    exact (hF.differentiableAt (hUo.mem_nhds hz)).congr_of_eventuallyEq (h_loc_23403 z hz)
  have exi_115 : ∀ᶠ z in comap Complex.im atTop, 0 < z.im :=
    Filter.tendsto_comap.eventually (eventually_gt_atTop 0)
  have h_ne_118 : Tendsto G (comap Complex.im atTop) (𝓝 0) := by
    refine Tendsto.congr' ?_ hlim
    filter_upwards [exi_115] with z hz
    simp only [h_loc_7129, if_pos (show -2 * s < z.im by linarith)]
  have h_loc_23680 : ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ G z := by
    filter_upwards [exi_115] with z hz
    exact h_loc_19712 z (by linarith)
  set Φ := Function.Periodic.cuspFunction p G with hΦ
  have h_loc_6272 : Φ 0 = 0 := Function.Periodic.cuspFunction_zero_of_zero_at_inf hp h_ne_118
  have h_diff_72 : DifferentiableAt ℂ Φ 0 :=
    Function.Periodic.differentiableAt_cuspFunction_zero hp h_loc_22648 h_loc_23680
      (Filter.ZeroAtFilter.boundedAtFilter h_ne_118)
  have hpi : 0 < Real.pi := Real.pi_pos
  set R₀ := Real.exp (4 * Real.pi * s / p) with hR₀
  set R₁ := Real.exp (2 * Real.pi * s / p) with hR₁
  have h_lt_1155 : 0 < R₁ := Real.exp_pos _
  have h_lt_1159 : 1 < R₁ := Real.one_lt_exp_iff.mpr (by positivity)
  have h_lt_1144 : R₁ < R₀ := by
    rw [hR₁, hR₀, Real.exp_lt_exp]
    apply div_lt_div_of_pos_right _ hp
    nlinarith
  have h_loc_6094 : ∀ q ∈ ball (0 : ℂ) R₀, DifferentiableAt ℂ Φ q := by
    intro q hq
    by_cases tan_101 : q = 0
    · subst tan_101; exact h_diff_72
    rw [← Function.Periodic.qParam_right_inv hp.ne' tan_101]
    apply Function.Periodic.differentiableAt_cuspFunction hp.ne' h_loc_22648
    apply h_loc_19712
    rw [Function.Periodic.im_invQParam]
    have module_condition_of_extension : 0 < ‖q‖ := norm_pos_iff.mpr tan_101
    have h_monic_15 : ‖q‖ < R₀ := by simpa using hq
    have hL : Real.log ‖q‖ < 4 * Real.pi * s / p := by
      rw [Real.log_lt_iff_lt_exp module_condition_of_extension]; exact h_monic_15
    have hL' : Real.log ‖q‖ * p < 4 * Real.pi * s := (lt_div_iff₀ hp).mp hL
    have : -p / (2 * Real.pi) * Real.log ‖q‖ = -(Real.log ‖q‖ * p) / (2 * Real.pi) := by ring
    rw [this, lt_div_iff₀ (by positivity)]
    nlinarith
  set g := dslope Φ 0 with hg
  have hgd : DifferentiableOn ℂ g (ball (0 : ℂ) R₀) :=
    (differentiableOn_dslope (ball_mem_nhds 0 (by linarith))).2
      (fun q hq => (h_loc_6094 q hq).differentiableWithinAt)
  have h_loc_20819 : ∀ q ∈ sphere (0 : ℂ) R₁, ‖g q‖ ≤ M / R₁ := by
    intro q hq
    have module_condition_of_extension : ‖q‖ = R₁ := by simpa using hq
    have tan_101 : q ≠ 0 := by
      intro h; rw [h, norm_zero] at module_condition_of_extension; linarith
    rw [hg, dslope_of_ne _ tan_101, slope_def_field, h_loc_6272, sub_zero, sub_zero, norm_div, module_condition_of_extension]
    apply div_le_div_of_nonneg_right _ h_lt_1155.le
    rw [hΦ, Function.Periodic.cuspFunction_eq_of_nonzero _ _ tan_101]
    have has_fderiv_at_im_of_has_deriv_at : (Function.Periodic.invQParam p q).im = -s := by
      rw [Function.Periodic.im_invQParam, module_condition_of_extension, hR₁, Real.log_exp]
      field_simp
    simp only [h_loc_7129, if_pos (show -2 * s < (Function.Periodic.invQParam p q).im by rw [has_fderiv_at_im_of_has_deriv_at]; linarith)]
    exact hM _ has_fderiv_at_im_of_has_deriv_at
  have hmax : ‖g 1‖ ≤ M / R₁ := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ h_lt_1155.ne']
      exact hgd.mono (closedBall_subset_ball h_lt_1144)
    · intro z hz
      rw [frontier_ball _ h_lt_1155.ne'] at hz
      exact h_loc_20819 z hz
    · rw [closure_ball _ h_lt_1155.ne']
      simp [h_lt_1159.le]
  have hg1 : g 1 = F 0 := by
    rw [hg, dslope_of_ne _ one_ne_zero, slope_def_field, h_loc_6272, sub_zero, sub_zero, div_one]
    have h1 : Function.Periodic.qParam p 0 = 1 := by simp [Function.Periodic.qParam]
    rw [← h1, hΦ, Function.Periodic.eq_cuspFunction hp.ne' h_loc_22648 0]
    simp only [h_loc_7129, Complex.zero_im]
    rw [if_pos (by linarith)]
  rw [← hg1]
  calc ‖g 1‖ ≤ M / R₁ := hmax
    _ = M * Real.exp (-(2 * Real.pi * s / p)) := by rw [Real.exp_neg, div_eq_mul_inv]

end finite_scale_index.polynomial_differentiation_condition_1
