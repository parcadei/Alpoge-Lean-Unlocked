import Mathlib
import P.AnalyticLocalSection_M21610

set_option autoImplicit false
noncomputable section
open Complex Filter

namespace SiegelGeometry.BoundaryDifferentiability

theorem half_plane_maximum_bound {F : ℂ → ℂ} {η A B : ℝ} (hη : 0 ≤ η)
    (hd : ∀ z : ℂ, -η ≤ z.im → DifferentiableAt ℂ F z)
    (hA : ∀ z : ℂ, -η ≤ z.im → ‖F z‖ ≤ A)
    (hB : ∀ x : ℝ, ‖F ((x : ℂ) - (η : ℂ) * I)‖ ≤ B) : ‖F 0‖ ≤ B := by
  set G : ℂ → ℂ := fun w => F (I * w - (η : ℂ) * I) with hG
  have has_fderiv_at_im_of_has_deriv_at : ∀ w : ℂ, (I * w - (η : ℂ) * I).im = w.re - η := fun w => by simp
  have h_le_3399 : ∀ w : ℂ, 0 ≤ w.re → DifferentiableAt ℂ G w := fun w hw =>
    (hd _ (by rw [has_fderiv_at_im_of_has_deriv_at]; linarith)).comp w (by fun_prop)
  have h_subset_71 : ∀ w : ℂ, 0 ≤ w.re → ‖G w‖ ≤ A := fun w hw => hA _ (by rw [has_fderiv_at_im_of_has_deriv_at]; linarith)
  have nonvanishing_on_closed_ball_of_frequently : closure {z : ℂ | 0 < z.re} ⊆ {z : ℂ | 0 ≤ z.re} :=
    closure_minimal (fun z (hz : 0 < z.re) => show 0 ≤ z.re from le_of_lt hz)
      (isClosed_le continuous_const continuous_re)
  have hdc : DiffContOnCl ℂ G {z : ℂ | 0 < z.re} :=
    ⟨fun w hw => (h_le_3399 w (le_of_lt hw)).differentiableWithinAt,
      fun w hw => (h_le_3399 w (nonvanishing_on_closed_ball_of_frequently hw)).continuousAt.continuousWithinAt⟩
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∃ c < (2 : ℝ), ∃ B',
      G =O[Bornology.cobounded ℂ ⊓ Filter.principal {z : ℂ | 0 < z.re}]
        fun z => Real.exp (B' * ‖z‖ ^ c) := by
    refine ⟨0, two_pos, 0, Asymptotics.IsBigO.of_bound (max A 0) ?_⟩
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with z hz
    rw [zero_mul, Real.exp_zero, norm_one, mul_one]
    exact (h_subset_71 z (le_of_lt hz)).trans (le_max_left _ _)
  have twisted_real_part_cosine_bound : IsBoundedUnder (· ≤ ·) atTop fun x : ℝ => ‖G x‖ :=
    ⟨A, Filter.eventually_map.2 (Filter.eventually_atTop.2 ⟨0, fun x hx => h_subset_71 x (by simpa using hx)⟩)⟩
  have h_loc_17980 : ∀ x : ℝ, ‖G (x * I)‖ ≤ B := fun x => by
    have h : I * ((x : ℂ) * I) - (η : ℂ) * I = ((-x : ℝ) : ℂ) - (η : ℂ) * I := by
      push_cast; linear_combination (x : ℂ) * I_sq
    simpa only [hG, h] using hB (-x)
  have key := PhragmenLindelof.right_half_plane_of_bounded_on_real hdc parabolic_lie_automorphism_exp_of_nilpotent_ad twisted_real_part_cosine_bound h_loc_17980
    (z := (η : ℂ)) (by simpa using hη)
  have h0 : I * (η : ℂ) - (η : ℂ) * I = 0 := by ring
  simpa only [hG, h0] using key

end SiegelGeometry.BoundaryDifferentiability
