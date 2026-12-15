import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.ExistsNormalizedAnalyticLog_M40695

namespace Deduction_1
namespace Core
namespace is_admissible_height_set

open Complex Filter Topology Metric

theorem norm_deriv_le_of_log_growth (g : ℂ → ℂ) (c : ℂ) (R B : ℝ) (hR : 0 < R) (hB : 0 < B)
    (hg : DifferentiableOn ℂ g (ball c (4 * R))) (eva_108 : ∀ z ∈ ball c (4 * R), g z ≠ 0)
    (noe_100 : ∀ z ∈ ball c (4 * R), Real.log ‖g z‖ - Real.log ‖g c‖ ≤ B) :
    ‖deriv (logDeriv g) c‖ ≤ 4 * B / R ^ 2 := by
  obtain ⟨h, hh, h0, parabolic_lie_automorphism_exp_of_nilpotent_ad, has_deriv_at_radial_eval⟩ := exists_normalized_analytic_log g c (4 * R) (by positivity) hg eva_108
  have hc : c ∈ ball c (4 * R) := mem_ball_self (by positivity)
  have twisted_real_part_cosine_bound : ∀ z ∈ ball c (4 * R), (h z).re ≤ B := by
    intro z hz
    have hn := congrArg (fun w : ℂ => ‖w‖) (parabolic_lie_automorphism_exp_of_nilpotent_ad z hz)
    simp only [Complex.norm_exp, norm_div] at hn
    have exh_100 : (h z).re = Real.log (‖g z‖ / ‖g c‖) := by rw [← hn, Real.log_exp]
    rw [exh_100, Real.log_div (norm_ne_zero_iff.mpr (eva_108 z hz)) (norm_ne_zero_iff.mpr (eva_108 c hc))]
    exact noe_100 z hz
  have hmaps : ∀ w ∈ ball (0 : ℂ) (4 * R), c + w ∈ ball c (4 * R) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact hw
  have hf : DifferentiableOn ℂ (fun w => h (c + w)) (ball (0 : ℂ) (4 * R)) := by
    refine hh.comp ?_ hmaps
    exact ((differentiable_const c).add differentiable_id).differentiableOn
  have hf₁ : Set.MapsTo (fun w => h (c + w)) (ball (0 : ℂ) (4 * R)) {z | z.re ≤ B} := by
    intro w hw
    exact twisted_real_part_cosine_bound _ (hmaps w hw)
  have h_loc_20819 : ∀ z ∈ sphere c R, ‖h z‖ ≤ 2 * B := by
    intro z hz
    have hme_111 : ‖z - c‖ = R := mem_sphere_iff_norm.mp hz
    have hw : z - c ∈ ball (0 : ℂ) (4 * R) := by
      rw [mem_ball_zero_iff, hme_111]; linarith
    have hbc := Complex.borelCaratheodory_zero (f := fun w => h (c + w)) hB hf hf₁
      (by positivity) hw (by simpa using h0)
    simp only [add_sub_cancel, hme_111] at hbc
    have h3 : 2 * B * R / (4 * R - R) = 2 * B / 3 := by
      field_simp; ring
    rw [h3] at hbc
    linarith
  have nonvanishing_on_closed_ball_of_frequently : DiffContOnCl ℂ h (ball c R) :=
    hh.diffContOnCl_ball (closedBall_subset_ball (by linarith))
  have h_loc_22550 := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hR nonvanishing_on_closed_ball_of_frequently h_loc_20819
  have exists_strip_exp_power : iteratedDeriv 2 h c = deriv (deriv h) c := by
    rw [iteratedDeriv_eq_iterate]; rfl
  have exi_115 : deriv h =ᶠ[𝓝 c] logDeriv g :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hc) has_deriv_at_radial_eval
  rw [exists_strip_exp_power, exi_115.deriv_eq] at h_loc_22550
  have hfac : ((Nat.factorial 2 : ℕ) : ℝ) * (2 * B) / R ^ 2 = 4 * B / R ^ 2 := by
    norm_num [Nat.factorial]; ring
  rw [hfac] at h_loc_22550
  exact h_loc_22550

end is_admissible_height_set
end Core
end Deduction_1
