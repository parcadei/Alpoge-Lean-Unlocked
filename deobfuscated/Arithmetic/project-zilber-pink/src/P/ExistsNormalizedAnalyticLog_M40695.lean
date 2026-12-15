import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015

namespace Deduction_1
namespace Core
namespace is_admissible_height_set

open Complex Filter Topology Metric

theorem exists_normalized_analytic_log (g : ℂ → ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball c r)) (eva_108 : ∀ z ∈ ball c r, g z ≠ 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c r) ∧ h c = 0 ∧
      (∀ z ∈ ball c r, Complex.exp (h z) = g z / g c) ∧
      ∀ z ∈ ball c r, deriv h z = logDeriv g z := by
  have hU : IsOpen (ball c r) := isOpen_ball
  have hc : c ∈ ball c r := mem_ball_self hr
  have mem_bot_of_is_algebraic : g c ≠ 0 := eva_108 c hc
  have han : AnalyticOnNhd ℂ g (ball c r) := hg.analyticOnNhd hU
  have con_105 : DifferentiableOn ℂ (deriv g) (ball c r) := han.deriv.differentiableOn
  have h_diff_61 : DifferentiableOn ℂ (logDeriv g) (ball c r) := by
    have h0 : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball c r) := con_105.div hg eva_108
    convert h0 using 1
    funext z
    exact logDeriv_apply g z
  obtain ⟨H, h_ne_zero_173, hH⟩ := h_diff_61.isExactOn_ball.with_val_at c 0
  refine ⟨H, ?_, h_ne_zero_173, ?_, ?_⟩
  · intro z hz
    exact (hH z hz).differentiableAt.differentiableWithinAt
  · intro z hz
    have hgd : ∀ w ∈ ball c r, HasDerivAt g (deriv g w) w := fun w hw =>
      (hg.differentiableAt (hU.mem_nhds hw)).hasDerivAt
    have hu : ∀ w ∈ ball c r,
        HasDerivAt (fun v => g v * Complex.exp (-(H v))) 0 w := by
      intro w hw
      have h1 := (hgd w hw).mul ((hH w hw).neg.cexp)
      convert h1 using 1
      have hw0 : g w ≠ 0 := eva_108 w hw
      rw [logDeriv_apply]
      field_simp
      ring
    have hconst : g z * Complex.exp (-(H z)) = g c * Complex.exp (-(H c)) :=
      hU.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
        (fun w hw => (hu w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => (hu w hw).deriv) hz hc
    rw [h_ne_zero_173, neg_zero, Complex.exp_zero, mul_one, Complex.exp_neg] at hconst
    have hE : Complex.exp (H z) ≠ 0 := Complex.exp_ne_zero (H z)
    rw [eq_div_iff mem_bot_of_is_algebraic, ← hconst]
    field_simp
  · intro z hz
    exact (hH z hz).deriv

end is_admissible_height_set
end Core
end Deduction_1
