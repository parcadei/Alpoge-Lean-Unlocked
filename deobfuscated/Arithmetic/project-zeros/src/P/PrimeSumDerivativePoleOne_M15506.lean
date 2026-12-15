module

public import P.DedekindZetaCondition_M87040
public import P.ExistsPrimitiveOnHalfPlane_M53963
public import P.IsOpenRightHalfPlane_M66954
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

namespace com_125

open Complex Filter Topology Set NumberField

theorem prime_sum_derivative_pole_one (K : Type*) [Field K] [NumberField K] {P h G : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h {w : ℂ | 1 / 2 < w.re})
    (hG : DifferentiableOn ℂ G {w : ℂ | 1 / 2 < w.re})
    (hP : ∀ w : ℂ, 1 < w.re → HasDerivAt P (-(G w + 1 / (w - 1))) w)
    (hζ : ∀ w : ℂ, 1 < w.re → dedekindZeta K w = exp (P w + h w)) :
    number_field_strip_condition K (1 / 2) := by
  have h_loc_2946 := is_open_right_half_plane (1 / 2)
  have hφ : DifferentiableOn ℂ (fun w => deriv h w - G w) {w : ℂ | 1 / 2 < w.re} :=
    (hh.deriv h_loc_2946).sub hG
  obtain ⟨U, hU⟩ := exists_primitive_on_half_plane hφ
  set Ψ : ℂ → ℂ := fun w => log (w - 1) + P w + h w with hΨ
  have h_le_556 : ∀ w : ℂ, 1 < w.re → HasDerivAt Ψ (deriv h w - G w) w := by
    intro w hw
    have hw1 : w - 1 ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by simp; linarith))
    have exh_100 : HasDerivAt (fun t => log (t - 1)) (1 / (w - 1)) w :=
      ((hasDerivAt_id w).sub_const 1).clog hw1
    have h_loc_9557 : HasDerivAt h (deriv h w) w :=
      (hh.differentiableAt (h_loc_2946.mem_nhds (by simp only [mem_ofPred_eq]; linarith))).hasDerivAt
    convert (exh_100.add (hP w hw)).add h_loc_9557 using 1
    ring
  have bounded_field_representation_one := is_open_right_half_plane 1
  have hsub : {w : ℂ | 1 < w.re} ⊆ {w : ℂ | 1 / 2 < w.re} := fun w hw => by
    simp only [mem_ofPred_eq] at hw ⊢
    linarith
  have hD : DifferentiableOn ℂ (fun w => U w - Ψ w) {w : ℂ | 1 < w.re} := fun w hw =>
    ((hU w (hsub hw)).differentiableAt.sub (h_le_556 w hw).differentiableAt).differentiableWithinAt
  have hD' : EqOn (deriv fun w => U w - Ψ w) 0 {w : ℂ | 1 < w.re} := fun w hw => by
    have hd := ((hU w (hsub hw)).sub (h_le_556 w hw)).deriv
    rw [sub_self] at hd
    rw [Pi.zero_apply]
    exact hd
  obtain ⟨a, ha⟩ := bounded_field_representation_one.exists_is_const_of_deriv_eq_zero (convex_halfSpace_re_gt 1).isPreconnected
    hD hD'
  refine ⟨fun w => exp (U w - a), fun w hw => ?_, fun w hw => ?_, fun w _ => exp_ne_zero _⟩
  · exact ((hU w hw).differentiableAt.sub_const a).cexp.differentiableWithinAt
  · have h1 : U w - a = Ψ w := by linear_combination ha w hw
    have hw0 : w - 1 ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp only [sub_re, one_re, zero_re] at this
      linarith
    simp only [h1, hΨ, hζ w hw, add_assoc, exp_add, exp_log hw0]

end com_125
