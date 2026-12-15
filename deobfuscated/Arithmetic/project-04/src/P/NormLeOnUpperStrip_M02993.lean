module
public import P.TruncatedSeriesSeminorm_M47859
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

theorem norm_le_on_upper_strip {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    {Y C : ℝ} (hY : 0 < Y) (hB : ∃ B, ∀ ζ : ℍ, Y ≤ ζ.im → ‖F ζ‖ ≤ B)
    (hC : ∀ x : ℝ, ‖F (ofComplex (x + Y * I))‖ ≤ C) {ζ : ℍ} (hζ : Y ≤ ζ.im) : ‖F ζ‖ ≤ C := by
  obtain ⟨B, hB⟩ := hB
  have hd : DifferentiableOn ℂ (F ∘ ofComplex) {z | 0 < z.im} := mdifferentiable_iff.mp hF
  set H : ℂ → ℂ := fun w ↦ F (ofComplex (I * w + Y * I)) with hH
  have h_lt_513 : ∀ w : ℂ, (I * w + Y * I).im = w.re + Y := fun w ↦ by simp
  have h_loc_20960 : DifferentiableOn ℂ H {w | 0 ≤ w.re} := by
    intro w hw
    have hpos : 0 < (I * w + Y * I).im := by rw [h_lt_513]; exact add_pos_of_nonneg_of_pos hw hY
    have h1 : DifferentiableAt ℂ (F ∘ ofComplex) (I * w + Y * I) :=
      hd.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hpos)
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ I * w + Y * I) w := by fun_prop
    exact (h1.comp w h2).differentiableWithinAt
  have nonvanishing_on_closed_ball_of_frequently : closure {w : ℂ | 0 < w.re} ⊆ {w | 0 ≤ w.re} :=
    closure_minimal (Set.ofPred_subset_ofPred.2 fun _ hw ↦ hw.le)
      (isClosed_le continuous_const Complex.continuous_re)
  have h_le_1179 : DiffContOnCl ℂ H {w | 0 < w.re} := (h_loc_20960.mono nonvanishing_on_closed_ball_of_frequently).diffContOnCl
  have noe_100 : ∀ w : ℂ, 0 ≤ w.re → ‖H w‖ ≤ B := by
    intro w hw
    have hpos : 0 < (I * w + Y * I).im := by rw [h_lt_513]; exact add_pos_of_nonneg_of_pos hw hY
    apply hB
    rw [ofComplex_apply_of_im_pos hpos]
    change Y ≤ (I * w + Y * I).im
    rw [h_lt_513]
    linarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∃ c < (2 : ℝ), ∃ B' : ℝ,
      H =O[Bornology.cobounded ℂ ⊓ Filter.principal {w : ℂ | 0 < w.re}]
        fun w ↦ Real.exp (B' * ‖w‖ ^ c) := by
    refine ⟨0, two_pos, 0, Asymptotics.IsBigO.of_bound B ?_⟩
    refine Filter.eventually_inf_principal.2 (Filter.Eventually.of_forall fun w hw ↦ ?_)
    simp only [zero_mul, Real.exp_zero, norm_one, mul_one]
    exact noe_100 w (le_of_lt hw)
  have twisted_real_part_cosine_bound : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop fun x : ℝ ↦ ‖H x‖ :=
    Filter.isBoundedUnder_of_eventually_le
      (Filter.eventually_atTop.2 ⟨0, fun x hx ↦ noe_100 x (by simpa using hx)⟩)
  have has_fderiv_at_im_of_has_deriv_at : ∀ x : ℝ, ‖H (x * I)‖ ≤ C := by
    intro x
    have hx : I * ((x : ℂ) * I) + Y * I = ((-x : ℝ) : ℂ) + Y * I := by
      push_cast
      linear_combination (x : ℂ) * I_sq
    simp only [hH]
    rw [hx]
    exact hC (-x)
  have key := PhragmenLindelof.right_half_plane_of_bounded_on_real h_le_1179 parabolic_lie_automorphism_exp_of_nilpotent_ad twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at
    (z := -I * (ζ : ℂ) - Y) (by simp; linarith [hζ])
  have hz : I * (-I * (ζ : ℂ) - Y) + Y * I = ζ := by
    rw [coe_I]
    linear_combination (-(ζ : ℂ)) * Complex.I_sq
  simp only [hH] at key
  rwa [hz, ofComplex_apply] at key

end UpperHalfPlane

