module
public import P.TruncatedSeriesSeminorm_M47859
public import Mathlib.Analysis.SpecialFunctions.Artanh

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

open scoped ComplexConjugate

private theorem upper_half_plane_factor_eq (z : ℍ) (w : ℂ) :
    upper_half_plane_factor z w = (z.re : ℂ) + (z.im : ℂ) * (Complex.I * (1 + w) / (1 - w)) :=
  rfl

private theorem coe_eq_re_add_im_mul_i (z : ℍ) : (z : ℂ) = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

private theorem conj_upper_half_plane (z : ℍ) : conj (z : ℂ) = (z.re : ℂ) - (z.im : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

private theorem one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  simp [← h] at hw

private theorem upper_half_plane_factor_sub_self (z : ℍ) {w : ℂ} (hw : 1 - w ≠ 0) :
    upper_half_plane_factor z w - z = (z.im : ℂ) * Complex.I * (2 * w) / (1 - w) := by
  rw [upper_half_plane_factor_eq, coe_eq_re_add_im_mul_i]
  field_simp
  ring

private theorem upper_half_plane_factor_sub_conj (z : ℍ) {w : ℂ} (hw : 1 - w ≠ 0) :
    upper_half_plane_factor z w - conj (z : ℂ) = (z.im : ℂ) * Complex.I * 2 / (1 - w) := by
  rw [upper_half_plane_factor_eq, conj_upper_half_plane]
  field_simp
  ring

theorem upper_half_plane_factor_zero (z : ℍ) : upper_half_plane_factor z 0 = z := by
  rw [upper_half_plane_factor_eq, coe_eq_re_add_im_mul_i]
  simp

theorem upper_half_plane_factor_im (z : ℍ) {w : ℂ} (hw : ‖w‖ < 1) :
    (upper_half_plane_factor z w).im = z.im * (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  have h1 : Complex.normSq (1 - w) ≠ 0 :=
    (Complex.normSq_pos.mpr (one_sub_ne_zero_of_norm_lt_one hw)).ne'
  rw [upper_half_plane_factor_eq, mul_div_assoc, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.div_re, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.sub_im,
    Complex.one_im, Complex.normSq_apply] at h1 ⊢
  field_simp
  ring

theorem upper_half_plane_factor_im_pos (z : ℍ) {w : ℂ} (hw : ‖w‖ < 1) : 0 < (upper_half_plane_factor z w).im := by
  rw [upper_half_plane_factor_im z hw]
  have h1 : 0 < ‖1 - w‖ := norm_pos_iff.mpr (one_sub_ne_zero_of_norm_lt_one hw)
  have h2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have := z.im_pos
  positivity

theorem analytic_on_nhd_upper_half_plane_factor (z : ℍ) : AnalyticOnNhd ℂ (upper_half_plane_factor z) (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro w hw
  have h1 : 1 - w ≠ 0 := one_sub_ne_zero_of_norm_lt_one (by simpa using hw)
  rw [show upper_half_plane_factor z = fun w ↦ (z.re : ℂ) + (z.im : ℂ) * (Complex.I * (1 + w) / (1 - w)) from
    funext (upper_half_plane_factor_eq z)]
  fun_prop (disch := exact h1)

theorem half_plane_factor_inj_on_ball (z : ℍ) : Set.InjOn (upper_half_plane_factor z) (Metric.ball 0 1) := by
  intro w₁ hw₁ w₂ hw₂ h
  have h₁ : 1 - w₁ ≠ 0 := one_sub_ne_zero_of_norm_lt_one (by simpa using hw₁)
  have h₂ : 1 - w₂ ≠ 0 := one_sub_ne_zero_of_norm_lt_one (by simpa using hw₂)
  have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
  simp only [upper_half_plane_factor_eq, add_right_inj] at h
  field_simp at h
  linear_combination h / 2

theorem dist_factor_eq_twice_artanh (z : ℍ) {w : ℂ} (hw : ‖w‖ < 1) :
    dist z (ofComplex (upper_half_plane_factor z w)) = 2 * Real.artanh ‖w‖ := by
  have h1 := one_sub_ne_zero_of_norm_lt_one hw
  have h_loc_21736 : 0 < ‖1 - w‖ := norm_pos_iff.mpr h1
  have hy := z.im_pos
  have hζ : ((ofComplex (upper_half_plane_factor z w) : ℍ) : ℂ) = upper_half_plane_factor z w := by
    rw [ofComplex_apply_of_im_pos (upper_half_plane_factor_im_pos z hw)]
  have e1 : ‖(z : ℂ) - upper_half_plane_factor z w‖ = 2 * z.im * ‖w‖ / ‖1 - w‖ := by
    rw [norm_sub_rev, upper_half_plane_factor_sub_self z h1]
    simp [abs_of_pos hy]
    ring
  have e2 : ‖(z : ℂ) - conj (upper_half_plane_factor z w)‖ = 2 * z.im / ‖1 - w‖ := by
    rw [← Complex.norm_conj, map_sub, Complex.conj_conj, norm_sub_rev, upper_half_plane_factor_sub_conj z h1]
    simp [abs_of_pos hy]
    ring
  have ht := tanh_half_dist z (ofComplex (upper_half_plane_factor z w))
  rw [hζ, Complex.dist_eq, Complex.dist_eq, e1, e2] at ht
  have ht' : Real.tanh (dist z (ofComplex (upper_half_plane_factor z w)) / 2) = ‖w‖ := by
    rw [ht]
    field_simp
  rw [← ht', Real.artanh_tanh]
  ring

theorem image_disc_eq_hyperbolic_ball (z : ℍ) (ρ : ℝ) :
    upper_half_plane_factor z '' Metric.ball 0 (Real.tanh (ρ / 2)) = (↑) '' Metric.ball z ρ := by
  ext ζ
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_ball_zero_iff] at hw
    have hw1 : ‖w‖ < 1 := hw.trans (Real.tanh_lt_one _)
    refine ⟨ofComplex (upper_half_plane_factor z w), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_comm, dist_factor_eq_twice_artanh z hw1]
      have := Real.artanh_lt_artanh (by linarith [norm_nonneg w]) (Real.tanh_lt_one _) hw
      rw [Real.artanh_tanh] at this
      linarith
    · rw [ofComplex_apply_of_im_pos (upper_half_plane_factor_im_pos z hw1)]
  · rintro ⟨ζ, hζ, rfl⟩
    rw [Metric.mem_ball] at hζ
    have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
    have hq : (ζ : ℂ) - conj (z : ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith [ζ.im_pos, z.im_pos]
    have hn : ‖((ζ : ℂ) - z) / ((ζ : ℂ) - conj (z : ℂ))‖ = Real.tanh (dist z ζ / 2) := by
      rw [tanh_half_dist, Complex.dist_eq, Complex.dist_eq, norm_div, norm_sub_rev (ζ : ℂ),
        ← Complex.norm_conj ((z : ℂ) - conj (ζ : ℂ)), map_sub, Complex.conj_conj,
        norm_sub_rev (conj (z : ℂ))]
    refine ⟨((ζ : ℂ) - z) / ((ζ : ℂ) - conj (z : ℂ)), ?_, ?_⟩
    · rw [mem_ball_zero_iff, hn]
      have hd : dist z ζ / 2 < ρ / 2 := by rw [dist_comm]; linarith
      have := Real.neg_one_lt_tanh (dist z ζ / 2)
      have := Real.tanh_lt_one (dist z ζ / 2)
      rwa [← Real.artanh_lt_artanh_iff ⟨by assumption, by assumption⟩
        ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩, Real.artanh_tanh, Real.artanh_tanh]
    · rw [upper_half_plane_factor_eq]
      rw [conj_upper_half_plane] at hq ⊢
      rw [coe_eq_re_add_im_mul_i z]
      generalize (ζ : ℂ) = a at hq ⊢
      generalize (z.re : ℂ) = x at hq ⊢
      generalize (z.im : ℂ) = y at hy hq ⊢
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      rw [one_add_div hq, one_sub_div hq]
      have hd : a - (x - y * Complex.I) - (a - (x + y * Complex.I)) = 2 * y * Complex.I := by ring
      rw [hd]
      field_simp
      ring

end UpperHalfPlane
