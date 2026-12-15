module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex

@[expose] public section

namespace com_125

open Complex Filter Topology Set

theorem is_open_right_half_plane (a : ℝ) : IsOpen {w : ℂ | a < w.re} :=
  isOpen_lt continuous_const continuous_re

theorem eq_on_half_plane_of_eq_right {f g : ℂ → ℂ} {a : ℝ} (ha : a < 1)
    (hf : DifferentiableOn ℂ f {w : ℂ | a < w.re}) (hg : DifferentiableOn ℂ g {w : ℂ | a < w.re})
    (hfg : ∀ w : ℂ, 1 < w.re → f w = g w) : EqOn f g {w : ℂ | a < w.re} := by
  have h2 : (2 : ℂ) ∈ {w : ℂ | a < w.re} := by
    simp only [mem_ofPred_eq, re_ofNat]
    linarith
  refine (hf.analyticOnNhd (is_open_right_half_plane a)).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd (is_open_right_half_plane a)) (convex_halfSpace_re_gt a).isPreconnected h2 ?_
  filter_upwards [(is_open_right_half_plane 1).mem_nhds (by simp : (2 : ℂ) ∈ {w : ℂ | 1 < w.re})]
    with w hw using hfg w hw

theorem critical_strip_margin_bounds {w : ℂ} (hw : 1 / 2 < w.re) :
    0 < max (1 / 4 : ℝ) (3 / 4 - w.re / 2) ∧ max (1 / 4 : ℝ) (3 / 4 - w.re / 2) < 1 / 2 ∧
      1 - max (1 / 4 : ℝ) (3 / 4 - w.re / 2) < w.re := by
  refine ⟨lt_max_of_lt_left (by norm_num), max_lt (by norm_num) (by linarith), ?_⟩
  have := le_max_right (1 / 4 : ℝ) (3 / 4 - w.re / 2)
  linarith

theorem exists_half_plane_extension {F : ℂ → ℂ}
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {w : ℂ | 1 - δ < w.re} ∧ ∀ w : ℂ, 1 < w.re → G w = F w) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re → G w = F w := by
  choose! G h_loc_19712 h_loc_23403 using h
  set d : ℂ → ℝ := fun w => max (1 / 4 : ℝ) (3 / 4 - w.re / 2) with hd
  have h_loc_19329 : ∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ < 1 / 2 → 0 < δ₂ → δ₂ < 1 / 2 →
      EqOn (G δ₁) (G δ₂) {w : ℂ | 1 - min δ₁ δ₂ < w.re} := by
    intro δ₁ δ₂ h₁ h₁' h₂ h₂'
    refine eq_on_half_plane_of_eq_right (by linarith [lt_min h₁ h₂])
      ((h_loc_19712 δ₁ h₁ h₁').mono fun w hw => ?_) ((h_loc_19712 δ₂ h₂ h₂').mono fun w hw => ?_)
      fun w hw => (h_loc_23403 δ₁ h₁ h₁' w hw).trans (h_loc_23403 δ₂ h₂ h₂' w hw).symm
    · simp only [mem_ofPred_eq] at hw ⊢
      linarith [min_le_left δ₁ δ₂]
    · simp only [mem_ofPred_eq] at hw ⊢
      linarith [min_le_right δ₁ δ₂]
  refine ⟨fun w => G (d w) w, fun w₀ hw₀ => ?_, fun w hw => ?_⟩
  · have h_lt_371 : 1 / 2 < w₀.re := hw₀
    obtain ⟨h0, h1, h2⟩ := critical_strip_margin_bounds h_lt_371
    have hopen : IsOpen ({w : ℂ | 1 - d w₀ < w.re} ∩ {w : ℂ | 1 / 2 < w.re}) :=
      (is_open_right_half_plane _).inter (is_open_right_half_plane _)
    have hmem : w₀ ∈ {w : ℂ | 1 - d w₀ < w.re} ∩ {w : ℂ | 1 / 2 < w.re} := ⟨h2, h_lt_371⟩
    have heq : (fun w => G (d w) w) =ᶠ[𝓝 w₀] G (d w₀) := by
      filter_upwards [hopen.mem_nhds hmem] with w ⟨hw1, exists_norm_reduction⟩
      obtain ⟨com_109, shifted_commutator_sandwich_eq_zero, mul_106⟩ := critical_strip_margin_bounds exists_norm_reduction
      refine h_loc_19329 (d w) (d w₀) com_109 shifted_commutator_sandwich_eq_zero h0 h1 ?_
      simp only [mem_ofPred_eq]
      rcases min_choice (d w) (d w₀) with hm | hm <;> rw [hm]
      · exact mul_106
      · exact hw1
    have hda : DifferentiableAt ℂ (G (d w₀)) w₀ :=
      (h_loc_19712 (d w₀) h0 h1).differentiableAt ((is_open_right_half_plane _).mem_nhds h2)
    exact (heq.differentiableAt_iff.2 hda).differentiableWithinAt
  · have hw' : 1 / 2 < w.re := by linarith
    obtain ⟨com_109, shifted_commutator_sandwich_eq_zero, -⟩ := critical_strip_margin_bounds hw'
    exact h_loc_23403 (d w) com_109 shifted_commutator_sandwich_eq_zero w hw

end com_125
