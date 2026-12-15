import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.LogDerivRealGamma_M29839

namespace Deduction_1
namespace ComplexLogIntegrals

open Complex

private theorem re_digamma_le_log (y : ℝ) (hy : 0 < y) :
    (Complex.digamma (y : ℂ)).re ≤ Real.log y := by
  have hnp : ∀ m : ℕ, (y : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have h' := congrArg Complex.re h
    simp at h'
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hdc : HasDerivAt Complex.Gamma (deriv Complex.Gamma (y : ℂ)) (y : ℂ) :=
    (Complex.differentiableAt_Gamma _ hnp).hasDerivAt
  have hdr : HasDerivAt Real.Gamma (deriv Complex.Gamma (y : ℂ)).re y := by
    have h1 := hdc.real_of_complex
    simpa [Complex.Gamma_ofReal] using h1
  have hG : 0 < Real.Gamma y := Real.Gamma_pos_of_pos hy
  have exh_100 : HasDerivAt (Real.log ∘ Real.Gamma)
      ((deriv Complex.Gamma (y : ℂ)).re / Real.Gamma y) y := hdr.log hG.ne'
  have twisted_real_part_cosine_bound : (Complex.digamma (y : ℂ)).re = (deriv Complex.Gamma (y : ℂ)).re / Real.Gamma y := by
    rw [Complex.digamma_def, logDeriv_apply, Complex.Gamma_ofReal, Complex.div_ofReal_re]
  have hc := Real.convexOn_log_Gamma
  have key := hc.deriv_le_slope (show y ∈ Set.Ioi (0 : ℝ) from hy)
    (show y + 1 ∈ Set.Ioi (0 : ℝ) from by simp only [Set.mem_Ioi]; linarith)
    (by linarith) exh_100.differentiableAt
  rw [exh_100.deriv, slope_def_field, show y + 1 - y = (1 : ℝ) by ring, div_one] at key
  have hrec : (Real.log ∘ Real.Gamma) (y + 1) = (Real.log ∘ Real.Gamma) y + Real.log y := by
    simp only [Function.comp_apply, Real.Gamma_add_one hy.ne', Real.log_mul hy.ne' hG.ne',
      add_comm]
  rw [hrec, add_sub_cancel_left] at key
  rw [twisted_real_part_cosine_bound]
  exact key

theorem log_deriv_gamma_real_re_le (σ : ℝ) (hσ : 0 < σ) :
    (logDeriv Gammaℝ (σ : ℂ)).re ≤ Real.log (σ / (2 * Real.pi)) / 2 := by
  have hs : 0 < ((σ : ℂ)).re := by simpa using hσ
  rw [Core.ComplexIntegration.log_deriv_real_gamma _ hs]
  have h2 : (σ : ℂ) / 2 = ((σ / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h2]
  have hk := re_digamma_le_log (σ / 2) (by positivity)
  have twisted_real_part_cosine_bound : (-(Real.log Real.pi : ℂ) / 2 + Complex.digamma ((σ / 2 : ℝ) : ℂ) / 2).re
      = -Real.log Real.pi / 2 + (Complex.digamma ((σ / 2 : ℝ) : ℂ)).re / 2 := by
    rw [Complex.add_re, Complex.div_ofNat_re, Complex.div_ofNat_re, Complex.neg_re,
      Complex.ofReal_re]
  rw [twisted_real_part_cosine_bound]
  have hl : Real.log (σ / (2 * Real.pi)) = Real.log (σ / 2) - Real.log Real.pi := by
    rw [show σ / (2 * Real.pi) = (σ / 2) / Real.pi by ring,
      Real.log_div (by positivity) Real.pi_ne_zero]
  rw [hl]
  linarith

end ComplexLogIntegrals
end Deduction_1
