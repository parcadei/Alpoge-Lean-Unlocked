import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.NormShiftedThetaTermLe_M64300

namespace Deduction_1
namespace Core
namespace ComplexIntegration

open Complex Filter Topology MeasureTheory

theorem log_deriv_real_gamma (s : ℂ) (hs : 0 < s.re) :
    logDeriv Gammaℝ s = -(Real.log Real.pi : ℂ) / 2 + digamma (s / 2) / 2 := by
  have h2 : 0 < (s / 2).re := by
    rw [Complex.div_ofNat_re]; linarith
  have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hnp : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
    intro m h
    rw [h] at h2
    simp at h2
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hG : DifferentiableAt ℂ Gamma (s / 2) := differentiableAt_Gamma _ hnp
  have hg : HasDerivAt (fun z : ℂ => z / 2) (1 / 2) s := (hasDerivAt_id s).div_const 2
  have hcp : HasDerivAt (fun z : ℂ => ((Real.pi : ℝ) : ℂ) ^ (-z / 2))
      (((Real.pi : ℝ) : ℂ) ^ (-s / 2) * Complex.log ((Real.pi : ℝ) : ℂ) * (-1 / 2)) s := by
    have h1 : HasDerivAt (fun z : ℂ => -z / 2) (-1 / 2) s := (hasDerivAt_id s).neg.div_const 2
    exact h1.const_cpow (Or.inl hpi)
  have eva_108 : ((Real.pi : ℝ) : ℂ) ^ (-s / 2) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hpi)
  have heq : Gammaℝ = (fun z : ℂ => ((Real.pi : ℝ) : ℂ) ^ (-z / 2)) * (fun z => Gamma (z / 2)) := by
    funext z; rfl
  have hcomp : logDeriv (fun z : ℂ => Gamma (z / 2)) s = digamma (s / 2) * (1 / 2) := by
    have := logDeriv_comp (f := Gamma) (g := fun z : ℂ => z / 2) (x := s) hG hg.differentiableAt
    rw [hg.deriv] at this
    exact this
  have exh_100 : logDeriv (fun z : ℂ => ((Real.pi : ℝ) : ℂ) ^ (-z / 2)) s
      = -(Real.log Real.pi : ℂ) / 2 := by
    rw [logDeriv_apply, hcp.deriv, ← ofReal_log Real.pi_pos.le]
    field_simp
  have h_le_3399 : DifferentiableAt ℂ (fun z : ℂ => Gamma (z / 2)) s :=
    hG.comp (f := fun z : ℂ => z / 2) s hg.differentiableAt
  rw [heq, logDeriv_mul (f := fun z : ℂ => ((Real.pi : ℝ) : ℂ) ^ (-z / 2))
    (g := fun z : ℂ => Gamma (z / 2)) s eva_108 (Gamma_ne_zero_of_re_pos h2) hcp.differentiableAt
    h_le_3399, exh_100, hcomp]
  ring

theorem has_sum_log_deriv_gamma_real (s : ℂ) (hs : 0 < s.re) :
    HasSum (fun k : ℕ => (1 / ((k : ℂ) + 1) - 2 / (2 * (k : ℂ) + s)) / 2)
      (logDeriv Gammaℝ s + (Real.log Real.pi : ℂ) / 2 +
        (Real.eulerMascheroniConstant : ℂ) / 2) := by
  have h2 : 0 < (s / 2).re := by
    rw [Complex.div_ofNat_re]; linarith
  have hnp : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
    intro m h
    rw [h] at h2
    simp at h2
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have H := (has_sum_digamma_add_euler_constant (s / 2) hnp).div_const 2
  convert H using 1
  · funext k
    rw [show (k : ℂ) + s / 2 = (2 * (k : ℂ) + s) / 2 by ring, one_div_div]
  · rw [log_deriv_real_gamma s hs]
    ring

end ComplexIntegration
end Core
end Deduction_1
