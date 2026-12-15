module

public import P.LaplaceIntegralRepresentation_M99335
public import P.IntegrableOfLinearExpBound_M12278
public import P.LaplaceTransformWindowKernel_M19752

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem analytic_at_zeta_auxiliary (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    {s : ℂ} (hs : 0 ≤ s.re) : AnalyticAt ℂ (zeta_auxiliary_function h R) s :=
  zeta_shift_nonvanishing_estimate hh hR hR' (by linarith)
    (riemannZeta_ne_zero_of_one_le_re (by simp only [Complex.add_re, Complex.one_re]; linarith))

theorem zeta_prime_series_regular_part (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w) :
    ((zeta_auxiliary_function h R 0).re : ℂ) = zeta_auxiliary_function h R 0 :=
  Complex.ext (by simp) (by simp [zeta_auxiliary_of_prime_expansion hh hR hR' hsum])

theorem prime_series_of_log_derivative (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {L : NNReal} (hL : LipschitzOnWith L window_kernel (Ici 0)) {s : ℂ} (hs : 0 < s.re) :
    dslope (zeta_auxiliary_function h R) 0 s = ∫ t in Ioi (0 : ℝ),
      ((window_kernel t - (zeta_auxiliary_function h R 0).re : ℝ) : ℂ) * Complex.exp (-s * t) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  have hi1 := integrable_laplace_kernel hL hs
  have norm_inv_two_mul_i_le_one : IntegrableOn (fun t : ℝ => (((zeta_auxiliary_function h R 0).re : ℝ) : ℂ) *
      Complex.exp (-s * t)) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (a := -s) (by simp; linarith) 0).const_mul _
  have h_loc_24996 : (fun t : ℝ => ((window_kernel t - (zeta_auxiliary_function h R 0).re : ℝ) : ℂ) *
      Complex.exp (-s * t)) = fun t : ℝ => (window_kernel t : ℂ) * Complex.exp (-s * t) -
      (((zeta_auxiliary_function h R 0).re : ℝ) : ℂ) * Complex.exp (-s * t) := by
    funext t
    push_cast
    ring
  rw [h_loc_24996, integral_sub hi1 norm_inv_two_mul_i_le_one, integral_const_mul, laplace_transform_window_kernel hsum hs,
    integral_exp_neg_mul_Ioi hs, zeta_prime_series_regular_part hh hR hR' hsum,
    dslope_of_ne _ hs0, slope_def_module, smul_eq_mul]
  field_simp
  ring

theorem zeta_prime_sum_estimate (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w) :
    Tendsto window_kernel atTop (𝓝 (zeta_auxiliary_function h R 0).re) := by
  obtain ⟨L, hL⟩ := window_kernel_lipschitz_on
  have hG : LipschitzOnWith L (fun t => window_kernel t - (zeta_auxiliary_function h R 0).re)
      (Ici 0) := by
    intro x hx y hy
    simpa [edist_sub_right] using hL hx hy
  have hF : ContinuousOn (dslope (zeta_auxiliary_function h R) 0) {s : ℂ | 0 ≤ s.re} := fun s hs =>
    (analytic_at_dslope (analytic_at_zeta_auxiliary hh hR hR' (by simp))
      (analytic_at_zeta_auxiliary hh hR hR' hs)).continuousAt.continuousWithinAt
  have ht := laplace_integral_representation hG hF
    (fun s hs => prime_series_of_log_derivative hh hR hR' hsum hL hs)
  simpa using ht.add_const (zeta_auxiliary_function h R 0).re

end com_125
