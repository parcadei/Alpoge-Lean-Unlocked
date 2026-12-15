module

public import P.WindowKernelLipschitzOn_M28431
public import P.ExistsAnalyticPrimeSeriesCorrection_M69285

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology

open Set

noncomputable def complex_remainder (h R : ℂ → ℂ) (w : ℂ) : ℂ :=
  if w = 1 then R 1 - h 1 else -deriv riemannZeta w / riemannZeta w - 1 / (w - 1) - h w

noncomputable def zeta_auxiliary_function (h R : ℂ → ℂ) (s : ℂ) : ℂ :=
  (complex_remainder h R (s + 1) - s - 2) / (s + 1) ^ 2

variable {h R : ℂ → ℂ}

theorem analytic_regularized_zeta_of_ne_one (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    {w : ℂ} (hw1 : w ≠ 1) (twisted_real_part_cosine_bound : 1 / 2 < w.re) (hz : riemannZeta w ≠ 0) :
    AnalyticAt ℂ (complex_remainder h R) w := by
  have exi_115 : (fun z : ℂ => -(deriv riemannZeta z / riemannZeta z) - 1 / (z - 1) - h z)
      =ᶠ[𝓝 w] complex_remainder h R := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hw1] with z coordinate_height_bound_one
    have h_loc_1255 : z ≠ 1 := coordinate_height_bound_one
    simp only [complex_remainder, h_loc_1255, ↓reduceIte, neg_div]
  refine AnalyticAt.congr ?_ exi_115
  have h1 := analytic_at_zeta_log_deriv hw1 hz
  have h2 : AnalyticAt ℂ (fun z : ℂ => 1 / (z - 1)) w :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hw1)
  exact (h1.neg.sub h2).sub (hh w twisted_real_part_cosine_bound)

theorem analytic_regularized_zeta_one (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w) :
    AnalyticAt ℂ (complex_remainder h R) 1 := by
  have exi_115 : (fun w : ℂ => R w - h w) =ᶠ[𝓝 1] complex_remainder h R := by
    apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
    · filter_upwards [hR', self_mem_nhdsWithin] with w hw hw1
      have h_loc_3062 : w ≠ 1 := hw1
      simp only [complex_remainder, h_loc_3062, ↓reduceIte]
      rw [hw]
      ring
    · simp [complex_remainder]
  exact (hR.sub (hh 1 (by norm_num))).congr exi_115

theorem analytic_regularized_zeta (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    {w : ℂ} (twisted_real_part_cosine_bound : 1 / 2 < w.re) (hz : riemannZeta w ≠ 0) :
    AnalyticAt ℂ (complex_remainder h R) w := by
  by_cases hw1 : w = 1
  · subst hw1
    exact analytic_regularized_zeta_one hh hR hR'
  · exact analytic_regularized_zeta_of_ne_one hh hw1 twisted_real_part_cosine_bound hz

theorem prime_log_series_eq_pole_add_remainder
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {w : ℂ} (hw : 1 < w.re) :
    ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) = 1 / (w - 1) + complex_remainder h R w := by
  have hw1 : w ≠ 1 := by
    rintro rfl
    norm_num at hw
  simp only [complex_remainder, hw1, ↓reduceIte]
  rw [hsum w hw]
  ring

theorem zeta_shift_nonvanishing_estimate (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    {s : ℂ} (twisted_real_part_cosine_bound : -1 / 2 < s.re) (hz : riemannZeta (s + 1) ≠ 0) :
    AnalyticAt ℂ (zeta_auxiliary_function h R) s := by
  have h_cont_6 : 1 / 2 < (s + 1).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hs1 : (s + 1) ^ 2 ≠ 0 := by
    refine pow_ne_zero _ fun h0 => ?_
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hQ : AnalyticAt ℂ (fun z : ℂ => complex_remainder h R (z + 1)) s :=
    AnalyticAt.comp (g := complex_remainder h R) (f := fun z : ℂ => z + 1) (x := s)
      (analytic_regularized_zeta hh hR hR' h_cont_6 hz) (analyticAt_id.add analyticAt_const)
  exact ((hQ.sub analyticAt_id).sub analyticAt_const).div
    ((analyticAt_id.add analyticAt_const).pow 2) hs1

end com_125
