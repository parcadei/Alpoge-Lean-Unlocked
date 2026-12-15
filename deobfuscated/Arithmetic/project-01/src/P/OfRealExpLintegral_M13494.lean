import Mathlib

open MeasureTheory
open scoped ENNReal

namespace w_arith.Hyperbolic_1.DifferentialIntegration.measure_bound_of_analytic_estimates_1.ExponentialIntegralBounds

theorem of_real_exp_lintegral {α : Type*} [MeasurableSpace α] (μ : Measure α) (hμ : μ Set.univ ≤ 1)
    {L : α → ℝ} (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hfin : ∫⁻ x, ENNReal.ofReal (L x) ∂μ ≠ ⊤) :
    ENNReal.ofReal (Real.exp (∫⁻ x, ENNReal.ofReal (L x) ∂μ).toReal) ≤
      1 + ∫⁻ x, ENNReal.ofReal (Real.exp (L x) - 1) ∂μ := by
  set I := ∫⁻ x, ENNReal.ofReal (L x) ∂μ with hI
  set t := I.toReal with ht
  have exc_101 : 0 ≤ t := ENNReal.toReal_nonneg
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 0 < Real.exp t := Real.exp_pos t
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ x, ENNReal.ofReal (Real.exp t - 1) + ENNReal.ofReal (Real.exp t) * ENNReal.ofReal (L x) ≤
      ENNReal.ofReal (Real.exp (L x) - 1) + ENNReal.ofReal (Real.exp t * t) := by
    intro x
    have h1 : Real.exp t * (L x - t + 1) ≤ Real.exp (L x) := by
      have := Real.add_one_le_exp (L x - t)
      calc Real.exp t * (L x - t + 1) ≤ Real.exp t * Real.exp (L x - t) := by gcongr
        _ = Real.exp (L x) := by rw [← Real.exp_add]; ring_nf
    have e1 : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp exc_101)
    have e2 : 0 ≤ Real.exp (L x) - 1 := sub_nonneg.mpr (Real.one_le_exp (h0 x))
    rw [← ENNReal.ofReal_mul parabolic_lie_automorphism_exp_of_nilpotent_ad.le, ← ENNReal.ofReal_add e1 (mul_nonneg parabolic_lie_automorphism_exp_of_nilpotent_ad.le (h0 x)),
      ← ENNReal.ofReal_add e2 (mul_nonneg parabolic_lie_automorphism_exp_of_nilpotent_ad.le exc_101)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [h1]
  have hint := lintegral_mono (μ := μ) exists_ad_nilpotent_eigenvector_of_row_pairings
  rw [lintegral_add_left measurable_const, lintegral_const,
    lintegral_const_mul _ (hL.ennreal_ofReal), lintegral_add_right _ measurable_const,
    lintegral_const] at hint
  set X := ∫⁻ x, ENNReal.ofReal (Real.exp (L x) - 1) ∂μ with hX
  by_cases h_loc_10009 : X = ⊤
  · simp [h_loc_10009]
  have h_ne_213 : μ Set.univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hμ
  have h_loc_16964 : (μ Set.univ).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hμ
  have h_loc_17422 := ENNReal.toReal_mono (by finiteness) hint
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal parabolic_lie_automorphism_exp_of_nilpotent_ad.le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.one_le_exp exc_101)),
    ENNReal.toReal_ofReal (mul_nonneg parabolic_lie_automorphism_exp_of_nilpotent_ad.le exc_101)] at h_loc_17422
  have hlo_102 : Real.exp t * (1 - t) ≤ 1 := by
    have := Real.add_one_le_exp (-t)
    calc Real.exp t * (1 - t) ≤ Real.exp t * Real.exp (-t) := by gcongr; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  rw [← ENNReal.ofReal_toReal h_loc_10009, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  rw [← ht] at h_loc_17422
  nlinarith [mul_nonneg (sub_nonneg.mpr h_loc_16964) (by nlinarith [hlo_102] : (0:ℝ) ≤ Real.exp t * t - (Real.exp t - 1))]

end w_arith.Hyperbolic_1.DifferentialIntegration.measure_bound_of_analytic_estimates_1.ExponentialIntegralBounds
