import Mathlib
import P.NumberFieldNormBound_M08264
import P.NormalizedFieldFunctionEqDiv_M14921

namespace Deduction_1

namespace SchemeSetting_1

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable (hFE : dirichlet_series_condition) (K : Type) [Field K] [NumberField K]

private lemma gamma_complex_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos hs)
  have h : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [cpow_def_of_ne_zero h]
  exact exp_ne_zero _

private lemma abs_discr_cpow_ne_zero (K : Type) [Field K] [NumberField K] (w : ℂ) :
    ((|(discr K : ℝ)| : ℝ) : ℂ) ^ w ≠ 0 := by
  have hc : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero, abs_ne_zero]
    exact_mod_cast discr_ne_zero K
  rw [cpow_def_of_ne_zero hc]
  exact exp_ne_zero _

theorem regularized_zeta_eq_sub_one_mul {s : ℂ} (hs : 1 < s.re) :
    zeta_function_of_equation hFE K s = (s - 1) * dedekindZeta K s := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_re] at hs
    linarith
  have hpos : 0 < s.re := by linarith
  have g1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hpos
  have g2 : Gammaℂ s ≠ 0 := gamma_complex_ne_zero_of_re_pos hpos
  have c1 := abs_discr_cpow_ne_zero K (s / 2)
  have h_ne_zero_845 : Gammaℝ s ^ nrRealPlaces K ≠ 0 := pow_ne_zero _ g1
  have h_ne_zero_36 : Gammaℂ s ^ nrComplexPlaces K ≠ 0 := pow_ne_zero _ g2
  rw [normalized_field_function_eq_div hFE K hs0, zeta_functional_factor, DedekindSeries.completed_zeta_formula hFE K hs, inv_pow, inv_pow,
    neg_div, cpow_neg]
  field_simp

theorem dedekind_zero_iff_minor_zero {s : ℂ} (hs : 0 < s.re) :
    zeta_functional_factor hFE K s = 0 ↔ DedekindSeries.column_minor_polynomial hFE K s = 0 := by
  have g1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have g2 : Gammaℂ s ≠ 0 := gamma_complex_ne_zero_of_re_pos hs
  have c1 := abs_discr_cpow_ne_zero K (-s / 2)
  rw [zeta_functional_factor]
  simp only [mul_eq_zero, pow_eq_zero_iff', inv_eq_zero, g1, g2, c1, false_and, or_false]

end SchemeSetting_1

end Deduction_1
