import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.LogarithmicErrorTerm_M58424
import P.NormLSeriesLeOfVonMangoldt_M20261

namespace Deduction_1
namespace ComplexLogIntegrals

open Complex

private lemma von_mangoldt_term_of_real (σ : ℝ) (n : ℕ) :
    LSeries.term (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (σ : ℂ) n =
      ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, Complex.ofReal_div,
      Complex.ofReal_cpow (Nat.cast_nonneg n) σ]
    norm_cast

theorem summable_von_mangoldt_div_rpow (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) := by
  have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ)
  unfold LSeriesSummable at h
  have he : LSeries.term (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (σ : ℂ) =
      fun n : ℕ => ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ) :=
    funext (von_mangoldt_term_of_real σ)
  rw [he] at h
  exact Complex.summable_ofReal.mp h

theorem logarithmic_bound_nonneg_1 (σ : ℝ) : 0 ≤ logarithmic_bound_1 σ := by
  unfold logarithmic_bound_1
  exact tsum_nonneg fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg n) σ)

theorem logarithmic_bound_le_eleven_tenths (σ : ℝ) (hσ : 2 ≤ σ) : logarithmic_bound_1 σ ≤ 11 / 10 := by
  have hc : ∀ n : ℕ, ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ ≤
      1 * ArithmeticFunction.vonMangoldt n := by
    intro n
    rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, one_mul]
  have hb := Core.norm_l_series_le_of_von_mangoldt (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) 1 hc
    (σ : ℂ) (by simpa using hσ)
  have hL : LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (σ : ℂ) =
      ((logarithmic_bound_1 σ : ℝ) : ℂ) := by
    unfold LSeries logarithmic_bound_1
    rw [Complex.ofReal_tsum]
    exact tsum_congr (von_mangoldt_term_of_real σ)
  rw [hL, Complex.norm_real, Real.norm_eq_abs] at hb
  have := le_abs_self (logarithmic_bound_1 σ)
  linarith

theorem norm_lseries_le_log_bound (c : ℕ → ℂ) (d : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ d * ArithmeticFunction.vonMangoldt n) (σ : ℝ) (hσ : 1 < σ) :
    ‖LSeries c (σ : ℂ)‖ ≤ d * logarithmic_bound_1 σ := by
  have hle : ∀ n : ℕ, ‖LSeries.term c (σ : ℂ) n‖ ≤
      d * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) := by
    intro n
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte, Complex.ofReal_re]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hc n) (Real.rpow_nonneg (Nat.cast_nonneg n) σ)
  have module_condition_of_valuation_and_aut : Summable fun n : ℕ => d * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) :=
    (summable_von_mangoldt_div_rpow σ hσ).mul_left d
  have hsn : Summable fun n : ℕ => ‖LSeries.term c (σ : ℂ) n‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hle module_condition_of_valuation_and_aut
  unfold LSeries logarithmic_bound_1
  rw [← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hle module_condition_of_valuation_and_aut)

end ComplexLogIntegrals
end Deduction_1
