import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.TendstoOfFlatValuationTransfer_M58045
import P.CardCoordinateExtension_M64010
import P.IdealNormLseriesSummable_M24093
import P.TwoLeAbsNormMaximalIdeal_M13335
import P.TwoLeAbsNormMaximalIdeal_M68835
import P.LseriesLogConvolution_M20614

namespace Deduction_1

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace IdealCharacterData

variable {K : Type*} [Field K] [NumberField K]

private theorem norm_term_le_von_mangoldt (d : ℝ) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ d * ArithmeticFunction.vonMangoldt n) (s : ℂ) (n : ℕ) :
    ‖LSeries.term f s n‖ ≤ d * ‖LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ := by
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs with hn
  · simp
  · rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, mul_div_assoc']
    exact div_le_div_of_nonneg_right (hf n) (by positivity)

private theorem summable_norm_of_von_mangoldt (d : ℝ) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ d * ArithmeticFunction.vonMangoldt n) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n ↦ ‖LSeries.term f s n‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_term_le_von_mangoldt d f hf s)
    ((ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm.mul_left d)

private theorem norm_lseries_le_von_mangoldt_sum (d : ℝ) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ d * ArithmeticFunction.vonMangoldt n) (s : ℂ) (hs : 1 < s.re) :
    ‖LSeries f s‖ ≤ d * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
  have h1 := summable_norm_of_von_mangoldt d f hf s hs
  have h2 := (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm
  calc ‖LSeries f s‖ ≤ ∑' n, ‖LSeries.term f s n‖ := by
        unfold LSeries; exact norm_tsum_le_tsum_norm h1
    _ ≤ ∑' n, d * ‖LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ :=
        Summable.tsum_le_tsum (norm_term_le_von_mangoldt d f hf s) h1 (h2.mul_left d)
    _ = d * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
        rw [tsum_mul_left]
        congr 1
        refine tsum_congr fun n ↦ ?_
        rw [LSeries.norm_term_eq]
        split_ifs with hn
        · simp [hn]
        · rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

private theorem norm_ideal_character_coeff_le (c : IdealCharacterData K) (n : ℕ) :
    ‖c.ideal_character_coefficient n‖ ≤ Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n :=
  (c.norm_ideal_character_coefficient_le n).trans (DedekindSeries.field_degree_le_von_mangoldt n)

theorem ideal_character_series_summable (c : IdealCharacterData K) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable c.ideal_character_coefficient s := by
  unfold LSeriesSummable
  exact Summable.of_norm
    (summable_norm_of_von_mangoldt _ _ (norm_ideal_character_coeff_le c) s hs)

theorem character_series_eq_exp (c : IdealCharacterData K) {s : ℂ} (hs : 1 < s.re) :
    c.ideal_character_series_1 s = exp (LSeries (fun n ↦ c.ideal_character_coefficient n / (Real.log n : ℂ)) s) := by
  exact (DedekindSeries.lseries_log_convolution c.sixth_power_inverse_identity (fun s hs ↦ c.l_series_summable_coeff hs)
    (fun s hs ↦ c.ideal_character_series_summable hs) c.ideal_character_divisor_convolution hs).1

theorem ideal_character_series_ne_zero_1 (c : IdealCharacterData K) {s : ℂ} (hs : 1 < s.re) : c.ideal_character_series_1 s ≠ 0 := by
  rw [character_series_eq_exp c hs]
  exact Complex.exp_ne_zero _

theorem neg_log_deriv_eq_lseries (c : IdealCharacterData K) {s : ℂ} (hs : 1 < s.re) :
    -deriv c.ideal_character_series_1 s / c.ideal_character_series_1 s = LSeries c.ideal_character_coefficient s := by
  exact (DedekindSeries.lseries_log_convolution c.sixth_power_inverse_identity (fun s hs ↦ c.l_series_summable_coeff hs)
    (fun s hs ↦ c.ideal_character_series_summable hs) c.ideal_character_divisor_convolution hs).2

theorem differentiable_at_ideal_character_series (c : IdealCharacterData K) {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ c.ideal_character_series_1 s := by
  have h : LSeries.abscissaOfAbsConv c.coeff < (s.re : EReal) :=
    lt_of_le_of_lt c.abscissa_abs_conv_le_one (by exact_mod_cast hs)
  exact (LSeries_hasDerivAt h).differentiableAt

theorem norm_character_series_le_degree_mul_sum (c : IdealCharacterData K) {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries c.ideal_character_coefficient s‖ ≤
      Module.finrank ℚ K * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
  exact norm_lseries_le_von_mangoldt_sum _ _ (norm_ideal_character_coeff_le c) s hs

end IdealCharacterData

namespace DedekindSeries

variable {K : Type*} [Field K] [NumberField K]

private theorem dedekind_zeta_eq_character_series (K : Type*) [Field K] [NumberField K] :
    dedekindZeta K = (IdealCharacterData.tendsto_of_flat_valuation_transfer K).ideal_character_series_1 :=
  funext fun s ↦ (IdealCharacterData.trivial_ideal_series_eq_dedekind_zeta s).symm

private theorem trivial_character_coeff_eq (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    (number_field_von_mangoldt K n : ℂ) = (IdealCharacterData.tendsto_of_flat_valuation_transfer K).ideal_character_coefficient n :=
  (IdealCharacterData.dedekind_coefficient_eq_degree_bound n).symm

private theorem ideal_character_coefficient_formula (K : Type*) [Field K] [NumberField K] :
    (fun n ↦ (number_field_von_mangoldt K n : ℂ)) = (IdealCharacterData.tendsto_of_flat_valuation_transfer K).ideal_character_coefficient :=
  funext (trivial_character_coeff_eq K)

theorem summable_degree_lseries {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (number_field_von_mangoldt K n : ℂ)) s := by
  rw [ideal_character_coefficient_formula K]
  exact (IdealCharacterData.tendsto_of_flat_valuation_transfer K).ideal_character_series_summable hs

theorem dedekind_zeta_eq_exp_lseries {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = exp (LSeries (fun n ↦ (number_field_von_mangoldt K n : ℂ) / (Real.log n : ℂ)) s) := by
  simp only [trivial_character_coeff_eq K, dedekind_zeta_eq_character_series K]
  exact (IdealCharacterData.tendsto_of_flat_valuation_transfer K).character_series_eq_exp hs

theorem dedekind_zeta_ne_zero {s : ℂ} (hs : 1 < s.re) : dedekindZeta K s ≠ 0 := by
  rw [dedekind_zeta_eq_character_series K]
  exact (IdealCharacterData.tendsto_of_flat_valuation_transfer K).ideal_character_series_ne_zero_1 hs

theorem neg_log_deriv_dedekind_zeta_eq_lseries {s : ℂ} (hs : 1 < s.re) :
    -deriv (dedekindZeta K) s / dedekindZeta K s = LSeries (fun n ↦ (number_field_von_mangoldt K n : ℂ)) s := by
  rw [dedekind_zeta_eq_character_series K, ideal_character_coefficient_formula K]
  exact (IdealCharacterData.tendsto_of_flat_valuation_transfer K).neg_log_deriv_eq_lseries hs

theorem differentiable_at_dedekind_zeta {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (dedekindZeta K) s := by
  rw [dedekind_zeta_eq_character_series K]
  exact (IdealCharacterData.tendsto_of_flat_valuation_transfer K).differentiable_at_ideal_character_series hs

theorem norm_series_le_von_mangoldt {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries (fun n ↦ (number_field_von_mangoldt K n : ℂ)) s‖ ≤
      Module.finrank ℚ K * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
  rw [ideal_character_coefficient_formula K]
  exact (IdealCharacterData.tendsto_of_flat_valuation_transfer K).norm_character_series_le_degree_mul_sum hs

end DedekindSeries

end Deduction_1
