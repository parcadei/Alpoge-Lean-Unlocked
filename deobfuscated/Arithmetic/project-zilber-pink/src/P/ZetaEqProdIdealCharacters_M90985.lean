import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.TendstoOfFlatValuationTransfer_M58045
import P.IdealCharacterSeriesSummable_M64436
import P.SumExEqIteDvd_M71685
import P.DedekindCoeffEqSumCharacters_M43030

namespace Deduction_1
namespace is_admissible_shift

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private lemma lseries_summable_div_log {f : ℕ → ℂ} {s : ℂ} (hf : LSeriesSummable f s) :
    LSeriesSummable (fun n ↦ f n / (Real.log n : ℂ)) s := by
  have hn : Summable (fun n ↦ ‖LSeries.term f s n‖) := summable_norm_iff.mpr hf
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Summable.of_norm_bounded (hn.mul_left (Real.log 2)⁻¹) (fun n ↦ ?_)
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> (simp [LSeries.term]; try positivity)
  · have hl : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast h)
    have form_nonneg_of_mem : n ≠ 0 := by omega
    simp only [LSeries.term, form_nonneg_of_mem, ite_false]
    rw [div_right_comm, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ h2 hl) (norm_nonneg _)

theorem zeta_eq_prod_ideal_characters (hr : dirichlet_series_condition_1) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta L s = ∏ ψ ∈ sum_ex_eq_ite_dvd_1 K L, (ideal_character_of_galois_character hr ψ).ideal_character_series_1 s := by
  have hsum : ∀ ψ ∈ sum_ex_eq_ite_dvd_1 K L,
      LSeriesSummable (fun n ↦ (ideal_character_of_galois_character hr ψ).ideal_character_coefficient n / (Real.log n : ℂ)) s :=
    fun ψ _ ↦ lseries_summable_div_log (IdealCharacterData.ideal_character_series_summable _ hs)
  rw [DedekindSeries.dedekind_zeta_eq_exp_lseries hs,
    Finset.prod_congr rfl (fun ψ _ ↦ IdealCharacterData.character_series_eq_exp (ideal_character_of_galois_character hr ψ) hs),
    ← Complex.exp_sum, ← LSeries_sum hsum]
  congr 1
  refine LSeries_congr (fun {n} _ ↦ ?_) s
  simp only [Finset.sum_apply]
  rw [← Finset.sum_div, ← dedekind_coeff_eq_sum_characters hr hab n]

end

end is_admissible_shift
end Deduction_1
