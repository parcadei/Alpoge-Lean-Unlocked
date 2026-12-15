import Mathlib
import P.NumberFieldNormBound_M08264
import P.SumTwistedMangoldtWithCorrection_M28472
import P.FinitePlacesNeOneOnOneAddSumOrCoords_M05590
import P.SummableTwistedMangoldtDivLog_M69284
import P.IdealCharacterSeriesSummable_M64436

namespace Deduction_1

namespace SchemeSetting_1

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem dedekind_zeta_mul_correction_eq_prod {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s * dedekind_zeta_factor N K s = ∏ χ : DirichletCharacter ℂ N, χ.LFunction s := by
  have hN : N ≠ 0 := NeZero.ne N
  have hs0 : 0 < s.re := by linarith
  have hsum : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)),
      LSeriesSummable
        (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) s :=
    fun χ _ ↦ summable_twisted_mangoldt_div_log χ hs
  have h_loc_24996 : (fun n : ℕ ↦ (DedekindSeries.number_field_von_mangoldt K n : ℂ) / (Real.log n : ℂ)) =
      (∑ χ : DirichletCharacter ℂ N,
        fun n : ℕ ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) +
      fun n : ℕ ↦ (number_field_norm_bound N K n : ℂ) / (Real.log n : ℂ) := by
    funext n
    rw [Pi.add_apply, Finset.sum_apply, sum_twisted_mangoldt_with_correction (N := N) n, add_div,
      Finset.sum_div]
  have hL : LSeries (fun n : ℕ ↦ (DedekindSeries.number_field_von_mangoldt K n : ℂ) / (Real.log n : ℂ)) s =
      ∑ χ : DirichletCharacter ℂ N,
        LSeries (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) s +
      LSeries (fun n : ℕ ↦ (number_field_norm_bound N K n : ℂ) / (Real.log n : ℂ)) s := by
    rw [h_loc_24996, LSeries_add (LSeriesSummable.sum hsum) (summable_prime_correction_div_log hN hs0),
      LSeries_sum hsum]
  rw [DedekindSeries.dedekind_zeta_eq_exp_lseries hs, euler_product_eq_exp_neg_lseries hN hs0, hL, ← Complex.exp_add,
    add_neg_cancel_right, Complex.exp_sum]
  exact Finset.prod_congr rfl fun χ _ ↦ (dirichlet_l_function_eq_exp χ hs).symm

end SchemeSetting_1

end Deduction_1
