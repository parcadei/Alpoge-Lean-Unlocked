import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.DedekindNormBound_M61691
import P.SumExEqIteDvd_M71685
import P.CardMulGaloisWeightLe_M26335
import P.TendstoOfFlatValuationTransfer_M58045
import P.TwoLeAbsNormMaximalIdeal_M26184
import P.TwoLeAbsNormMaximalIdeal_M13335

namespace Deduction_1
namespace ComplexLogIntegrals

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private theorem prime_power_weight_le (σ : Gal(L/K)) (n : ℕ) :
    (is_admissible_shift.galois_index_action σ n : ℝ) ≤
      group_element_weight σ * Module.finrank ℚ L * (if IsPrimePow n then (1 : ℝ) else 0) := by
  have hG : (0 : ℝ) < Nat.card Gal(L/K) := by exact_mod_cast Nat.card_pos
  have hC : (1 : ℝ) ≤ ({τ | IsConj σ τ} : Set Gal(L/K)).ncard := by
    have : 0 < ({τ | IsConj σ τ} : Set Gal(L/K)).ncard :=
      (Set.ncard_pos (Set.toFinite _)).2 ⟨σ, IsConj.refl σ⟩
    exact_mod_cast this
  have hL : (0 : ℝ) ≤ Module.finrank ℚ L := by positivity
  have hD : (0 : ℝ) ≤ group_element_weight σ * Module.finrank ℚ L := by
    unfold group_element_weight; positivity
  rcases lt_or_ge n 2 with hn | hn
  · have h0 : is_admissible_shift.galois_index_action σ n = 0 := by
      unfold is_admissible_shift.galois_index_action
      convert Set.ncard_empty (HeightOneSpectrum (𝓞 K)) using 2
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ wed_100
      interval_cases n
      · exact v.ne_bot (Ideal.absNorm_eq_zero_iff.1 wed_100)
      · exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 wed_100)
    rw [h0]; simp only [Nat.cast_zero]
    split_ifs <;> nlinarith
  · have exh_100 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have h1 := is_admissible_shift.index_mul_log_le_galois_weight σ n
    have h2 := is_admissible_shift.card_mul_galois_weight_le σ n
    have hc0 : (0 : ℝ) ≤ is_admissible_shift.galois_index_action σ n := Nat.cast_nonneg _
    have h3 : (Nat.card Gal(L/K) : ℝ) * ((is_admissible_shift.galois_index_action σ n : ℝ) * Real.log n) ≤
        Module.finrank ℚ L * ArithmeticFunction.vonMangoldt n :=
      le_trans (mul_le_mul_of_nonneg_left h1 hG.le) h2
    split_ifs with hpp
    · have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log n :=
        ArithmeticFunction.vonMangoldt_le_log
      have h4 : (Nat.card Gal(L/K) : ℝ) * (is_admissible_shift.galois_index_action σ n : ℝ) ≤ Module.finrank ℚ L := by
        have : (Nat.card Gal(L/K) : ℝ) * (is_admissible_shift.galois_index_action σ n : ℝ) * Real.log n ≤
            Module.finrank ℚ L * Real.log n := by
          nlinarith [mul_le_mul_of_nonneg_left hΛ hL]
        exact le_of_mul_le_mul_right this exh_100
      have h5 : (is_admissible_shift.galois_index_action σ n : ℝ) ≤ Module.finrank ℚ L / Nat.card Gal(L/K) := by
        rw [le_div_iff₀ hG]; linarith
      have abv_100 : Module.finrank ℚ L / (Nat.card Gal(L/K) : ℝ) ≤
          group_element_weight σ * Module.finrank ℚ L := by
        unfold group_element_weight
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hG]
        nlinarith
      linarith
    · have hΛ : ArithmeticFunction.vonMangoldt n = 0 :=
        ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hpp
      rw [hΛ, mul_zero] at h3
      have : (is_admissible_shift.galois_index_action σ n : ℝ) * Real.log n ≤ 0 := by
        by_contra hcon
        push Not at hcon
        nlinarith [mul_pos hG hcon]
      have : (is_admissible_shift.galois_index_action σ n : ℝ) ≤ 0 := by
        by_contra hcon
        push Not at hcon
        nlinarith [mul_pos hcon exh_100]
      simp only [mul_zero]
      exact this

theorem sum_le_prime_power_count (σ : Gal(L/K)) (x : ℝ) (hx : 0 ≤ x) :
    (count_prime_ideals (frobenius_prime_set_1 σ) x : ℝ) ≤
      group_element_weight σ * Module.finrank ℚ L * (((Finset.Iic ⌊x⌋₊).filter IsPrimePow).card : ℝ) := by
  rw [is_admissible_shift.frobenius_count_eq_sum, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  have := prime_power_weight_le σ n
  split_ifs at this ⊢ <;> simpa using this

end ComplexLogIntegrals
end Deduction_1
