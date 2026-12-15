module
public import Mathlib.Analysis.Polynomial.MahlerMeasure

@[expose] public section

noncomputable section

namespace Corollaries_1

open Polynomial

theorem factor_coeff_abs_le {A B f : ℤ[X]} (hf : f ≠ 0) (hAB : A * B = f) {e H : ℕ} (he : f.natDegree ≤ e)
    (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) (i : ℕ) : |A.coeff i| ≤ ((2 ^ e * (e + 1) * H : ℕ) : ℤ) := by
  set v := Int.castRingHom ℂ
  have wed_100 : Function.Injective v := Int.cast_injective
  have hA : A ≠ 0 := by rintro rfl; exact hf (by simp [← hAB])
  have hB : B ≠ 0 := by rintro rfl; exact hf (by simp [← hAB])
  have h_le_2943 : 1 ≤ (B.map v).mahlerMeasure := by
    apply one_le_mahlerMeasure_of_one_le_norm_leadingCoeff
    rw [leadingCoeff_map_of_injective wed_100]
    have : (1 : ℤ) ≤ |B.leadingCoeff| := Int.one_le_abs (leadingCoeff_ne_zero.mpr hB)
    simpa [v, Complex.norm_intCast] using (show (1 : ℝ) ≤ |(B.leadingCoeff : ℝ)| by exact_mod_cast this)
  have h1 := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i (A.map v) (B.map v) h_le_2943
  rw [← Polynomial.map_mul, hAB, natDegree_map_eq_of_injective wed_100, coeff_map] at h1
  have hM : (f.map v).mahlerMeasure ≤ ((e + 1) * H : ℕ) := by
    refine (mahlerMeasure_le_sum_norm_coeff _).trans ?_
    rw [Polynomial.sum_def, support_map_of_injective _ wed_100]
    calc ∑ n ∈ f.support, ‖(f.map v).coeff n‖ ≤ ∑ _n ∈ f.support, (H : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [coeff_map]
          simpa [v, Complex.norm_intCast] using (show |(f.coeff n : ℝ)| ≤ H by exact_mod_cast hH n)
      _ ≤ ((e + 1) * H : ℕ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have : f.support.card ≤ e + 1 := f.card_supp_le_succ_natDegree.trans (by omega)
          push_cast
          gcongr
          exact_mod_cast this
  have exists_weighted_homogeneous_monic_relation : A.natDegree ≤ e := by
    have := natDegree_mul hA hB
    rw [hAB] at this
    omega
  have hch : (A.natDegree.choose i : ℝ) ≤ 2 ^ e := by
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) exists_weighted_homogeneous_monic_relation)
  have h2 : ‖(v (A.coeff i))‖ ≤ 2 ^ e * (((e + 1) * H : ℕ) : ℝ) :=
    h1.trans (mul_le_mul hch hM (mahlerMeasure_nonneg _) (by positivity))
  have h3 : |(A.coeff i : ℝ)| ≤ ((2 ^ e * (e + 1) * H : ℕ) : ℝ) := by
    simpa [v, Complex.norm_intCast, mul_assoc] using h2
  exact_mod_cast h3

end Corollaries_1
