import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.OneLeLogThree_M65353

namespace Deduction_1
namespace ComplexLogIntegrals

open Complex

theorem prime_sum_of_mangoldt_bound (a b : ℕ → ℝ) (l n : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (ha : ∀ k : ℕ, 0 ≤ a k) (ha0 : a 0 = 0) (harnack_imaginary_part : a 1 = 0)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (polynomial_estimate_of_embedding_weights : ∀ k : ℕ, k.Prime → b k = a k * Real.log k)
    (h_loc_23906 : ∀ k : ℕ, b k ≤ n * ArithmeticFunction.vonMangoldt k) (x : ℝ) (hx : 2 ≤ x) (hx' : x ≤ 3000) :
    |∑ k ∈ Finset.Iic ⌊x⌋₊, a k - LieStructureConstants x| ≤ 3 / 2 * √x * (l + n * Real.log x) := by
  have h_loc_23286 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsq : 0 ≤ √x := Real.sqrt_nonneg x
  have hT : 0 ≤ 3 / 2 * √x * Real.log x := by positivity
  have hak : ∀ k ∈ Finset.Iic ⌊x⌋₊, a k ≤ if IsPrimePow k then n else 0 := by
    intro k _
    rcases Nat.lt_or_ge k 2 with hk | hk
    · have : a k = 0 := by
        interval_cases k
        · exact ha0
        · exact harnack_imaginary_part
      rw [this]; split_ifs <;> linarith
    · have h_le_7928 : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
      have h1 := (hb k).1
      have h2 := h_loc_23906 k
      split_ifs with hpp
      · have h3 : ArithmeticFunction.vonMangoldt k ≤ Real.log k :=
          ArithmeticFunction.vonMangoldt_le_log
        have h4 : a k * Real.log k ≤ n * Real.log k := by nlinarith
        exact le_of_mul_le_mul_right h4 h_le_7928
      · have h3 : ArithmeticFunction.vonMangoldt k = 0 :=
          ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
        have h4 : a k * Real.log k ≤ 0 := by rw [h3] at h2; linarith
        have h5 : a k ≤ 0 := by
          by_contra hc
          push Not at hc
          have := mul_pos hc h_le_7928
          linarith
        exact h5
  have hS : ∑ k ∈ Finset.Iic ⌊x⌋₊, a k ≤
      n * (((Finset.Iic ⌊x⌋₊).filter IsPrimePow).card : ℝ) := by
    calc ∑ k ∈ Finset.Iic ⌊x⌋₊, a k ≤ ∑ k ∈ Finset.Iic ⌊x⌋₊, (if IsPrimePow k then n else 0) :=
          Finset.sum_le_sum hak
      _ = ∑ k ∈ (Finset.Iic ⌊x⌋₊).filter IsPrimePow, n := (Finset.sum_filter _ _).symm
      _ = n * (((Finset.Iic ⌊x⌋₊).filter IsPrimePow).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hS0 : 0 ≤ ∑ k ∈ Finset.Iic ⌊x⌋₊, a k := Finset.sum_nonneg (fun k _ => ha k)
  have hcard := card_prime_powers_le_on_interval x hx hx'
  have h_loc_11844 := structure_constants_le_on_interval x hx hx'
  have h_le_5334 : 0 ≤ LieStructureConstants x := by
    unfold LieStructureConstants
    apply intervalIntegral.integral_nonneg (by linarith)
    intro t ht
    have : 0 ≤ Real.log t := Real.log_nonneg (by linarith [ht.1])
    positivity
  have h_le_4595 : n * (3 / 2 * √x * Real.log x) ≤ 3 / 2 * √x * (l + n * Real.log x) := by
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3 / 2) hsq) hl]
  have hT' : 3 / 2 * √x * Real.log x ≤ n * (3 / 2 * √x * Real.log x) := by nlinarith
  have hSn : n * (((Finset.Iic ⌊x⌋₊).filter IsPrimePow).card : ℝ) ≤
      n * (3 / 2 * √x * Real.log x) :=
    mul_le_mul_of_nonneg_left hcard (by linarith)
  rw [abs_sub_le_iff]
  constructor <;> linarith

end ComplexLogIntegrals
end Deduction_1
