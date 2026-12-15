import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.LogarithmicErrorTerm_M58424
import P.WeightedMangoldtEstimate_M73131
import P.PrimeSumSqrtBound_M59637
import P.PrimeSumOfMangoldtBound_M07617

namespace Deduction_1
namespace ComplexLogIntegrals

open Complex

theorem von_mangoldt_error_bound (a b : ℕ → ℝ) (l n : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (ha : ∀ k : ℕ, 0 ≤ a k) (ha0 : a 0 = 0) (harnack_imaginary_part : a 1 = 0)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (polynomial_estimate_of_embedding_weights : ∀ k : ℕ, k.Prime → b k = a k * Real.log k)
    (h_loc_23906 : ∀ k : ℕ, b k ≤ n * ArithmeticFunction.vonMangoldt k)
    (hψ : ∀ t : ℝ, 16 ≤ t →
      |∑ k ∈ Finset.Iic ⌊t⌋₊, b k - t| ≤ real_scale_function l n 1 t + 2 * l * Real.log t) (x : ℝ) (hx : 2 ≤ x) :
    |∑ k ∈ Finset.Iic ⌊x⌋₊, a k - LieStructureConstants x| ≤ 3 / 2 * √x * (l + n * Real.log x) := by
  rcases le_or_gt x 3000 with h | h
  · exact prime_sum_of_mangoldt_bound a b l n hl hn ha ha0 harnack_imaginary_part hb polynomial_estimate_of_embedding_weights h_loc_23906 x hx h
  · have h_lt_382 : (16 : ℝ) ≤ x := by linarith
    exact (weighted_mangoldt_estimate_1                     a b l n hl hn ha ha0 harnack_imaginary_part hb polynomial_estimate_of_embedding_weights h_loc_23906 hψ x h_lt_382).trans
      (prime_sum_sqrt_bound l                       n x hl hn h.le)

end ComplexLogIntegrals
end Deduction_1
