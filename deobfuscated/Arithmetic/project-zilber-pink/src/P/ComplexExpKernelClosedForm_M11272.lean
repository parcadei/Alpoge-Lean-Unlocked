import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.ExistsUniformLatticeSumBound_M67446
import P.ComplexPowerDifferenceFormula_M40338
import P.IntervalIntegralFormula_M59573
import P.RpowThreeEqCube_M21178
import P.SummableNormExpKernelParity_M64313

namespace Deduction_1
namespace Core

open Complex

theorem real_kernel_eq_sub (x : ℝ) (n : ℕ) (hn : 2 ≤ n) (hnx : (n : ℝ) ≤ x) : real_exp_kernel x n = x - n := by
  exact supported_on.real_exp_kernel_at_nat x n hn hnx

theorem complex_exp_kernel_closed_form (x : ℝ) (hx : 2 ≤ x) (s : ℂ) (h₀ : s ≠ 0) (h₁ : s ≠ -1) :
    complex_exp_kernel x s = (((x : ℂ) - 2) - ((x : ℂ) - 1) * (2 : ℂ) ^ (s + 1) + (x : ℂ) ^ (s + 1)) /
      (s * (s + 1)) := by
  exact supported_on.complex_power_difference_formula x hx s h₀ h₁

theorem complex_exp_kernel_at_one (x : ℝ) (hx : 2 ≤ x) : complex_exp_kernel x 1 = ((x - 1) * (x - 2) / 2 : ℝ) := by
  exact supported_on.complex_exp_kernel_one x hx

theorem complex_exp_kernel_at_zero (x : ℝ) (hx : 2 ≤ x) :
    complex_exp_kernel x 0 = (x * Real.log x - 2 * (x - 1) * Real.log 2 : ℝ) := by
  exact supported_on.complex_exp_kernel_zero x hx

theorem kernel_norm_bound_on_critical_line (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    ‖complex_exp_kernel x ρ‖ ≤ (x ^ (3 / 2 : ℝ) + 4 * x) / ‖ρ * (ρ + 1)‖ := by
  exact supported_on.norm_kernel_le_on_critical_line x hx ρ hρ

theorem norm_sum_even_kernel_le (x : ℝ) (hx : 2 ≤ x) :
    ‖∑' k : ℕ, complex_exp_kernel x (-(2 * (k : ℂ)))‖ ≤ x * Real.log x + 2 * x := by
  exact supported_on.norm_sum_kernel_neg_even_le x hx

theorem norm_sum_odd_kernel_le (x : ℝ) (hx : 2 ≤ x) :
    ‖∑' k : ℕ, complex_exp_kernel x (-(2 * (k : ℂ) + 1))‖ ≤ 2 * x := by
  exact supported_on.norm_sum_kernel_neg_odd_le x hx

end Core
end Deduction_1
