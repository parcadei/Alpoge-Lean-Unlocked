import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015

namespace Deduction_1
namespace ComplexLogIntegrals

open Complex

noncomputable section

def logarithmic_bound_1 (σ : ℝ) : ℝ := ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ

def logarithmic_error_term (l A M T : ℝ) : ℝ :=
  2 / Real.pi * (l / 2 * Real.log (2 * T) +
      A * (Real.log (2 * T) ^ 2 / 4 - 9 / 10 * Real.log (2 * T) + 11 / 4) + 11 / 5 * M) +
    8 / Real.pi * (l / 2 + 3 / 2 * M + 3 / 2 * A) +
    4 / Real.pi * (l / 2 + M * (1 / (2 * T + 1 / 2) + 1 / (2 * T - 1 / 2)) +
      A * (Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + 11 / 10))

def real_scale_function (l A M x : ℝ) : ℝ :=
  √(x + √x) * logarithmic_error_term l A M (2 * (√x + 1)) + 4 * (l + 3 * A + 3 * M) +
    M * (√x / 2 + Real.log (x + √x) + 3) + A * (Real.log (x + √x) + 3)

end

end ComplexLogIntegrals
end Deduction_1
