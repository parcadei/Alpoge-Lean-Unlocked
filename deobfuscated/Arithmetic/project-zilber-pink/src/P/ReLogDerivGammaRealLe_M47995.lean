import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.NormShiftedThetaTermLe_M64300
import P.IntegralMulShiftBound_M07638


namespace Deduction_1
namespace Core

open Complex

theorem has_sum_digamma_add_euler_constant_1 (z : ℂ) (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) :
    HasSum (fun k : ℕ => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z))
      (digamma z + (Real.eulerMascheroniConstant : ℂ)) := by
  exact ComplexIntegration.has_sum_digamma_add_euler_constant z hz

theorem re_log_deriv_gamma_real_le_1 (σ t : ℝ) (h₂ : 2 ≤ σ) (h₃ : σ ≤ 3) :
    (logDeriv Gammaℝ ((σ : ℂ) + (t : ℂ) * I)).re ≤ Real.log (|t| + 2) / 2 := by
  exact ComplexIntegration.re_log_deriv_gamma_real_le σ t h₂ h₃

end Core
end Deduction_1
