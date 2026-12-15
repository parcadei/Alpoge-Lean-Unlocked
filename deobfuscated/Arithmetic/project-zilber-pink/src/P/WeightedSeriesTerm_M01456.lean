import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015

namespace Deduction_1
namespace Core

open Complex

noncomputable def weighted_series_term_1 (m a b : ℕ) (Q : ℝ) (s : ℂ) : ℂ :=
  (m : ℂ) * (1 / s + 1 / (s - 1)) + (Real.log Q : ℂ) / 2 + (a : ℂ) * logDeriv Gammaℝ s +
    (b : ℂ) * logDeriv Gammaℝ (s + 1)

def dirichlet_series_bound (F : ℂ → ℂ) (c : ℕ → ℂ) (m a b : ℕ) (Q : ℝ) : Prop :=
  Differentiable ℂ F ∧
  (∃ C : ℝ, ∀ s : ℂ, ‖F s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) ∧
  (∀ s : ℂ, F s = 0 → s.re = 1 / 2) ∧
  1 ≤ Q ∧
  (∀ n : ℕ, ‖c n‖ ≤ ((a + b : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt n) ∧
  ∀ s : ℂ, 1 < s.re → logDeriv F s = weighted_series_term_1 m a b Q s - LSeries c s

def l_series_condition (P : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, ‖P (1 - (starRingEnd ℂ) s)‖ = ‖P s‖

end Core
end Deduction_1
