import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.WeightedSeriesTerm_M01456
import P.ExistsUniformLatticeSumBound_M67446
import P.SummableWeightedZeroOrders_M63569
import P.ReLogDerivGammaRealLe_M47995
import P.ReLogDerivEqWeightedSum_M43129
import P.FiniteProductLseriesEstimate_M11635
import P.IntegralMulShiftBound_M56844

namespace Deduction_1
namespace Core

open Complex

theorem re_log_deriv_eq_weighted_sum (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : complex_exponential_condition F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) :
    ∃ κ : ℝ, ∀ s : ℂ, F s ≠ 0 →
      (logDeriv F s).re = κ + weighted_functional F (fun ρ => (s.re - 1 / 2) / ‖s - ρ‖ ^ 2) := by
  exact DirichletSeries.re_log_deriv_eq_weighted_sum F hF hG hz

theorem finite_product_lseries_estimate {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, dirichlet_series_bound (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : l_series_condition (fun s => ∏ j ∈ S, F j s)) (σ t : ℝ) (hσ : 1 < σ) :
    ∑ j ∈ S, weighted_functional (F j) (fun ρ => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (ρ.im - t) ^ 2)) =
      ∑ j ∈ S, (weighted_series_term_1 (m j) (a j) (b j) (Q j) ((σ : ℂ) + (t : ℂ) * I) -
        LSeries (c j) ((σ : ℂ) + (t : ℂ) * I)).re := by
  exact DirichletSeries.finite_product_lseries_estimate S F c m a b Q hF hsym σ t hσ

theorem weighted_functional_finite_product {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, dirichlet_series_bound (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : l_series_condition (fun s => ∏ j ∈ S, F j s)) (t : ℝ) :
    ∑ j ∈ S, weighted_functional (F j) (fun ρ => 1 / (1 + (ρ.im - t) ^ 2)) ≤
      ∑ j ∈ S, (Real.log (Q j) + 3 * ((a j + b j + m j : ℕ) : ℝ) * (1 + Real.log (|t| + 2))) := by
  exact DirichletSeries.weighted_functional_finite_product S F c m a b Q hF hsym t

end Core
end Deduction_1
