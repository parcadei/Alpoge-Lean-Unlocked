module
public import P.ExistsBoundedEliminantOfInvariantFamil_M98009
public import P.DistTranslateScaledSum_M24241
public import P.PolynomialPairIndexOneX_M45975
public import P.IndicatorCoordinateEstimate_M06328
public import P.ContinuousLocalTestNorm_M74700

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 Ari_102.PrimeLocalAnalysis.ContinuousMeasureTheory_1

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M)

theorem projective_coordinate_bound_1 (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, measurable_bounded_on_fundamental_interval p (d v)) (hc : ∀ v, measurable_bounded_on_fundamental_interval p (c v)) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, ∀ γ, measurable_bounded_on_fundamental_interval p γ → AlgebraicCoordinateData B γ (y v)) (s : OnePoint (ZMod p)) :
    isi_100 (real_place_factor p N (fun v => (ContinuousMeasureTheory_1.polynomial_expression_bound_map_of_monomials B (d v) v ⊞₂ ContinuousMeasureTheory_1.V B (c v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, (2 * (∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ)) ^ 2 +
          ((μ.toNNReal * projective_weight_sum_2 N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2) ∂B.m +
        isi_100 (real_place_factor p N y s) ^ 2 :=
  ContinuousPrimeMeasures.measurable_coordinate_comparison B N d c hd hc hy s

end com_125.Cone
