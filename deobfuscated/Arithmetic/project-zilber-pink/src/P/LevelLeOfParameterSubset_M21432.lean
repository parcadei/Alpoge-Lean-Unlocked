module
public import P.ExistsIterateCloseToConstant_M15952
import P.MulEqMapInvOfInvEq_M79704
import P.ExistsCommonNumberField_M15586

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.Pri_101
open _root_.Ari_102
open MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} {η l η' l' : ℝ} [W.IsDense]

theorem lev_100 (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (h' : PrimeLocalAnalysis.HomogeneousEliminationData p η' l') (sub : exists_group_factorization η' l' ⊆ exists_group_factorization η l)
    (L : FiltrationBreakpoints D η l) (L' : FiltrationBreakpoints D η' l') (j : ℕ) : Le (L'.G j) (L.G j) := by
  induction j with
  | zero => rw [L.zero, L'.zero]; exact fun _ _ _ => rfl
  | succ j ih =>
    exact PrimeWeights.comparison_family_bound h h' (L.good j) (L'.good j) ih sub (L.good _) (L.step j) (L'.step j)
end Ari_102.CompatibleLevelOperators.Ari_102.Pri_101
