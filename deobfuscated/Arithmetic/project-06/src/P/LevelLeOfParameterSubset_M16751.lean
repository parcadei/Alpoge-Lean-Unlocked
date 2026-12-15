module
public import P.ExistsIterateCloseToConstant_M26719
import P.MulEqMapInvOfInvEq_M38668
import P.ExistsCommonNumberField_M01696

@[expose] public section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace Ari_102.Pri_101
open MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} {η l η' l' : ℝ} [W.IsDense]

theorem lev_100 (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (h' : PrimeLocalAnalysis.HomogeneousEliminationData p η' l') (sub : exists_group_factorization η' l' ⊆ exists_group_factorization η l) (L : FiltrationBreakpoints D η l)
    (L' : FiltrationBreakpoints D η' l') (j : ℕ) : Le (L'.G j) (L.G j) := by
  induction j with
  | zero =>
    rw [L.zero, L'.zero]
    exact fun _ _ _ => rfl
  | succ j ih => exact PrimeWeights.comparison_family_bound h h' (L.good j) (L'.good j) ih sub (L.good (j + 1)) (L.step j) (L'.step j)

end Ari_102.Pri_101
