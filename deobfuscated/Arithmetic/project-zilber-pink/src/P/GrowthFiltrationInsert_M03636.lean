module
public import P.ProjectiveLineMapCondition_M33943

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeMoments
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)}

theorem growth_filtration_insert {N' : Finset (OnePoint (padic_matrix_set_transform p))} {s : OnePoint (padic_matrix_set_transform p)} (hs : s ∉ N')
    (z : OnePoint (padic_matrix_set_transform p) → M.F) (x : M.F) (ξ : scalar_extension_condition_1 p M) [DecidableEq (OnePoint (padic_matrix_set_transform p))] :
    TranscendentalParameter.PolynomialGrowthFiltration (insert s N') (Function.update z s x) ξ = TranscendentalParameter.PolynomialGrowthFiltration N' z ξ + TranscendentalParameter.estimate_of_single_depth_weight s x ξ := by
  unfold TranscendentalParameter.PolynomialGrowthFiltration
  rw [Finset.sum_insert hs, Function.update_self]
  have h : ∑ w ∈ N', TranscendentalParameter.estimate_of_single_depth_weight w (Function.update z s x w) ξ = ∑ w ∈ N', TranscendentalParameter.estimate_of_single_depth_weight w (z w) ξ :=
    Finset.sum_congr rfl fun w hw => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw hs)]
  rw [h]
  ring

end com_125.Cone.PrimeMoments
