module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.SublatticeWeightTop_M83406
public import P.TupleSubspaceGenerated_M54655
public import P.ArithmeticCompatibilityOfThreeComparis_M54693
public import P.ObservableFiltrationHypotheses_M24916

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field
open Ari_102

namespace NumberFieldGalois_10
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem finite_model_statistic_le_sum_height {k : ℕ} (E : h.IntegralUnimodularLifts k) :
    h.W.GeneratedSublattice (PrimeMatrixMethods.lam E.z E.R) ∧ -h.finite_model_statistic (PrimeMatrixMethods.lam E.z E.R) ≤ ∑ v, h.height_1 (E.z v) := by
  have hw : ∀ i : PrimeMatrixMethods.ObservableFiltrationHypotheses E.R, h.W.GeneratedSublattice ((E.z i.1).step (E.R i.1 - i.2)) :=
    fun i => (E.fin i.1).2 _
  refine ⟨weighted_atlas_transform.PolynomialMatrixFamilies.generated_sublattice_product hw, le_of_eq ?_⟩
  unfold PrimeMatrixMethods.lam
  rw [h.statistic_weighted_sum _ hw, Fintype.sum_sigma, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [ArithmeticMeasures.height_eq_neg_step_sum (E.fin v) (E.int v), PrimeMatrixMethods.sum_int_ioc_eq_sum_range_reverse (E.R v)
    (fun a => h.finite_model_statistic ((E.z v).step a)), Fin.sum_univ_eq_sum_range
    (fun j => h.finite_model_statistic ((E.z v).step ((E.R v : ℝ) - (j : ℝ)))) (2 * E.R v)]

end NumberFieldGalois_10

end com_125.Field
