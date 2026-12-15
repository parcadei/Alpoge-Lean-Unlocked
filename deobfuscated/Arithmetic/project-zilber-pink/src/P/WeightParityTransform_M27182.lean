module
public import P.ExistsMaximalIdealOfValuation_M25131

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis
namespace AdelicHeight
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem weight_parity_transform {k : ℕ} (E : h.IntegralUnimodularLifts k) {p : L × L} (hp : E.uniform_polynomial_criterion p) : h.type_a_weight_parity_condition (E.exi_113 p) := by
  refine ⟨?_, fun a => ?_⟩
  · refine Set.Finite.subset (((Set.finite_Iic (2 * E.arithmetic_compatibility_of_three_comparisons)).image
      (fun e => (E.map_111 e).map (weighted_atlas_transform.binary_monomial_row p e))).union (Set.finite_singleton ⊤)) ?_
    rintro _ ⟨a, rfl⟩
    rw [weighted_atlas_transform.Data_1.step_eq_map_binary_monomial E.toData_1 hp]
    by_cases he : E.exists_common_coordinate_indexing a ≤ 2 * E.arithmetic_compatibility_of_three_comparisons
    · exact Or.inl ⟨E.exists_common_coordinate_indexing a, he, rfl⟩
    · exact Or.inr (weighted_atlas_transform.Data_1.binary_monomial_map_eq_top E.toData_1 hp (by omega))
  · rw [weighted_atlas_transform.Data_1.step_eq_map_binary_monomial E.toData_1 hp]
    exact int_102.GeneratedSublattice.map _ (weighted_atlas_transform.Data_1.generated_polynomial_filtrations E.toData_1 (fun v b => (E.fin v).2 b) 0 (E.exists_common_coordinate_indexing a)).2

end AdelicHeight
end com_125.Field
