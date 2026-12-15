module
public import P.ExistsMaximalIdealOfValuation_M25131

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field.AdelicMeasure_6.GaloisMeasure_2
open Ari_102 MetricCone Had_100

theorem polynomial_matrix_map {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {k : ℕ} (D : weighted_atlas_transform.Data_1 M k) {q : K × K}
    (hq : q ≠ 0) (j : ℕ) :
    (D.exi_107.exi_113 q).step ((D.arithmetic_compatibility_of_three_comparisons : ℝ) - j) = (D.map_product_le_add_degree_1 (j + 1) (j + 1)).map (weighted_atlas_transform.binary_monomial_row q (j + 1)) := by
  have hidx : D.exists_common_coordinate_indexing ((D.arithmetic_compatibility_of_three_comparisons : ℝ) - j) = j + 1 := by
    unfold weighted_atlas_transform.Data_1.exists_common_coordinate_indexing
    have hc : ⌈((D.arithmetic_compatibility_of_three_comparisons : ℝ) - (j : ℝ))⌉ = (D.arithmetic_compatibility_of_three_comparisons : ℤ) - j := by
      rw [show ((D.arithmetic_compatibility_of_three_comparisons : ℝ) - (j : ℝ)) = (((D.arithmetic_compatibility_of_three_comparisons : ℤ) - j : ℤ) : ℝ) by push_cast; ring]
      exact Int.ceil_intCast _
    rw [hc]
    omega
  change (D.model_at_level (D.exists_common_coordinate_indexing ((D.arithmetic_compatibility_of_three_comparisons : ℝ) - j))).exi_113 q = _
  rw [D.fiber_eq_map_binary_monomial_1 _ hq, hidx]

end com_125.Field.AdelicMeasure_6.GaloisMeasure_2
