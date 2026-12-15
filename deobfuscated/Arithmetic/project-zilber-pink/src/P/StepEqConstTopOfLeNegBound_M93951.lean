module
public import P.ScaledFiltrationErrorLeOne_M28257

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

variable {𝔽 : Type} [Field 𝔽] [Infinite 𝔽] {M : Fin_101.{0} 𝔽}

theorem step_eq_const_top_of_le_neg_bound {k : ℕ} (D : Data_1 M k) {a : ℝ} (ha : a ≤ -(D.arithmetic_compatibility_of_three_comparisons : ℝ)) : D.exi_107.step a = SaturatedSiegelFamilyData.const ⊤ := by
  show D.model_at_level (D.exists_common_coordinate_indexing a) = SaturatedSiegelFamilyData.const ⊤
  have hc : ⌈a⌉ ≤ -(D.arithmetic_compatibility_of_three_comparisons : ℤ) := Int.ceil_le.2 (by exact_mod_cast ha)
  have hi : 2 * D.arithmetic_compatibility_of_three_comparisons < D.exists_common_coordinate_indexing a := by unfold Data_1.exists_common_coordinate_indexing; omega
  apply SaturatedSiegelFamilyData.ext
  funext e'
  rw [SaturatedSiegelFamilyData.const_top_apply]
  exact D.degree_map_eq_top hi e'

theorem step_eq_bot_of_gt {k : ℕ} (D : Data_1 M k) {a : ℝ} (ha : (D.arithmetic_compatibility_of_three_comparisons : ℝ) < a) : D.exi_107.step a = SaturatedSiegelFamilyData.const ⊥ := by
  show D.model_at_level (D.exists_common_coordinate_indexing a) = SaturatedSiegelFamilyData.const ⊥
  have hc : (D.arithmetic_compatibility_of_three_comparisons : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  have hi : D.exists_common_coordinate_indexing a = 0 := by unfold Data_1.exists_common_coordinate_indexing; omega
  rw [hi]
  apply SaturatedSiegelFamilyData.ext
  funext e'
  rw [SaturatedSiegelFamilyData.const_bot_apply]
  exact D.filtered_piece_zero_eq_bot e'

theorem model_statistic_le_one (hM : M.paired_integrals_eq_diagonal = 1) (𝔟 : SaturatedSiegelFamilyData M) : 𝔟.exi_111 ≤ 1 := by
  rw [← 𝔟.fiber_rank_eq (p := ((1 : ℚ), (0 : ℚ))) (by simp)]
  calc _ ≤ Fin_101.eta_100 (⊤ : M.Sub Unit) := Fin_101.subspace_measure_strict_mono.monotone le_top
    _ = 1 := by rw [Fin_101.rank_top_eq_card, hM]; simp

end com_125.Field
