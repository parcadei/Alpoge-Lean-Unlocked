import P.InseparableResidueComparison_M45289
import P.CentralizerCommuteImage_M48221

set_option autoImplicit false

namespace ProjectiveVarieties_1.E
open estimate_le_of_index_le.MultivariatePolynomialConstructions joint_observable_filtration

theorem polynomial_condition_of_effective_level : EffectiveLevelHypotheses → mv_polynomial_data_condition := fun f =>
  have K := f.toNormalLevelSubgroup
  ⟨fun _ _ _ _ v => ⟨fun _ => coordinate_field_condition_var K, fun _ => centralizer_commute_image K,
    fun _ _ a b => ⟨canonical_height_comparison K a b, coordinate_field_mul K a b, coordinate_field_condition_sub_1 K a b, fun _ => coordinate_condition_pow K a, fun _ => flat_step_of_bounded_projectors K v a⟩, fun _ _ => coordinate_field_of_matrix K v f.more,
    fun _ _ _ _ t h => ⟨coordinate_field_sum K v t h, coordinate_condition_prod K v t h, fun _ => coordinate_condition_aeval K v t h, fun _ _ _ => reindex_sum_condition K v t h⟩⟩,
  fun _ _ _ _ t _ G n h => ⟨rational_box_approximation_of_common_zeros K (analytic_relation_fraction K n) t h, fun c hc =>
    reindex_sum_condition K (G' := fun a (u : (Fin (c a) → _) × (Fin (c a) → _)) => row_100 (G a) u.1 u.2) (analytic_relation_fraction K n) t h (coordinate_condition_jacobian K (analytic_relation_fraction K n) h f.more hc)⟩⟩

end ProjectiveVarieties_1.E
