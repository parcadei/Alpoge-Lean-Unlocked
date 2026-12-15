import P.NumberFieldCoordinateConditions_M62711
import P.ExistsRingMapsWithNilpotentImages_M65684
set_option autoImplicit false

open CanonicalHeights_1.P.WeightedPullbackData in
theorem CanonicalHeights_1.P.exists_congruent_factor (he : CanonicalHeights_1.weighted_polynomial_atlas_transform) : CanonicalHeights_1.siegel_uniformization_of_galois_compatibility := fun _ _ _ _ x y =>
  have : Algebra.IsAlgebraic ℚ CanonicalHeights_1.Q := AlgebraicClosure.isAlgebraic ℚ
  ⟨localized_indicator_weight_sub_eq (h := @CanonicalHeights_1.ht) he x, fun x' ⟨_, n, e⟩ => e ▸ cont_diff_at_smul_fderiv_apply (h := @CanonicalHeights_1.ht) he x' n, exists_alg_equiv_of_fixed_values (h := @CanonicalHeights_1.ht) he x, first_factor_relation_of_product (h := @CanonicalHeights_1.ht) he x y, exi_136 (h := @CanonicalHeights_1.ht) he x,
    exists_subst_hom_preserving_constant (h := @CanonicalHeights_1.ht) he x y, bound_succ_of_transfer (h := @CanonicalHeights_1.ht) he x y, fun a => homogeneous_gluing_base_change (h := @CanonicalHeights_1.ht) he x fun p => a p.1 p.2⟩
