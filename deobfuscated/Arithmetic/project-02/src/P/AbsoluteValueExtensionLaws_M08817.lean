module
public import P.AbsoluteValueExtensionLaws_M72557
public import P.PlaceNormNonneg_M75334
public import P.LogResidueNormNonneg_M32194
public import P.FinsumLogPlaceBound_M07997
public import P.SupremumPow_M31142

@[expose] public section

namespace w_arith.MonotoneChainCompleteness

theorem absolute_value_extension_laws_1 : AbsoluteValueExtensionLaws := by
  intro F _ _
  exact ⟨fun w x y => ⟨AbsoluteValueExtensionLaws.integral_local_product_estimate w x y, AbsoluteValueExtensionLaws.place_norm_inv w x, AbsoluteValueExtensionLaws.place_norm_nonneg w x,
      AbsoluteValueExtensionLaws.place_norm_eq_zero_iff w x, AbsoluteValueExtensionLaws.place_norm_add_le w x y⟩,
    fun w N N' => ⟨AbsoluteValueExtensionLaws.one_le_coeff_bound w N, AbsoluteValueExtensionLaws.valuation_mul_le_pow_add_1 w N N', AbsoluteValueExtensionLaws.log_residue_norm_nonneg w,
      AbsoluteValueExtensionLaws.log_residue_norm_le_log_bound w N⟩,
    fun _ hx => ⟨AbsoluteValueExtensionLaws.finite_place_norm_ne_one hx, AbsoluteValueExtensionLaws.sum_log_norm_eq_zero hx⟩, AbsoluteValueExtensionLaws.finsum_log_place_bound,
    fun _ _ _ hx => AbsoluteValueExtensionLaws.log_height_eq_place_sum hx⟩

end w_arith.MonotoneChainCompleteness
