import P.Closed_M25736

namespace w_arith.ValuedFieldExtensions_5.Scheme

theorem block_evaluation_bound (h_arg_5816 : closed_absolute_value_bound) (h_arg_12746 : closed_absolute_value_extension_condition) (h_arg_3405 : absolute_value_restriction_condition_2)
    (h_arg_451 : closed_absolute_value_product_condition) (h_arg_9262 : extension_condition_of_finite_place_and_integral) (h_arg_1266 : integral_ideal_condition_of_interpolation) (h_arg_9372 : absolute_value_sum_condition)
    (h_arg_3018 : absolute_value_power_condition_1) (h_arg_4890 : archimedean_estimate_reduction) (h_loc_16415 : valuation_field_extension_property) (h_arg_12171 : closed_number_field_norm_condition)
    (h_arg_137 : arithmetic_norm_condition) (h_arg_2837 : affine_ratio_cover_of_prime_independence) (h_arg_5307 : closed_absolute_value_height_bound) (h_arg_1568 : closed_absolute_value_bound_condition)
    (h_arg_13029 : closed_archimedean_bound) (h_arg_14056 : closed_nonarchimedean_bound) (h_arg_7646 : closed_local_height_condition) (h_arg_11722 : global_height_condition)
    (h_arg_14784 : embedding_bound_2) (h_arg_8861 : conjugate_bound) (h_arg_12143 : closed_norm_comparison_condition) (h_arg_5137 : scheme_norm_condition)
    (h_arg_13389 : closed_place_bound) (h_arg_14306 : closed_height_comparison_condition) (h_arg_7634 : tower_constants_of_height_interpolation) (h_arg_12345 : prime_polynomial_reduction_2) :
    Ari_101 → IntermediateFieldIndependence_2.Bou_101 → (∀ g, 2 ≤ g → SmoothCurve_1.sharp_mordell_conjecture_for_genus g) → dedekind_weight_condition_2 → vojta_point_inequality := fun k c sp fb =>
  have h_loc_496 : CenteredValuation := h_arg_5816
  have h_loc_18918 : arithmetic_norm_bound := h_arg_12746 k
  have h_loc_9922 : arithmetic_norm_comparison := h_arg_3405 k
  have h_loc_3960 : absolute_value_comparison := h_arg_451
  have h_loc_21780 : number_field_extension_condition := h_arg_9262 k h_loc_496
  have h_loc_1180 : submodule_fg_of_finite_dimensional_containment := h_arg_1266 h_loc_496 h_loc_21780
  have h_loc_25177 : InvariantSpanningFamily := h_arg_9372
  have h_loc_6371 : bombieri_lang_condition := h_arg_3018
  have h_loc_8824 : Closed_1 := h_arg_4890 h_loc_496 h_loc_6371
  have h_loc_12638 : DifferentialMatrixModel := h_loc_16415
  have h_loc_7134 : arithmetic_norm_estimate := h_arg_12171 k
  have h_loc_24221 : CompatibleCoordinateModel := h_arg_137 k h_loc_496 h_loc_18918 h_loc_9922 h_loc_12638 h_loc_7134
  have h_loc_7904 : AffineRatioCover := h_arg_2837 k h_loc_496 h_loc_3960 h_loc_24221
  have h_loc_10430 : valuation_level_zero_of_frobenius_lift := h_arg_5307 k h_loc_496
  have h_loc_16345 : absolute_value_bound_condition_6 := h_arg_1568 k
  have h_loc_11473 : torsion_conjecture := h_arg_13029 k
  have h_loc_21211 : absolute_value_bound_5 := h_arg_14056 c k
  have h_loc_23060 : number_field_absolute_value_condition_9 := h_arg_7646 c h_loc_11473 h_loc_21211
  have h_loc_13587 : compatible_valuation_subring_extension := h_arg_11722
  have h_loc_20122 : number_field_absolute_value_bound_6 := h_arg_14784 h_loc_496 h_loc_6371 h_loc_11473 h_loc_13587
  have h_loc_2948 : finite_place_condition_of_smooth_atlas := h_arg_8861 h_loc_496 h_loc_1180 h_loc_25177 h_loc_8824 h_loc_23060 h_loc_20122
  have h_loc_2370 : absolute_value_normalization_9 := h_arg_12143 k
  have h_loc_13324 : embedding_order_of_pair_size_le_one := h_arg_5137 c k h_loc_2370
  have h_loc_12500 : cartier_image_on_subfield_closure := h_arg_13389 h_loc_11473
  have h_loc_5406 : differential_parameter_change := h_arg_14306 k
  have h_loc_15045 : Tow_100 := h_arg_7634 c k
  h_arg_12345 k h_loc_7904 h_loc_10430 h_loc_16345 h_loc_11473 h_loc_23060 h_loc_2948 h_loc_13324 h_loc_12500 h_loc_5406 h_loc_15045 sp fb

end w_arith.ValuedFieldExtensions_5.Scheme
