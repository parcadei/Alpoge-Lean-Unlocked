import P.WittCoordinateLift_M05499

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem

open valued_extension_condition

structure ValuationGrowthHypotheses : Prop where
  has_100 : IntermediateFieldIndependence_2.Bou_101
  val : Val.EquivariantRadialContraction
  valuation_finset_condition_2 : Val.aeval_div_prod_pow_mem_valuation_subring
  place : AbsoluteValueExtensionLaws
  extend_absolute_value : ArchimedeanFormConditions
  matrix_absolute_value_condition : global_absolute_value_condition_5
  rat : galois_derivation_and_linear_descent
  scheme_absolute_value_data : Scheme.Ari_101
  change : SmoothCurve_1.curve_base_change_condition
  place_condition_1 : Scheme.absolute_value_bound_condition_6
  field_algebra_condition_17 : Scheme.embedding_order_of_pair_size_le_one
  exists_galois_extension_of_solution : Scheme.torsion_conjecture
  number_field_abs_value_condition_3 : Scheme.absolute_value_bound_5
  submodule_independence_1 : Scheme.number_field_absolute_value_condition_9
  finite_submodule_data : Scheme.compatible_valuation_subring_extension
  number_field_extension_condition_157 : Scheme.differential_parameter_change
  scheme_polynomial_condition : Scheme.cartier_image_on_subfield_closure
  tower_1 : Scheme.Tow_100
  exists_curve_derivation_bound : Scheme.AffineRatioCover
  finite_valuation_condition_41 : Scheme.finite_place_condition_of_smooth_atlas
  scheme_valuation_property_1 : Scheme.valuation_level_zero_of_frobenius_lift

theorem block_evaluation_bound (h_loc_9531 : global_height_condition_1) (h_arg_495 : number_field_abs_bound_hypothesis) (h_arg_7983 : local_norm_condition_1) (h_arg_10913 : nonarchimedean_bound_of_interpolation)
    (h_arg_9742 : place_comparison_of_nonarchimedean_bound) (h_loc_3650 : number_field_absolute_value_law) (h_arg_11395 : tag_angle_of_witt_and_residue) (h_arg_11323 : absolute_height_of_witt_growth)
    (h_arg_9597 : number_field_abs_comparison_condition) (h_arg_10051 : valuation_comparison_criterion) (h_arg_2024 : number_field_abs_extension_condition) (h_arg_5169 : absolute_value_lift)
    (h_arg_4275 : local_bound_of_norm_estimates) (h_arg_5375 : global_norm_reduction) (h_arg_3467 : absolute_product_of_interpolation) (h_arg_10340 : scheme_local_bound)
    (h_arg_1853 : scheme_comparison_criterion) (h_loc_1554 : arithmetic_growth_of_local_bounds) (h_arg_8087 : witt_relation_ring_hypothesis) (h_arg_9563 : number_field_abs_growth_condition)
    (h_exists_155 : iterate_field_degree_condition) (h_arg_2214 : scheme_extension_criterion) (h_arg_13888 : number_field_abs_height_condition) (dual_matrix_condition : admissibility_hypothesis)
    (h_arg_8664 : arithmetic_height_reduction) (h_arg_1829 : genus_bound_criterion) :
    ValuationGrowthHypotheses → number_field_ideal_condition_16 ∧ ((∀ g, 2 ≤ g → SmoothCurve_1.sharp_mordell_conjecture_for_genus g) → polynomial_height_condition_9 → curve_bound_with_log_norms) := fun g =>
  have h_loc_5806 : FiniteSetWithZeroAndFinset := h_loc_9531 g.has_100 g.val
  have h_loc_8837 : number_field_abs_bound_condition := h_arg_495
  have h_loc_778 : archimedean_bound_1 := h_arg_7983
  have h_loc_24466 : nonarchimedean_bound_1 := h_arg_10913 g.has_100 g.val g.extend_absolute_value.eq h_loc_778
  have h_loc_3399 : place_comparison_condition_3 := h_arg_9742 g.val g.valuation_finset_condition_2 h_loc_24466
  have h_loc_18375 : witt_growth_condition := h_loc_3650 g.has_100 g.val
  have h_loc_3767 : tag_angle_condition := h_arg_11395
  have h_loc_8396 : weighted_radial_decay_bound := h_arg_11323 g.val h_loc_24466 h_loc_18375 h_loc_3767
  have h_loc_24128 : archimedean_bound := h_arg_9597
  have h_loc_6978 : local_absolute_bound_1 := h_arg_10051 g.val h_loc_8396 h_loc_24128
  have h_loc_12508 : point_preserves_bounded_nonvanishing := h_arg_2024
  have h_loc_3286 : global_absolute_bound := h_arg_5169 g.place
  have h_loc_18385 : arithmetic_abs_condition := h_arg_4275 g.has_100 g.extend_absolute_value.eq h_loc_5806 h_loc_8837
  have h_loc_17998 : valuation_coefficient_bound := h_arg_5375 g.place h_loc_3399 h_loc_6978 h_loc_12508 h_loc_3286 h_loc_18385
  have h_loc_18575 : absolute_product_condition := h_arg_3467 g.has_100 g.rat
  have h_loc_11236 : arithmetic_abs_bound_1 := h_arg_10340 g.scheme_absolute_value_data
  have h_loc_3992 : embedding_order_of_pair_size := h_arg_1853 g.has_100 g.scheme_absolute_value_data g.place_condition_1 g.field_algebra_condition_17 h_loc_11236
  have h_loc_7479 : arithmetic_growth_condition := h_loc_1554 g.has_100 g.place g.extend_absolute_value g.matrix_absolute_value_condition h_loc_5806 h_loc_3992
  have h_loc_6746 : intermediate_field_valuation_condition_1 :=
    h_arg_8087 g.has_100 g.place g.scheme_absolute_value_data g.place_condition_1 g.exists_galois_extension_of_solution g.number_field_abs_value_condition_3 g.submodule_independence_1 g.finite_submodule_data g.number_field_extension_condition_157 h_loc_11236
  have h_loc_7475 : smooth_curve_quadratic_presentation := h_arg_9563 g.scheme_absolute_value_data
  have h_loc_21549 : Base := h_exists_155 g.scheme_absolute_value_data g.place_condition_1 g.exists_galois_extension_of_solution g.submodule_independence_1 g.scheme_polynomial_condition g.tower_1
  have h_loc_21683 : absolute_sum_condition := h_arg_2214 g.has_100 g.scheme_absolute_value_data g.place_condition_1 g.exists_curve_derivation_bound g.finite_valuation_condition_41
  have h_loc_15352 : GermEmbedding := h_arg_13888 g.scheme_absolute_value_data g.place
  have h_loc_11659 : operator_matrix_transport_and_adjoint := dual_matrix_condition g.change g.place h_loc_17998 h_loc_6746 h_loc_15352
  have h_loc_3623 : number_field_ideal_condition_16 :=
    h_arg_8664 g.has_100 g.change g.place h_loc_17998 h_loc_18575 h_loc_7479 h_loc_6746 h_loc_7475 h_loc_21549 h_loc_15352
  ⟨h_loc_3623, h_arg_1829 g.place g.scheme_valuation_property_1 h_loc_3992 h_loc_6746 h_loc_21549 h_loc_21683 h_loc_15352 h_loc_11659
    h_loc_3623⟩

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem
