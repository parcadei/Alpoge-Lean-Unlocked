import P.SpecializationAtMarkedPoint_M87108

namespace w_arith.SmoothCurve_1.CyclicInvariantDivisor
open witt_homogeneous_certificate

structure WittHomogeneityHypotheses : Prop extends ValuationChainHypotheses where
  ring_algebra_compat : witt_homogeneous_certificate.exists_derivation_intertwining_aeval
  coordinate_spec : witt_homogeneous_certificate.derivations_proportional_of_same_coordinates
  witt_polynomial : witt_homogeneous_certificate.place_absolute_value_condition_2
  degree_index_spec : witt_homogeneous_certificate.derivation_coordinates_perm_up_to_sign
  algebra_spec : sharp_mordell_conjecture_1
  homogeneous_polynomial : witt_homogeneous_certificate.linear_system_solution_quot_size_bound
  polynomial_system_bound_3 : witt_homogeneous_certificate.polynomial_map_family_condition
  tangent_2 : witt_homogeneous_certificate.Tangent_1
  prime_ideal_spec : witt_homogeneous_certificate.number_field_height_condition
  coordinate_polynomial_6 : witt_homogeneous_certificate.absolute_value_condition_12
  ideal_submodule_data_1 : witt_homogeneous_certificate.number_field_absolute_value_bound_3
  dedekind_domain_spec : geometric_inequality_condition
  field_ring_compat : witt_homogeneous_certificate.archimedean_height_estimate_2
  witt_absolute_value_bound : witt_homogeneous_certificate.nonarchimedean_height_estimate
  ideal_valuation_spec : witt_homogeneous_certificate.radial_contraction_valued_subfield_condition
  witt_field_condition_3 : witt_homogeneous_certificate.number_field_absolute_norm_condition
  witt_polynomial_condition_2 : witt_homogeneous_certificate.bivariate_coefficient_and_eval_transfer
  intermediate_integer_spec : witt_homogeneous_certificate.height_product_condition
  witt_algebra_condition : witt_homogeneous_certificate.local_height_estimate
  intermediate_integer_bound : witt_homogeneous_certificate.height_sum_condition
  finite_algebra_condition_4 : witt_homogeneous_certificate.algebraic_mem_sup_adjoin_of_bounded_degree
  integral_data : witt_homogeneous_certificate.algebraicity_and_finrank_over_coordinate
  witt_intermediate_polynomial : witt_homogeneous_certificate.polynomial_absolute_value_bound
  homogeneous_polynomial_condition_2 : witt_homogeneous_certificate.global_height_estimate_1
  galois_data_1 : witt_homogeneous_certificate.GaloisThetaForms
  homogeneous_polynomial_data : witt_homogeneous_certificate.intermediate_field_embeds_complex
  intermediate_valuation_1 : witt_homogeneous_certificate.rational_exponent_condition
  number_field_integrality_21 : witt_homogeneous_certificate.chart_good_locus
  ring_elements : witt_homogeneous_certificate.polynomial_degree_bound_condition_1
  number_field_polynomial_data_4 : witt_homogeneous_certificate.specialized_root_height_bound
  number_field_polynomial_spec_1 : witt_homogeneous_certificate.normalized_place_condition_1
  witt_valuation_condition_1 : witt_homogeneous_certificate.global_height_comparison
  valuation_condition_15 : witt_homogeneous_certificate.exists_ultrafilter_valuation_subring
  finite_field_condition_4 : witt_homogeneous_certificate.height_uniformity_condition_1
  number_field_abs_value_condition_4 : witt_homogeneous_certificate.number_field_absolute_bound_1
  nonnegative_real_bound : witt_homogeneous_certificate.arithmetic_absolute_value_condition_3
  analytic_bound_1 : witt_homogeneous_certificate.coordinate_model_compatible
  absolute_value_compat : witt_homogeneous_certificate.height_uniformity_condition_2
  witt_matrix_data : witt_homogeneous_certificate.operator_matrix_transport_and_adjoint
  witt_integrality : witt_homogeneous_certificate.number_field_valuation_condition_4
  homogeneous_scheme_condition : witt_homogeneous_certificate.ultrascale_valuation_condition
  dedekind_integrality : witt_homogeneous_certificate.ded_100
  scheme_integrality_1 : rational_values_unique_up_to_unit
  scheme_integrality_condition : witt_homogeneous_certificate.ultrafilter_rational_value_lifting
  intermediate_field_valuation_data_1 : witt_homogeneous_certificate.local_dedekind_condition
  integral_scheme_spec : witt_homogeneous_certificate.uniform_local_value_cover
  auxiliary_polynomial_9 : witt_homogeneous_certificate.intermediate_field_valuation_comparison_1
  witt_field_condition_2 : witt_homogeneous_certificate.uniform_local_values_under_base_change
  log_data : witt_homogeneous_certificate.absolute_value_valuation_compatibility
  witt_field_condition : witt_homogeneous_certificate.ultrascale_arithmetic_valuation_condition
  field_spec : witt_homogeneous_certificate.affine_open_dedekind_model
  number_field_extension_condition_48 : witt_homogeneous_certificate.number_field_valuation_condition_45
  scheme_integrality_test : witt_homogeneous_certificate.number_field_valuation_bound_20
  polynomial_relation_5 : witt_homogeneous_certificate.quadratic_presentation_height_base_change
  exists_common_valuation_scaling : witt_homogeneous_certificate.RationalUltrascale
  number_field_elements : witt_homogeneous_certificate.has_product_formula
  number_field_extension_spec : witt_homogeneous_certificate.exists_section_unit_at_point
  number_field_embedding_spec : witt_homogeneous_certificate.exists_local_regular_differential_data
  witt_homogeneity_condition : witt_homogeneous_certificate.AlmostSuperadditiveObservable
  finite_field_condition_3 : witt_homogeneous_certificate.valuation_absolute_value_condition_2
  polynomial_reconstruction_1 : witt_homogeneous_certificate.PolynomialReconstructionConditions
  algebra_condition_3 : witt_homogeneous_certificate.polynomial_level_space
  witt_number_field_valuation : witt_homogeneous_certificate.differential_model_place_and_parameter_laws
  intermediate_field_geometry : witt_homogeneous_certificate.witt_polynomial_atlas_condition
  polynomial_lower_bound : witt_homogeneous_certificate.atlas_exponent_condition
  witt_number_field_condition : witt_homogeneous_certificate.weighted_frame_polynomials_of_specialization
  finite_place_spec : witt_homogeneous_certificate.smooth_relative_curve_of_parameter_condition
  field_condition_14 : witt_homogeneous_certificate.valuation_ramification_condition
  coefficient_algebra_spec : witt_homogeneous_certificate.local_degree_bound
  number_field_valuation_spec : witt_homogeneous_certificate.linear_forms_subspace_of_basic_open
  weighted_polynomial_bound_3 : witt_homogeneous_certificate.WeightedPolynomialBound
  witt_valuation_condition : witt_homogeneous_certificate.valuation_coordinate_bound
  witt_base_field_condition : witt_homogeneous_certificate.weighted_rational_value_identity
  geometric_data : witt_homogeneous_certificate.exists_finite_auxiliary_size_witnesses
  polynomial_identity_13 : witt_homogeneous_certificate.curve_point_height_of_bivariate_height
  number_field_spec_1 : mordell_family_pullback_with_integral_frame
  dedekind_spec : sharp_mordell_bound_4

theorem bound_index (s : witt_homogeneous_certificate.ModelLiftingPrinciples) (b : ValuationChainHypotheses) : WittHomogeneityHypotheses :=
  have h_loc_11660 := s.structural_condition_5 b
  have h_loc_11210 := s.finite_index_condition_66 b
  have h_loc_10073 := s.multivariate_polynomial_data b
  have h_loc_21840 := s.finite_coordinate_condition_10 b
  have h_loc_15959 := s.ring_algebra_of_coordinates b h_loc_11660 h_loc_11210 h_loc_10073 h_loc_21840
  have h_loc_20521 := s.intermediate_integrality_3 b
  have rank' := s.auxiliary_bound_3 b
  have sequence_conditions := s.tangent_data b
  have h_loc_17541 := s.base_compatibility b
  have h_loc_2031 := s.comparison_condition_4 b h_loc_11660
  have h_loc_22677 := s.base_condition_26 b
  have h_loc_12319 := s.dedekind_of_ring_algebra b h_loc_11660
  have h_loc_2557 := s.field_ring_condition_6 b
  have h_loc_20727 := s.absolute_value_of_polynomial b h_loc_20521 h_loc_2557
  have h_loc_10741 := s.valuation_ideal_condition_13 b
  have h_loc_13350 := s.auxiliary_field_condition b
  have h_loc_21310 := s.witt_polynomial_data b
  have h_loc_21963 := s.intermediate_integer_condition b
  have h_loc_8947 := s.algebra_condition_9 b
  have h_loc_9848 := s.intermediate_integral_data b
  have h_loc_10079 := s.finite_algebra_of_intermediate b h_loc_21963 h_loc_8947 h_loc_9848
  have h_loc_20590 := s.compatibility_1 b
  have relation' := s.intermediate_polynomial_data b
  have h_loc_21987 := s.polynomial_of_finite_algebra b h_loc_21310 h_loc_8947 h_loc_10079 h_loc_20590 relation'
  have h_loc_3974 := s.galois_data b
  have embed' := s.admissibility_2 b
  have h_loc_14652 := s.valuation_of_galois b h_loc_20590 h_loc_3974 embed'
  have h_loc_3509 := s.clearS b
  have h_loc_12266 := s.normalization_1 b
  have h_loc_3685 := s.polynomial_of_finite_set b h_loc_12266
  have h_loc_599 := s.polynomial_of_valuation b h_loc_13350 h_loc_21310 h_loc_21987 h_loc_14652 h_loc_3509 h_loc_3685
  have h_loc_13133 := s.number_field_valuation_7 b
  have h_loc_11386 := s.field_valuation_data b
  have h_loc_6148 := s.finite_field_data_1 b
  have h_loc_23572 := s.consistency b
  have h_loc_23632 := s.extended_nonnegative_bound_3 b
  have h_loc_5924 := s.analytic_bound_of_absolute_value b h_loc_23572 h_loc_23632
  have h_loc_15682 := s.absolute_value_valuation b
  have compare' := s.number_field_matrix_1 b
  have h_loc_1586 := s.compatibility_condition_1 b
  have h_loc_7620 := s.analytic_differential_data_4 b
  have h_loc_2288 := s.auxiliary_bound_2 b h_loc_1586
  have h_loc_11278 := s.scheme_integral_of_dedekind b h_loc_1586 h_loc_2288
  have h_loc_2736 := s.integrality_of_scheme_field b h_loc_1586 h_loc_2288 h_loc_7620
  have h_loc_12640 := s.valuation_of_scheme_field b h_loc_1586 h_loc_2288 h_loc_7620
  have h_loc_20995 := s.scheme_integral_of_valuation b h_loc_1586 h_loc_13350 h_loc_11386 h_loc_2736 h_loc_12640
  have product' := s.polynomial_of_integral_scheme b h_loc_1586
  have h_loc_8022 := s.field_of_scheme_polynomial b h_loc_1586 h_loc_2288 h_loc_7620 h_loc_6148 h_loc_20995 product'
  have restrict' := s.place_bound_5 b h_loc_1586 h_loc_2288
  have h_loc_4620 := s.initial_condition_4 b h_loc_1586 h_loc_2288
  have h_loc_2320 := s.auxiliary_condition_7 b
  have h_loc_23453 := s.number_field_data b
  have h_loc_4936 := s.scheme_integral_of_ideal b h_loc_10741
  have h_loc_2476 := s.number_field_polynomial_5 b
  have stable_lift_rescale := s.ultrascale_of_field b h_loc_4620
  have h_loc_24228 := s.finite_set_of_ultrascale b h_loc_13133 h_loc_5924 h_loc_15682 compare' h_loc_23453 stable_lift_rescale
  have h_loc_23355 := s.auxiliary_number_field b
  have h_loc_9309 := s.initial_condition_10 b h_loc_2031 h_loc_1586
  have h_loc_11080 := s.number_field_of_integral_scheme b h_loc_1586
  have h_loc_9074 := s.finite_family_of_scheme b h_loc_1586 h_loc_11080
  have atlas' := s.polynomial_reconstruction b h_loc_22677 h_loc_9074
  have h_loc_2713 := s.closure_condition_1 b h_loc_1586 h_loc_2288 h_loc_7620 restrict' h_loc_4620
  have h_loc_11632 := s.valuation_of_tangent_bound b rank' sequence_conditions h_loc_1586 h_loc_2288 restrict' h_loc_2320 h_loc_9074
    h_loc_2713
  have h_loc_16086 := s.geometry_of_valuation b h_loc_20521 h_loc_1586 h_loc_2288 restrict' h_loc_11080 h_loc_9074 h_loc_2713
    h_loc_11632
  have h_loc_632 := s.valuation_of_ring_algebra b h_loc_1586 h_loc_2288 restrict' h_loc_4620 h_loc_11080 h_loc_2713 h_loc_11632
  have h_loc_2121 := s.number_field_of_geometry b h_loc_1586 h_loc_2288 restrict' h_loc_4620 h_loc_23453 h_loc_11080
    h_loc_16086 h_loc_632
  have h_loc_8572 := s.valuation_of_prime_ideal b h_loc_17541 h_loc_9074
  have h_loc_3454 := s.field_of_prime_valuation b h_loc_4936 h_loc_9074 h_loc_8572
  have h_loc_18708 := s.field_algebra_of_scheme b h_loc_7620 restrict' h_loc_2320 h_loc_2713
  have h_loc_13234 := s.valuation_of_field_algebra b h_loc_7620 h_loc_3454 h_loc_18708
  have h_loc_15985 := s.weighted_polynomial_bound_1 b h_loc_1586
  have h_loc_19560 := s.valuation_of_integral_scheme b h_loc_1586
  have h_loc_6268 := s.field_of_dedekind b h_loc_1586 h_loc_2288
  have h_loc_9939 := s.geometry_of_local_bounds b h_loc_20727 h_loc_599 h_loc_6148 h_loc_2288 h_loc_7620 h_loc_11080 h_loc_2713
    h_loc_11632 h_loc_13234
  have h_loc_8963 := s.polynomial_of_reconstruction b h_loc_1586 h_loc_2288 h_loc_8022 restrict' h_loc_4620 h_loc_11080 atlas'
    h_loc_2121 h_loc_15985 h_loc_19560 h_loc_6268 h_loc_9939
  have h_loc_8219 := s.field_of_weighted_bound b h_loc_23355 h_loc_9309 h_loc_11080 h_loc_15985
  have h_loc_20249 := s.dedekind_of_polynomial b h_loc_2476 h_loc_24228 h_loc_8963
  ⟨b, h_loc_11660, h_loc_11210, h_loc_10073, h_loc_21840, h_loc_15959, h_loc_20521, rank', sequence_conditions, h_loc_17541,
    h_loc_2031, h_loc_22677, h_loc_12319, h_loc_2557, h_loc_20727, h_loc_10741, h_loc_13350, h_loc_21310,
    h_loc_21963, h_loc_8947, h_loc_9848, h_loc_10079, h_loc_20590, relation', h_loc_21987, h_loc_3974,
    embed', h_loc_14652, h_loc_3509, h_loc_12266, h_loc_3685, h_loc_599, h_loc_13133, h_loc_11386, h_loc_6148, h_loc_23572,
    h_loc_23632, h_loc_5924, h_loc_15682, compare', h_loc_1586, h_loc_7620, h_loc_2288, h_loc_11278, h_loc_2736,
    h_loc_12640, h_loc_20995, product', h_loc_8022, restrict', h_loc_4620, h_loc_2320, h_loc_23453,
    h_loc_4936, h_loc_2476, stable_lift_rescale, h_loc_24228, h_loc_23355, h_loc_9309, h_loc_11080, h_loc_9074,
    atlas', h_loc_2713, h_loc_11632, h_loc_16086, h_loc_632, h_loc_2121, h_loc_8572, h_loc_3454, h_loc_18708,
    h_loc_13234, h_loc_15985, h_loc_19560, h_loc_6268, h_loc_9939, h_loc_8963, h_loc_8219, h_loc_20249⟩

def global_comparison_condition : Prop := WittHomogeneityHypotheses → number_field_valuation_condition_211
def place_hypothesis : Prop := WittHomogeneityHypotheses → valuation_height_bound_4
def uniform_growth_condition_5 : Prop := WittHomogeneityHypotheses → valuation_norm_bound_1
def submodule_generation_bound : Prop := WittHomogeneityHypotheses → subfield_valuation_condition_1
def extension_compatibility_condition_1 : Prop := WittHomogeneityHypotheses → valuation_sum_bound_2
def local_bound_condition : Prop := WittHomogeneityHypotheses → number_field_valuation_condition_211 → valuation_height_bound_4 → valuation_norm_bound_1 → subfield_valuation_condition_1 → valuation_sum_bound_2 → valuation_product_bound_2
def quantitative_hypothesis : Prop := WittHomogeneityHypotheses → subfield_valuation_condition_1 → valuation_bound_condition_4
def reduction_hypothesis : Prop := WittHomogeneityHypotheses → exists_differential_model_of_liftable_tuple
def global_bound_condition_1 : Prop := WittHomogeneityHypotheses → valuation_condition_on_number_fields
def modular_rank_bound_1 : Prop := WittHomogeneityHypotheses → FinitePrefixPermutation
def local_comparison_condition_1 : Prop := WittHomogeneityHypotheses → exists_differential_model_of_liftable_tuple → valuation_condition_on_number_fields → FinitePrefixPermutation → valuation_power_bound_2
def uniform_bound_condition_7 : Prop := WittHomogeneityHypotheses → valuation_difference_bound_2
def quantitative_bound : Prop := WittHomogeneityHypotheses → valuation_difference_bound_2 → dedekind_arithmetic_condition_2
def local_compatibility_condition : Prop := WittHomogeneityHypotheses → valuation_bound_condition_4 → valuation_power_bound_2 → dedekind_arithmetic_condition_2 → valuation_ratio_bound
def comparison_bound_condition : Prop := WittHomogeneityHypotheses → valuation_bound_condition_4 → valuation_ratio_bound → valuation_extension_bound_15
def derivation_compatibility_condition_1 : Prop := WittHomogeneityHypotheses → valuation_product_bound_2 → valuation_extension_bound_15 → valuation_restriction_bound_1
def effective_bound_condition : Prop := WittHomogeneityHypotheses → valuation_restriction_bound_1 → valuation_approximation_condition_5
def core_arithmetic_condition_2 : Prop := WittHomogeneityHypotheses → valuation_bound_condition_4 → valuation_condition_on_number_fields → valuation_approximation_condition_5 → sharp_mordell_count_condition
def finite_bound_condition : Prop := WittHomogeneityHypotheses → exists_trans_det_ne_zero_of_smooth_form
def asymptotic_bound_condition : Prop := WittHomogeneityHypotheses → marked_family_local_unit_locus
def global_estimate_hypothesis : Prop := WittHomogeneityHypotheses → exists_trans_det_ne_zero_of_smooth_form → marked_family_local_unit_locus → valuation_integrality_condition_2
def global_valuation_bound_of_integrality : Prop := WittHomogeneityHypotheses → marked_family_local_unit_locus → valuation_integrality_condition_2 → global_valuation_bound
def global_bound_hypothesis : Prop := WittHomogeneityHypotheses → valuation_nonvanishing_condition
def growth_condition_3 : Prop := WittHomogeneityHypotheses → valuation_nonvanishing_condition → valuation_degree_bound_4
def differential_extension_condition_7 : Prop := WittHomogeneityHypotheses → valuation_ramification_condition_2
def valuation_restriction_of_witt_homogeneity : Prop := WittHomogeneityHypotheses → degree_valuation_restriction_condition
def residue_condition_of_ramification_restriction : Prop := WittHomogeneityHypotheses → valuation_ramification_condition_2 → degree_valuation_restriction_condition → valuation_residue_condition_3
def auxiliary_estimate_condition : Prop := WittHomogeneityHypotheses → arithmetic_valuation_condition_3
def auxiliary_bound_condition_7 : Prop := WittHomogeneityHypotheses → valuation_specialization_condition_10
def upper_bound_condition : Prop := WittHomogeneityHypotheses → marked_family_local_unit_locus → global_valuation_bound → arithmetic_valuation_condition_3 → valuation_specialization_condition_10 → number_field_place_extension_condition
def lower_bound_condition : Prop := WittHomogeneityHypotheses → sharp_mordell_count_condition → marked_family_local_unit_locus → valuation_degree_bound_4 → number_field_place_extension_condition → number_field_valuation_condition_202
def comparison_hypothesis_1 : Prop := WittHomogeneityHypotheses → valuation_residue_condition_3 → number_field_valuation_condition_202 → sharp_height_bound_1

structure ModelLiftingPrinciples : Prop where
  arithmetic_geometry_eq : global_comparison_condition
  scheme_ring_eq : place_hypothesis
  scheme_over_field_eq : uniform_growth_condition_5
  scheme_ring_compatibility : submodule_generation_bound
  prime_result_eq : extension_compatibility_condition_1
  algebra_result_eq : local_bound_condition
  valuation_extension_eq_1 : quantitative_hypothesis
  intermediate_valuation_compatibility_4 : reduction_hypothesis
  intermediate_valuation_data_eq : global_bound_condition_1
  integral_weight_coordinates : modular_rank_bound_1
  valuation_restriction_eq : local_comparison_condition_1
  multivariate_polynomial_eq_1 : uniform_bound_condition_7
  polynomial_comparison_eq_1 : quantitative_bound
  valuation_extension_compatibility_3 : local_compatibility_condition
  algebra_compatibility : comparison_bound_condition
  number_field_extension_eq : derivation_compatibility_condition_1
  scheme_result_eq : effective_bound_condition
  finite_index_eq_2 : core_arithmetic_condition_2
  algebra_theorem_eq : finite_bound_condition
  scheme_data_eq : asymptotic_bound_condition
  scheme_structure_eq : global_estimate_hypothesis
  scheme_relation_eq : global_valuation_bound_of_integrality
  geometric_scheme_eq : global_bound_hypothesis
  scheme_identity_eq : growth_condition_3
  intermediate_field_measure_eq : differential_extension_condition_7
  finite_set_eq : valuation_restriction_of_witt_homogeneity
  absolute_value_result_eq : residue_condition_of_ramification_restriction
  scheme_theorem_eq : auxiliary_estimate_condition
  natural_number_eq : auxiliary_bound_condition_7
  natural_number_identity : upper_bound_condition
  number_field_geometry_eq : lower_bound_condition
  arithmetic_geometry_compatibility : comparison_hypothesis_1

theorem ModelLiftingPrinciples.top (s : ModelLiftingPrinciples) (b : WittHomogeneityHypotheses) : sharp_height_bound_1 :=
  have h_loc_23520 := s.arithmetic_geometry_eq b
  have h_loc_1926 := s.scheme_ring_eq b
  have h_loc_23938 := s.scheme_over_field_eq b
  have derivation_transport_condition := s.scheme_ring_compatibility b
  have h_loc_18315 := s.prime_result_eq b
  have h_loc_11942 := s.algebra_result_eq b h_loc_23520 h_loc_1926 h_loc_23938 derivation_transport_condition h_loc_18315
  have h_loc_24165 := s.valuation_extension_eq_1 b derivation_transport_condition
  have h_loc_82 := s.intermediate_valuation_compatibility_4 b
  have h_loc_15524 := s.intermediate_valuation_data_eq b
  have h_loc_12042 := s.integral_weight_coordinates b
  have h_loc_14142 := s.valuation_restriction_eq b h_loc_82 h_loc_15524 h_loc_12042
  have h_loc_7715 := s.multivariate_polynomial_eq_1 b
  have h_loc_2060 := s.polynomial_comparison_eq_1 b h_loc_7715
  have h_loc_6866 := s.valuation_extension_compatibility_3 b h_loc_24165 h_loc_14142 h_loc_2060
  have h_loc_14187 := s.algebra_compatibility b h_loc_24165 h_loc_6866
  have h_loc_938 := s.number_field_extension_eq b h_loc_11942 h_loc_14187
  have h_loc_9851 := s.scheme_result_eq b h_loc_938
  have h_loc_20926 := s.finite_index_eq_2 b h_loc_24165 h_loc_15524 h_loc_9851
  have h_loc_13455 := s.algebra_theorem_eq b
  have h_loc_9141 := s.scheme_data_eq b
  have h_loc_12012 := s.scheme_structure_eq b h_loc_13455 h_loc_9141
  have refine' := s.scheme_relation_eq b h_loc_9141 h_loc_12012
  have h_loc_19052 := s.geometric_scheme_eq b
  have h_loc_22070 := s.scheme_identity_eq b h_loc_19052
  have h_loc_21457 := s.intermediate_field_measure_eq b
  have h_loc_8216 := s.finite_set_eq b
  have h_loc_1530 := s.absolute_value_result_eq b h_loc_21457 h_loc_8216
  have h_loc_13569 := s.scheme_theorem_eq b
  have h_loc_7659 := s.natural_number_eq b
  have h_loc_23595 := s.natural_number_identity b h_loc_9141 refine' h_loc_13569 h_loc_7659
  have h_loc_10178 := s.number_field_geometry_eq b h_loc_20926 h_loc_9141 h_loc_22070 h_loc_23595
  have h_loc_23404 := s.arithmetic_geometry_compatibility b h_loc_1530 h_loc_10178
  h_loc_23404

end w_arith.SmoothCurve_1.CyclicInvariantDivisor
