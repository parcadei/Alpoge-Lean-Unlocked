import P.ExistsFieldExtensionOfIntegral_M16617
import P.RationalUltrascale_M19765

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate

structure ValuationChainHypotheses : Prop extends ValuationGrowthHypotheses, NumberFieldExtensionHypotheses where
  local_trivialization_of_constant_fibers : BoxMeasureSpace
  number_field_condition_8 : absolute_value_comparison_3
  powers : valuation_extension_condition_2
  chain : ProjectiveKobayashiChain
  valuation_condition_8 : nonarchimedean_bound_condition_2
  geometric_field_condition_2 : global_place_condition_2
  integral_subfield_condition : number_field_norm_condition_2
  rational_place_condition_3 : PolynomialLinearAlgebra_1.DenseRationalPlaceSystem.log_height_comp_algebra_map_eq_finrank_mul

theorem core_data_of_valuation_growth (s : ModularIndependenceHypotheses) (b : ValuationGrowthHypotheses) (h : PolynomialLinearAlgebra_1.DenseRationalPlaceSystem.log_height_comp_algebra_map_eq_finrank_mul) : ValuationChainHypotheses :=
  ⟨b, s.top b, s.box_space_of_identity b (s.modular_linear_independence_2 b), s.number_field_of_growth_1 b, s.ring_of_integers_condition_6 b, s.kobayashi_chain_of_growth b, s.valuation_of_powers b (s.ring_of_integers_condition_6 b),
    s.field_of_growth b, s.intermediate_integrality_of_growth b, h⟩

def base_condition_13 : Prop := ValuationChainHypotheses → exists_derivation_intertwining_aeval
def local_condition_2 : Prop := ValuationChainHypotheses → derivations_proportional_of_same_coordinates
def auxiliary_condition_30 : Prop := ValuationChainHypotheses → place_absolute_value_condition_2
def comparison_hypothesis : Prop := ValuationChainHypotheses → derivation_coordinates_perm_up_to_sign
def global_condition_1 : Prop := ValuationChainHypotheses → exists_derivation_intertwining_aeval → derivations_proportional_of_same_coordinates → place_absolute_value_condition_2 → derivation_coordinates_perm_up_to_sign → sharp_mordell_conjecture_1
def polynomial_bound_of_adapted_lift : Prop := ValuationChainHypotheses → linear_system_solution_quot_size_bound
def quantitative_bound_condition : Prop := ValuationChainHypotheses → polynomial_map_family_condition
def tangent_of_valuation_chain : Prop := ValuationChainHypotheses → Tangent_1
def structural_hypothesis_2 : Prop := ValuationChainHypotheses → number_field_height_condition
def finite_condition : Prop := ValuationChainHypotheses → exists_derivation_intertwining_aeval → absolute_value_condition_12
def auxiliary_bound_1 : Prop := ValuationChainHypotheses → number_field_absolute_value_bound_3
def core_condition_25 : Prop := ValuationChainHypotheses → exists_derivation_intertwining_aeval → geometric_inequality_condition
def finite_family_condition_17 : Prop := ValuationChainHypotheses → archimedean_height_estimate_2
def transfer_hypothesis : Prop := ValuationChainHypotheses → linear_system_solution_quot_size_bound → archimedean_height_estimate_2 → nonarchimedean_height_estimate
def model_hypothesis : Prop := ValuationChainHypotheses → radial_contraction_valued_subfield_condition
def uniform_condition : Prop := ValuationChainHypotheses → number_field_absolute_norm_condition
def generic_condition : Prop := ValuationChainHypotheses → bivariate_coefficient_and_eval_transfer
def structural_condition_15 : Prop := ValuationChainHypotheses → height_product_condition
def core_auxiliary_condition_2 : Prop := ValuationChainHypotheses → local_height_estimate
def extension_condition : Prop := ValuationChainHypotheses → height_sum_condition
def comparison_condition_5 : Prop := ValuationChainHypotheses → height_product_condition → local_height_estimate → height_sum_condition → algebraic_mem_sup_adjoin_of_bounded_degree
def existence_hypothesis_5 : Prop := ValuationChainHypotheses → algebraicity_and_finrank_over_coordinate
def polynomial_abs_bound_of_valuation_chain : Prop := ValuationChainHypotheses → polynomial_absolute_value_bound
def restriction_condition_1 : Prop := ValuationChainHypotheses → bivariate_coefficient_and_eval_transfer → local_height_estimate → algebraic_mem_sup_adjoin_of_bounded_degree → algebraicity_and_finrank_over_coordinate → polynomial_absolute_value_bound →
  global_height_estimate_1
def regularity_hypothesis : Prop := ValuationChainHypotheses → GaloisThetaForms
def core_conclusion_2 : Prop := ValuationChainHypotheses → intermediate_field_embeds_complex
def ring_structure_condition : Prop := ValuationChainHypotheses → algebraicity_and_finrank_over_coordinate → GaloisThetaForms → intermediate_field_embeds_complex → rational_exponent_condition
def mv_polynomial_restriction : Prop := ValuationChainHypotheses → chart_good_locus
def polynomial_degree_bound_of_valuation_chain : Prop := ValuationChainHypotheses → polynomial_degree_bound_condition_1
def number_field_extension_condition_47 : Prop := ValuationChainHypotheses → polynomial_degree_bound_condition_1 → specialized_root_height_bound
def comparison_condition_10 : Prop := ValuationChainHypotheses → number_field_absolute_norm_condition → bivariate_coefficient_and_eval_transfer → global_height_estimate_1 → rational_exponent_condition → chart_good_locus → specialized_root_height_bound →
  normalized_place_condition_1
def uniform_bound_condition_5 : Prop := ValuationChainHypotheses → global_height_comparison
def effective_bound_condition_10 : Prop := ValuationChainHypotheses → exists_ultrafilter_valuation_subring
def reduction_condition_8 : Prop := ValuationChainHypotheses → height_uniformity_condition_1
def uniform_control_condition : Prop := ValuationChainHypotheses → number_field_absolute_bound_1
def transfer_condition_1 : Prop := ValuationChainHypotheses → arithmetic_absolute_value_condition_3
def existence_condition_2 : Prop := ValuationChainHypotheses → number_field_absolute_bound_1 → arithmetic_absolute_value_condition_3 → coordinate_model_compatible
def iterated_growth_condition : Prop := ValuationChainHypotheses → height_uniformity_condition_2
def admissibility_hypothesis : Prop := ValuationChainHypotheses → operator_matrix_transport_and_adjoint
def core_local_reduction : Prop := ValuationChainHypotheses → number_field_valuation_condition_4
def open_section_evaluation : Prop := ValuationChainHypotheses → ultrascale_valuation_condition
def admissibility_core_hypothesis_1 : Prop := ValuationChainHypotheses → number_field_valuation_condition_4 → ded_100
def model_condition : Prop := ValuationChainHypotheses → number_field_valuation_condition_4 → ded_100 → rational_values_unique_up_to_unit
def core_existence_property_1 : Prop := ValuationChainHypotheses → number_field_valuation_condition_4 → ded_100 → ultrascale_valuation_condition → ultrafilter_rational_value_lifting
def lifting_hypothesis : Prop := ValuationChainHypotheses → number_field_valuation_condition_4 → ded_100 → ultrascale_valuation_condition → local_dedekind_condition
def uniqueness_condition_1 : Prop := ValuationChainHypotheses → number_field_valuation_condition_4 → number_field_absolute_norm_condition → exists_ultrafilter_valuation_subring → ultrafilter_rational_value_lifting → local_dedekind_condition → uniform_local_value_cover
def bounded_valuations_of_tower_hypotheses : Prop := ValuationChainHypotheses → number_field_valuation_condition_4 → intermediate_field_valuation_comparison_1
def uniform_growth_condition_1 : Prop := ValuationChainHypotheses → number_field_valuation_condition_4 → ded_100 → ultrascale_valuation_condition → height_uniformity_condition_1 → uniform_local_value_cover → intermediate_field_valuation_comparison_1 → uniform_local_values_under_base_change
def absolute_value_valuation_agreement : Prop := ValuationChainHypotheses → number_field_valuation_condition_4 → ded_100 → absolute_value_valuation_compatibility
def boundedness_condition : Prop := ValuationChainHypotheses → number_field_valuation_condition_4 → ded_100 → ultrascale_arithmetic_valuation_condition
def growth_bound_condition_4 : Prop := ValuationChainHypotheses → affine_open_dedekind_model
def local_degree_condition_3 : Prop := ValuationChainHypotheses → number_field_valuation_condition_45
def closure_condition_3 : Prop := ValuationChainHypotheses → radial_contraction_valued_subfield_condition → number_field_valuation_bound_20
def uniform_comparison_condition_2 : Prop := ValuationChainHypotheses → quadratic_presentation_height_base_change
def ultrascale_valuation_submodule_condition : Prop := ValuationChainHypotheses → ultrascale_arithmetic_valuation_condition → RationalUltrascale
def auxiliary_comparison : Prop := ValuationChainHypotheses → global_height_comparison → coordinate_model_compatible → height_uniformity_condition_2 → operator_matrix_transport_and_adjoint → number_field_valuation_condition_45 → RationalUltrascale → has_product_formula
def compatibility_condition_5 : Prop := ValuationChainHypotheses → exists_section_unit_at_point
def stability_condition : Prop := ValuationChainHypotheses → absolute_value_condition_12 → number_field_valuation_condition_4 → exists_local_regular_differential_data
def finiteness_condition_3 : Prop := ValuationChainHypotheses → number_field_valuation_condition_4 → AlmostSuperadditiveObservable
def extension_condition_6 : Prop := ValuationChainHypotheses → number_field_valuation_condition_4 → AlmostSuperadditiveObservable → valuation_absolute_value_condition_2
def descent_condition : Prop := ValuationChainHypotheses → number_field_absolute_value_bound_3 → valuation_absolute_value_condition_2 → PolynomialReconstructionConditions
def lifting_condition : Prop := ValuationChainHypotheses → number_field_valuation_condition_4 → ded_100 → ultrascale_valuation_condition → absolute_value_valuation_compatibility → ultrascale_arithmetic_valuation_condition → polynomial_level_space
def local_dimension_condition : Prop := ValuationChainHypotheses → polynomial_map_family_condition → Tangent_1 → number_field_valuation_condition_4 → ded_100 → absolute_value_valuation_compatibility → affine_open_dedekind_model → valuation_absolute_value_condition_2 →
  polynomial_level_space → differential_model_place_and_parameter_laws
def normalization_condition_4 : Prop := ValuationChainHypotheses → linear_system_solution_quot_size_bound → number_field_valuation_condition_4 → ded_100 → absolute_value_valuation_compatibility → AlmostSuperadditiveObservable → valuation_absolute_value_condition_2 → polynomial_level_space →
  differential_model_place_and_parameter_laws → witt_polynomial_atlas_condition
def local_height_bound : Prop := ValuationChainHypotheses → number_field_valuation_condition_4 → ded_100 → absolute_value_valuation_compatibility → ultrascale_arithmetic_valuation_condition → AlmostSuperadditiveObservable → polynomial_level_space → differential_model_place_and_parameter_laws
  → atlas_exponent_condition
def representation_condition_3 : Prop := ValuationChainHypotheses → number_field_valuation_condition_4 → ded_100 → absolute_value_valuation_compatibility → ultrascale_arithmetic_valuation_condition → number_field_valuation_condition_45 → AlmostSuperadditiveObservable →
  witt_polynomial_atlas_condition → atlas_exponent_condition → weighted_frame_polynomials_of_specialization
def auxiliary_bound_condition_1 : Prop := ValuationChainHypotheses → number_field_height_condition → valuation_absolute_value_condition_2 → smooth_relative_curve_of_parameter_condition
def auxiliary_hypothesis_8 : Prop := ValuationChainHypotheses → number_field_valuation_bound_20 → valuation_absolute_value_condition_2 → smooth_relative_curve_of_parameter_condition → valuation_ramification_condition
def expansion_hypothesis : Prop := ValuationChainHypotheses → ultrascale_valuation_condition → absolute_value_valuation_compatibility → affine_open_dedekind_model → polynomial_level_space → local_degree_bound
def approximation_condition_1 : Prop := ValuationChainHypotheses → ultrascale_valuation_condition → valuation_ramification_condition → local_degree_bound → linear_forms_subspace_of_basic_open
def core_reduction_criterion : Prop := ValuationChainHypotheses → number_field_valuation_condition_4 → WeightedPolynomialBound
def compatibility_hypothesis : Prop := ValuationChainHypotheses → number_field_valuation_condition_4 → valuation_coordinate_bound
def uniform_estimate_condition : Prop := ValuationChainHypotheses → number_field_valuation_condition_4 → ded_100 → weighted_rational_value_identity
def bounded_comparison_condition : Prop := ValuationChainHypotheses → nonarchimedean_height_estimate → normalized_place_condition_1 → height_uniformity_condition_1 → ded_100 → ultrascale_valuation_condition → AlmostSuperadditiveObservable →
  polynomial_level_space → differential_model_place_and_parameter_laws → linear_forms_subspace_of_basic_open → exists_finite_auxiliary_size_witnesses
def boundedness_hypothesis_1 : Prop := ValuationChainHypotheses → number_field_valuation_condition_4 → ded_100 → uniform_local_values_under_base_change → absolute_value_valuation_compatibility → ultrascale_arithmetic_valuation_condition → AlmostSuperadditiveObservable → PolynomialReconstructionConditions →
  weighted_frame_polynomials_of_specialization → WeightedPolynomialBound → valuation_coordinate_bound → weighted_rational_value_identity → exists_finite_auxiliary_size_witnesses → curve_point_height_of_bivariate_height
def uniform_bound_condition_2 : Prop := ValuationChainHypotheses → exists_section_unit_at_point → exists_local_regular_differential_data → AlmostSuperadditiveObservable → WeightedPolynomialBound → mordell_family_pullback_with_integral_frame
def separation_condition : Prop := ValuationChainHypotheses → quadratic_presentation_height_base_change → has_product_formula → curve_point_height_of_bivariate_height → sharp_mordell_bound_4

structure ModelLiftingPrinciples : Prop where
  structural_condition_5 : base_condition_13
  finite_index_condition_66 : local_condition_2
  multivariate_polynomial_data : auxiliary_condition_30
  finite_coordinate_condition_10 : comparison_hypothesis
  ring_algebra_of_coordinates : global_condition_1
  intermediate_integrality_3 : polynomial_bound_of_adapted_lift
  auxiliary_bound_3 : quantitative_bound_condition
  tangent_data : tangent_of_valuation_chain
  base_compatibility : structural_hypothesis_2
  comparison_condition_4 : finite_condition
  base_condition_26 : auxiliary_bound_1
  dedekind_of_ring_algebra : core_condition_25
  field_ring_condition_6 : finite_family_condition_17
  absolute_value_of_polynomial : transfer_hypothesis
  valuation_ideal_condition_13 : model_hypothesis
  auxiliary_field_condition : uniform_condition
  witt_polynomial_data : generic_condition
  intermediate_integer_condition : structural_condition_15
  algebra_condition_9 : core_auxiliary_condition_2
  intermediate_integral_data : extension_condition
  finite_algebra_of_intermediate : comparison_condition_5
  compatibility_1 : existence_hypothesis_5
  intermediate_polynomial_data : polynomial_abs_bound_of_valuation_chain
  polynomial_of_finite_algebra : restriction_condition_1
  galois_data : regularity_hypothesis
  admissibility_2 : core_conclusion_2
  valuation_of_galois : ring_structure_condition
  clearS : mv_polynomial_restriction
  normalization_1 : polynomial_degree_bound_of_valuation_chain
  polynomial_of_finite_set : number_field_extension_condition_47
  polynomial_of_valuation : comparison_condition_10
  number_field_valuation_7 : uniform_bound_condition_5
  field_valuation_data : effective_bound_condition_10
  finite_field_data_1 : reduction_condition_8
  consistency : uniform_control_condition
  extended_nonnegative_bound_3 : transfer_condition_1
  analytic_bound_of_absolute_value : existence_condition_2
  absolute_value_valuation : iterated_growth_condition
  number_field_matrix_1 : admissibility_hypothesis
  compatibility_condition_1 : core_local_reduction
  analytic_differential_data_4 : open_section_evaluation
  auxiliary_bound_2 : admissibility_core_hypothesis_1
  scheme_integral_of_dedekind : model_condition
  integrality_of_scheme_field : core_existence_property_1
  valuation_of_scheme_field : lifting_hypothesis
  scheme_integral_of_valuation : uniqueness_condition_1
  polynomial_of_integral_scheme : bounded_valuations_of_tower_hypotheses
  field_of_scheme_polynomial : uniform_growth_condition_1
  place_bound_5 : absolute_value_valuation_agreement
  initial_condition_4 : boundedness_condition
  auxiliary_condition_7 : growth_bound_condition_4
  number_field_data : local_degree_condition_3
  scheme_integral_of_ideal : closure_condition_3
  number_field_polynomial_5 : uniform_comparison_condition_2
  ultrascale_of_field : ultrascale_valuation_submodule_condition
  finite_set_of_ultrascale : auxiliary_comparison
  auxiliary_number_field : compatibility_condition_5
  initial_condition_10 : stability_condition
  number_field_of_integral_scheme : finiteness_condition_3
  finite_family_of_scheme : extension_condition_6
  polynomial_reconstruction : descent_condition
  closure_condition_1 : lifting_condition
  valuation_of_tangent_bound : local_dimension_condition
  geometry_of_valuation : normalization_condition_4
  valuation_of_ring_algebra : local_height_bound
  number_field_of_geometry : representation_condition_3
  valuation_of_prime_ideal : auxiliary_bound_condition_1
  field_of_prime_valuation : auxiliary_hypothesis_8
  field_algebra_of_scheme : expansion_hypothesis
  valuation_of_field_algebra : approximation_condition_1
  weighted_polynomial_bound_1 : core_reduction_criterion
  valuation_of_integral_scheme : compatibility_hypothesis
  field_of_dedekind : uniform_estimate_condition
  geometry_of_local_bounds : bounded_comparison_condition
  polynomial_of_reconstruction : boundedness_hypothesis_1
  field_of_weighted_bound : uniform_bound_condition_2
  dedekind_of_polynomial : separation_condition

structure GeometricAuxiliaryHypotheses : Prop where
  dedekind_spec_1 : sharp_mordell_bound_4
  integral_scheme_condition : rational_values_unique_up_to_unit
  ring_algebra_condition_3 : sharp_mordell_conjecture_1
  geometric_inequality_of_normal_level : geometric_inequality_condition
  number_field_spec : mordell_family_pullback_with_integral_frame

theorem ModelLiftingPrinciples.top (s : ModelLiftingPrinciples) (b : ValuationChainHypotheses) : GeometricAuxiliaryHypotheses :=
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
  ⟨h_loc_20249, h_loc_11278, h_loc_15959, h_loc_12319, h_loc_8219⟩

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
