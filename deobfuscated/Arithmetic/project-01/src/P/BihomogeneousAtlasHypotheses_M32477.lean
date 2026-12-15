import P.ExistsSubringSpecialization_M30319

open SmoothHypersurfaces_1 ProjectiveVarieties_1.B

namespace ProjectiveVarieties_1.D

structure BihomogeneousAtlasHypotheses : Prop extends ReductionAndAtlasHypotheses where
  finite_ring_of_reduction : exists_unit_derivation_minor_1
  smooth_hypersurface_condition : SmoothHypersurfaces_1.period_valuation_condition
  exists_bihomogeneous_coordinates : W.EquivariantRadialContraction
  field_condition_of_witt_action : W.valuation_lift_condition_4

structure DedekindValuationHypotheses : Prop extends ArithmeticAtlasHypotheses where
  intermediate_valuation_condition_60 : valuation_bound_condition_5
  ring_compatibility_1 : homogeneous_valuation_tests_nonempty
  finite_field_condition_10 : finite_fiber_dedekind_condition
  finite_prime_condition_9 : dedekind_field_condition_8
  polynomial_spec : ideal_norm_condition_4
  exists_quotient_derivation_det : is_local_equation_pair
  core_spec : prime_ideal_condition_1
  natural_valuation_spec : intermediate_field_family_finiteness

structure PolynomialReductionLaws : Prop where
  algebra_identity : BihomogeneousAtlasHypotheses → finite_enlargement_eval_height_bound → finite_of_specialization_height_bounds → polynomial_tuple_of_value_compatibility
  structural_identity : BihomogeneousAtlasHypotheses → eq_zero_of_vanishes_on_rational_blocks
  field_identity : BihomogeneousAtlasHypotheses → finite_rational_specialization_values
  finset_identity : BihomogeneousAtlasHypotheses → finite_rational_specialization_values → absolute_value_field_hypothesis
  summand : BihomogeneousAtlasHypotheses → specialization_valuation_extension_condition
  content : BihomogeneousAtlasHypotheses → specialization_valuation_extension_condition → homogeneous_representatives_mod_ideal
  proper : BihomogeneousAtlasHypotheses → system_label_condition
  finite_field_identity : BihomogeneousAtlasHypotheses → system_label_condition → valuation_elimination_condition
  base_identity_eq : BihomogeneousAtlasHypotheses → polynomial_family_bound_of_fiberwise_presentation
  ideal_identity_eq : BihomogeneousAtlasHypotheses → specialization_valuation_extension_condition → ideal_equality_of_residue_equality
  polynomial_identity_eq : BihomogeneousAtlasHypotheses → homogeneous_representatives_mod_ideal → system_label_condition → polynomial_family_bound_of_fiberwise_presentation → exists_exponential_integrability_bounds
  nat_identity_eq : BihomogeneousAtlasHypotheses → specialization_valuation_extension_condition → valuation_elimination_condition → polynomial_family_bound_of_fiberwise_presentation → ideal_equality_of_residue_equality → exists_exponential_integrability_bounds → uniform_projective_family_and_good_reduction
  exists_rational_matrix_polynomials : BihomogeneousAtlasHypotheses → eq_zero_of_vanishes_on_rational_blocks → polynomial_encoding_of_scaled_matrix_action
  finite_algebra_eq : BihomogeneousAtlasHypotheses → matrix_orbit_membership_specialization
  intermediate_valuation_lt_eq : BihomogeneousAtlasHypotheses → (∀ a, 0 < a → rational_matrix_bound a 0) → chart_compatibility_of_local_smoothness → ProjectiveVarieties_1.PointSubgroupData → polynomial_derivation_value_compatibility → ∀ a, 0 < a → valuation_index_relation a 0
  polynomial_lt_eq : BihomogeneousAtlasHypotheses → local_expansion_over_valuation_subrings → polynomial_value_compatibility_transfer → ∀ a b, 0 < a → 0 < b → valuation_index_relation a b
  algebra_identity_eq : BihomogeneousAtlasHypotheses → polynomial_tuple_of_value_compatibility → absolute_value_field_hypothesis → polynomial_encoding_of_scaled_matrix_action → matrix_orbit_membership_specialization → finite_geometric_orbit_representatives
  auxiliary_result_eq : BihomogeneousAtlasHypotheses → finite_polynomial_stabilizer_of_cone_transform
  conclusion_eq : BihomogeneousAtlasHypotheses → scalar_of_scalar_pow_and_congruent_one
  finite_index_eq_1 : BihomogeneousAtlasHypotheses → scalar_of_scalar_pow_and_congruent_one → mapped_matrix_eq_smul_of_quotient_pow_eq_one
  finite_index_aux_eq : BihomogeneousAtlasHypotheses → finite_polynomial_stabilizer_of_cone_transform → mapped_matrix_eq_smul_of_quotient_pow_eq_one → finite_projective_orbit_descent
  linear : BihomogeneousAtlasHypotheses → uniform_projective_family_and_good_reduction → finite_geometric_orbit_representatives → finite_projective_orbit_descent → ∀ a b, 0 < a → valuation_index_relation a b → IntermediateFieldValuations_4.polynomial_jet_compatibility a b

structure ValuationReductionLaws : Prop where
  valuation_reduction_4 : DedekindValuationHypotheses → log_derivative_expansion_with_integrality → prime_power_window_valuation_condition
  exists_universal_polynomial_system : DedekindValuationHypotheses → eq_zero_of_vanishes_on_rational_blocks → universal_polynomial_family_action
  ideal_valuation_of_submodule : DedekindValuationHypotheses → specialization_valuation_extension_condition → valuation_elimination_condition → uniform_moved_ideal_presentation
  polynomial_of_data : DedekindValuationHypotheses → ideal_polynomial_relation_specialization
  intermediate_ideal_of_valuation : DedekindValuationHypotheses → valuation_unit_test_condition → polynomial_value_compatibility_transfer → polynomial_tuple_of_value_compatibility → absolute_value_field_hypothesis → universal_polynomial_family_action → uniform_moved_ideal_presentation → ideal_polynomial_relation_specialization → finite_ideal_relation_cover
  components : DedekindValuationHypotheses → polynomial_size_arithmetic_bound_1
  field_algebra_of_prime : DedekindValuationHypotheses → homogeneous_representatives_mod_ideal → function_field_valuation_existence
  field_algebra_of_prime_and_finiteness : DedekindValuationHypotheses → homogeneous_representatives_mod_ideal → system_label_condition → valuation_derivation_transfer
  field_valuation_of_data : DedekindValuationHypotheses → valuation_extension_uniqueness
  aux_field_valuation_of_data : DedekindValuationHypotheses → tame_valuation_automorphism_rigidity
  ideal_valuation_of_field : DedekindValuationHypotheses → function_field_valuation_existence → valuation_derivation_transfer → valuation_extension_uniqueness → tame_valuation_automorphism_rigidity → automorphism_uniqueness_of_fixed_ratios
  projective_valuation_criterion : DedekindValuationHypotheses → finite_ideal_relation_cover → polynomial_size_arithmetic_bound_1 → automorphism_uniqueness_of_fixed_ratios → IntermediateFieldValuations_4.projective_valuation_matrix_condition

theorem polynomial_jet_compatibility_add (o : BihomogeneousAtlasHypotheses) (q : PolynomialReductionLaws) (h_arg_2320 : finite_enlargement_eval_height_bound) (h_arg_13000 : finite_of_specialization_height_bounds) :
    ∀ a b, 0 < a → valuation_index_relation a b → IntermediateFieldValuations_4.polynomial_jet_compatibility a b :=
  have h_loc_18280 := q.algebra_identity o h_arg_2320 h_arg_13000
  have h_loc_21182 := q.structural_identity o
  have h_loc_76 := q.field_identity o
  have h_loc_22311 := q.finset_identity o h_loc_76
  have h_loc_18747 := q.summand o
  have h_loc_8099 := q.content o h_loc_18747
  have h_loc_804 := q.proper o
  have h_loc_21651 := q.finite_field_identity o h_loc_804
  have h_loc_4476 := q.base_identity_eq o
  have h_loc_7413 := q.ideal_identity_eq o h_loc_18747
  have h_loc_13115 := q.polynomial_identity_eq o h_loc_8099 h_loc_804 h_loc_4476
  have h_loc_1145 := q.nat_identity_eq o h_loc_18747 h_loc_21651 h_loc_4476 h_loc_7413 h_loc_13115
  have h_loc_6520 := q.exists_rational_matrix_polynomials o h_loc_21182
  have h_loc_2336 := q.finite_algebra_eq o
  have h_loc_25198 := q.algebra_identity_eq o h_loc_18280 h_loc_22311 h_loc_6520 h_loc_2336
  have h_loc_20267 := q.auxiliary_result_eq o
  have h_loc_19341 := q.conclusion_eq o
  have h_loc_17410 := q.finite_index_eq_1 o h_loc_19341
  have h_loc_14042 := q.finite_index_aux_eq o h_loc_20267 h_loc_17410
  have h_loc_15374 := q.linear o h_loc_1145 h_loc_25198 h_loc_14042
  h_loc_15374

theorem shafarevich_of_field_bounds (o : BihomogeneousAtlasHypotheses) (o' : DedekindValuationHypotheses) (q : PolynomialReductionLaws) (q' : ValuationReductionLaws) (h_arg_2320 : finite_enlargement_eval_height_bound) (h_arg_13000 : finite_of_specialization_height_bounds)
    (h_loc_4828 : valuation_unit_test_condition) (h_arg_10019 : polynomial_value_compatibility_transfer) : IntermediateFieldValuations_4.projective_valuation_matrix_condition :=
  have h_loc_18280 := q.algebra_identity o h_arg_2320 h_arg_13000
  have h_loc_21182 := q.structural_identity o
  have h_loc_76 := q.field_identity o
  have h_loc_22311 := q.finset_identity o h_loc_76
  have h_loc_18747 := q.summand o
  have h_loc_8099 := q.content o h_loc_18747
  have h_loc_804 := q.proper o
  have h_loc_21651 := q.finite_field_identity o h_loc_804
  have h_loc_17526 := q'.exists_universal_polynomial_system o' h_loc_21182
  have h_loc_14608 := q'.ideal_valuation_of_submodule o' h_loc_18747 h_loc_21651
  have h_loc_22451 := q'.polynomial_of_data o'
  have h_loc_1962 := q'.intermediate_ideal_of_valuation o' h_loc_4828 h_arg_10019 h_loc_18280 h_loc_22311 h_loc_17526 h_loc_14608 h_loc_22451
  have h_loc_6310 := q'.components o'
  have h_loc_12212 := q'.field_algebra_of_prime o' h_loc_8099
  have h_loc_23037 := q'.field_algebra_of_prime_and_finiteness o' h_loc_8099 h_loc_804
  have h_loc_8703 := q'.field_valuation_of_data o'
  have h_loc_8634 := q'.aux_field_valuation_of_data o'
  have h_loc_3269 := q'.ideal_valuation_of_field o' h_loc_12212 h_loc_23037 h_loc_8703 h_loc_8634
  have h_loc_10567 := q'.projective_valuation_criterion o' h_loc_1962 h_loc_6310 h_loc_3269
  h_loc_10567

end ProjectiveVarieties_1.D
