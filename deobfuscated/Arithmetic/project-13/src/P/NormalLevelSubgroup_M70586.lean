import P.ExistsEquivariantResidueModels_M26685
import P.ModelLiftingPrinciples_M89658
import P.LogResidueNormNonneg_M89280
import P.CubicSplittingSizeBounds_M19687

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply incidence_update FilteredValuationUnit)

theorem finite_prime_of_descent (h_arg_13737 : scaled_rounding_of_valuative_rank_one_bounds) (ref : finite_prime_family_condition_2) (good : prime_cardinality_condition)
    (exists_kernel_vector_or_bounded_multiplier : prime_family_finiteness_condition) (top : finite_type_prime_condition_1)
    (local_exponent_sum_sub_correction : prime_counting_hypothesis) (small : finite_prime_family_estimate_1) (difference_eq_sum_self_pairings : prime_family_condition) (finite_polynomial_system_estimate : prime_average_bound)
    (mat_109 : prime_density_hypothesis) :
    finite_prime_condition_2 := by
  intro A n ι _ _ K dep τ hK sh nonneg_of_nonneg_on_cuts M hc hM hM'
  obtain ⟨R⟩ := ref K dep τ hK sh
  obtain ⟨q, m, hq, padic_norm_le_of_dvd, clean⟩ := good K dep τ hK.num sh R nonneg_of_nonneg_on_cuts M hc hM hM'
  obtain ⟨homogeneous_relation_matrix, mv, embedding_weights_of_nonreal_conjugates, off⟩ := mat_109 K dep τ hK.num sh R q m hq
  have r := h_arg_13737 K dep τ hK.num sh
  refine ⟨⟨q, R.field_range_le_of_ratios_generate q m, R.F, hom_100 K dep ∘ exists_valuation_adapted_coordinates K dep τ, fun l => m * commute_or_bounded_common_multiple K τ l, mv, hq.le,
    ((A.exi_101 q).filtration_projection_properties _ 0).2.1, R.adapted_coordinate_data, fun α => ⟨(r.kind.2 α ▸ (r.size (exists_valuation_adapted_coordinates K dep τ α)).1 :),
        (r.size _).2⟩, homogeneous_relation_matrix, embedding_weights_of_nonreal_conjugates, fun z hz => (off z hz).2,
    (exists_kernel_vector_or_bounded_multiplier K dep τ hK.num sh R q m hq).2.2, top K dep τ hK.num sh R q m hq,
        local_exponent_sum_sub_correction K dep τ hK.num sh R q m hq,
    small K dep τ hK.num sh R q m hq⟩, padic_norm_le_of_dvd, fun ω hω hτ =>
        ⟨R.theta_subobject q m ω, ((A.exi_101 q).filtration_projection_properties _ 0).2.1,
    difference_eq_sum_self_pairings K dep τ hK.num sh R q m hq ω hτ (clean ω hω), fun z hz supp =>
      finite_polynomial_system_estimate K dep τ hK.num sh R q m hq ω z _ supp (off z fun l I => (hz l I).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))).1⟩⟩

structure NormalLevelSubgroup : Prop where
  arithmetic_bound_condition_2 : prime_condition_of_splitting_1
  prime_norm_bound_holds_1 : prime_norm_bound_hypothesis
  transfer : index_block_hypothesis
  base_condition_15 : local_prime_model_hypothesis
  scale_compatibility : extension_hypothesis_1
  scale_condition_6 : prime_arithmetic_hypothesis_1
  scale_condition_1 : number_field_prime_compatibility_1
  height_control : initial_number_field_prime_condition
  growth_condition_2 : prime_place_bound_of_height_transfer
  arithmetic_bound_6 : weighted_subobject_bound_of_height_transfer
  normalization_condition_3 : global_condition
  nonnegative_bound : prime_ramification_of_extension
  auxiliary_condition_25 : regularity_hypothesis_2
  number_field_bound_11 : core_condition_3
  finite_set_property_of_metric_bound : core_comparison_condition_5
  number_field_bound_16 : core_extension_condition_3
  midpoint : place_midpoint_bound_hypothesis
  scale_condition_2 : boundedness_hypothesis_3
  scale_condition_3 : finite_arithmetic_comparison
  arithmetic_condition_9 : finite_arithmetic_structure
  scale_condition_5 : arithmetic_prime_condition_of_splitting

theorem prime_level_descent (arith : ∃ A : DenseRationalPlaceSystem, dense_rational_place_system_condition A) (extend : exists_local_models_with_masked_pair_finiteness)
    (exists_bihomogeneous_coordinates : number_field_prime_condition_28) (h_arg_2270 : prime_splitting_condition_1)
    (number_field_prime_condition_holds_6 : number_field_prime_condition_35) (h_arg_14413 : arithmetic_matrix_condition_4)
    (level : exists_prime_cutoff_with_exact_fibre_bounds) (exists_map_of_projective_relations : NormalLevelSubgroup)
    (st : ModelLiftingPrinciples) : AlmostSuperadditiveObservable := by
  have arithmetic_bound_condition_2 : subobject_interval_small_exception_laws := exists_map_of_projective_relations.arithmetic_bound_condition_2 h_arg_2270
  have prime_norm_bound_holds_1 : log_residue_norm_and_arithmetic_bounds := exists_map_of_projective_relations.prime_norm_bound_holds_1
  have transfer : HeightTransfer_1 := exists_map_of_projective_relations.transfer arithmetic_bound_condition_2
  have base_condition_15 : prime_local_model_condition := exists_map_of_projective_relations.base_condition_15
  have scale_compatibility : number_field_prime_condition_7 := exists_map_of_projective_relations.scale_compatibility
  have scale_condition_6 : prime_arithmetic_condition_3 := exists_map_of_projective_relations.scale_condition_6
  have scale_condition_1 : number_field_prime_condition_13 := exists_map_of_projective_relations.scale_condition_1
  have height_control : number_field_prime_condition_2 := exists_map_of_projective_relations.height_control
  have growth_condition_2 : prime_place_bound := exists_map_of_projective_relations.growth_condition_2 arithmetic_bound_condition_2 transfer scale_compatibility
  have arithmetic_bound_6 : weighted_subobject_bound := exists_map_of_projective_relations.arithmetic_bound_6 arithmetic_bound_condition_2 transfer scale_compatibility scale_condition_6
  have normalization_condition_3 : prime_extension_condition_2 := exists_map_of_projective_relations.normalization_condition_3 arithmetic_bound_condition_2 prime_norm_bound_holds_1
  have nonnegative_bound : prime_ramification_condition_2 := exists_map_of_projective_relations.nonnegative_bound arithmetic_bound_condition_2 scale_compatibility normalization_condition_3
  have auxiliary_condition_25 : number_field_prime_condition_12 := exists_map_of_projective_relations.auxiliary_condition_25 arithmetic_bound_condition_2 transfer scale_compatibility
  have number_field_bound_11 : prime_midpoint_lower_bound := exists_map_of_projective_relations.number_field_bound_11
  have finite_set_property_of_metric_bound : orbit_sum_and_distance_bounds := exists_map_of_projective_relations.finite_set_property_of_metric_bound arithmetic_bound_condition_2 transfer number_field_bound_11
  have number_field_bound_16 : place_above_prime_condition := exists_map_of_projective_relations.number_field_bound_16 transfer finite_set_property_of_metric_bound
  have midpoint : place_midpoint_bound := exists_map_of_projective_relations.midpoint
  have scale_condition_2 : finite_set_arithmetic_condition_1 := exists_map_of_projective_relations.scale_condition_2 scale_compatibility scale_condition_6
  have scale_condition_3 : dist_half_smul_le_of_dist_le := exists_map_of_projective_relations.scale_condition_3
  have arithmetic_condition_9 : dyadic_reduction_card_and_interval_bounds := exists_map_of_projective_relations.arithmetic_condition_9
  have scale_condition_5 : quotient_lift_of_exact_fibre_bounds := exists_map_of_projective_relations.scale_condition_5 h_arg_2270
  have finish : prime_decomposition_condition := st.finish arithmetic_bound_condition_2 base_condition_15 scale_compatibility scale_condition_6
  have finite_nnreal_spec : prime_degree_condition_3 := st.finite_nnreal_spec arithmetic_bound_condition_2 scale_compatibility scale_condition_6 scale_condition_1 finish
  have number_field_bound_4 : scale_lift_block_sum_laws := st.number_field_bound_4 arithmetic_bound_condition_2 transfer scale_condition_1 scale_condition_2 finish
  have house_bound_1 : local_factor_prime_norm_bound := st.house_bound_1 arithmetic_bound_condition_2 prime_norm_bound_holds_1 scale_compatibility scale_condition_6 scale_condition_1 normalization_condition_3
      scale_condition_3 finish
  have number_field_linear_independence_4 : prime_splitting_condition_3 := st.number_field_linear_independence_4 arithmetic_bound_condition_2 base_condition_15 scale_compatibility scale_condition_6 scale_condition_1
      arithmetic_bound_6 finish
  have log_estimate : lift_of_scaled_weights := st.log_estimate arithmetic_bound_condition_2 scale_condition_6 scale_condition_1 height_control finish
  have natural_bound : local_factor_prime_data_condition := st.natural_bound number_field_prime_condition_holds_6
  have finite_support_criterion : arithmetic_mv_polynomial_condition := st.finite_support_criterion
  have matrix_identity_1 : local_factor_prime_field_condition := st.matrix_identity_1 finite_support_criterion
  have swapAt : prime_support_bound_2 := st.swapAt scale_compatibility finite_support_criterion
  have residue_matrix_property_1 : local_factor_prime_place_condition := st.residue_matrix_property_1 scale_compatibility finite_support_criterion
  have prime_decomposition_condition_holds : prime_decomposition_condition_1 := st.prime_decomposition_condition_holds scale_condition_1
  have number_field_finset_property_3 : probability_action_and_periodic_submodule := st.number_field_finset_property_3 arithmetic_bound_condition_2 nonnegative_bound finite_support_criterion
  have house_estimate : weighted_order_swap := st.house_estimate arithmetic_bound_condition_2 prime_norm_bound_holds_1 scale_condition_6 scale_condition_1 growth_condition_2 base_condition_15
      swapAt number_field_finset_property_3
  have finite_family_condition_1 : prime_local_condition := st.finite_family_condition_1
  have residue_field_data : local_factor_prime_condition := st.residue_field_data arithmetic_bound_condition_2 prime_norm_bound_holds_1 scale_compatibility scale_condition_6 scale_condition_1
      growth_condition_2
    base_condition_15 scale_condition_3 finish finite_support_criterion residue_matrix_property_1 number_field_finset_property_3 house_estimate finite_family_condition_1
  have house_control : prime_distribution_condition_7 := st.house_control arithmetic_bound_condition_2 prime_norm_bound_holds_1 scale_condition_6 scale_condition_1 growth_condition_2
      base_condition_15 finish
    finite_support_criterion swapAt number_field_finset_property_3 house_estimate finite_family_condition_1
  have number_field_matrix_condition_5 : prime_number_field_hypothesis := st.number_field_matrix_condition_5 arithmetic_bound_condition_2 scale_condition_6 scale_condition_1 finish finite_nnreal_spec number_field_bound_4
      finite_support_criterion matrix_identity_1
  have house_bound : prime_place_comparison := st.house_bound prime_norm_bound_holds_1 finite_nnreal_spec number_field_linear_independence_4 finite_support_criterion prime_decomposition_condition_holds
      house_control number_field_matrix_condition_5
  have number_field_matrix_property_1 : prime_arithmetic_hypothesis := st.number_field_matrix_property_1 finite_nnreal_spec number_field_bound_4 house_bound_1 number_field_linear_independence_4 log_estimate
  have finset_weight_bound : local_factor_prime_norm_condition := st.finset_weight_bound finite_nnreal_spec number_field_matrix_property_1
  have index_bound : prime_degree_condition_2 := st.index_bound finite_nnreal_spec finite_support_criterion prime_decomposition_condition_holds residue_field_data number_field_matrix_condition_5
  have arithmetic_matrix_condition_3 : local_factor_prime_extension_condition := st.arithmetic_matrix_condition_3 index_bound house_bound number_field_matrix_condition_5
  have finite_arithmetic_condition_1 : local_factor_prime_distribution_condition := st.finite_arithmetic_condition_1 prime_norm_bound_holds_1 finite_support_criterion prime_decomposition_condition_holds house_control house_bound
      arithmetic_matrix_condition_3
    number_field_matrix_condition_5
  have nnreal_estimate : prime_index_condition := st.nnreal_estimate transfer
  have measure_independence_eq : finite_prime_condition_6 := st.measure_independence_eq arithmetic_bound_condition_2 transfer scale_compatibility scale_condition_6 auxiliary_condition_25 nnreal_estimate
  have finite_family_eq_1 : block_frame_and_weight_action_laws := st.finite_family_eq_1
  have natural_number_bound_2 : prime_ideal_condition_33 := st.natural_number_bound_2 arithmetic_bound_condition_2 scale_compatibility measure_independence_eq finite_family_eq_1
  have finite_set_identity : finite_prime_condition_1 := st.finite_set_identity measure_independence_eq finite_family_eq_1
  have finite_type_eq : separated_scale_invariance_and_permutation := st.finite_type_eq scale_condition_1
  have real_identity : lie_representation_approximation_bounds := st.real_identity arithmetic_bound_condition_2 base_condition_15 scale_condition_6 growth_condition_2 nnreal_estimate
  have finite_norm_bound_7 : finite_prime_projector_condition := st.finite_norm_bound_7
  have finite_index_spec_1 : prime_distribution_condition_13 := st.finite_index_spec_1 arithmetic_bound_condition_2 scale_compatibility scale_condition_6 arithmetic_bound_6 finite_family_eq_1
  have number_field_nnreal_spec : prime_place_condition := st.number_field_nnreal_spec arithmetic_bound_condition_2 prime_norm_bound_holds_1 scale_condition_6 nonnegative_bound
  have prime_weight_estimate_2 : finite_type_prime_condition := st.prime_weight_estimate_2 arithmetic_bound_condition_2 prime_norm_bound_holds_1 measure_independence_eq finite_family_eq_1 finite_type_eq real_identity number_field_nnreal_spec
  have finset_property : prime_exponent_bound := st.finset_property arithmetic_bound_condition_2 transfer scale_condition_6 scale_condition_2 nnreal_estimate
  have weighted_product_bound_2 : DisjointPrimeBlocks := st.weighted_product_bound_2 nnreal_estimate measure_independence_eq finite_type_eq real_identity finset_property
  have upperBound : polynomial_parameter_bound := st.upperBound
  have matrix_norm_cutoff : projector_finite_prime_condition := st.matrix_norm_cutoff
  have finite_family_eq : scaled_rounding_of_valuative_rank_one_bounds := st.finite_family_eq
  have finite_index_identity : valuation_adapted_coordinate_condition := st.finite_index_identity finite_family_eq
  have finset_card_eq : finite_prime_family_condition_3 := st.finset_card_eq base_condition_15 finite_family_eq
  have fin_spec : prime_avoidance_and_weight_condition := st.fin_spec base_condition_15 finite_family_eq finset_card_eq
  have finset_identity_1 : finite_prime_family_condition_2 := st.finset_identity_1 finite_family_eq finite_index_spec_1 natural_number_bound_2 weighted_product_bound_2
  have number_field_valuation_spec_1 : prime_cardinality_condition := st.number_field_valuation_spec_1 arithmetic_bound_condition_2 transfer finite_family_eq nnreal_estimate prime_weight_estimate_2
  have finset_spec_1 : finite_prime_bound := st.finset_spec_1 finite_family_eq finite_norm_bound_7
  have number_field_prime_criterion_3 : prime_family_finiteness_condition := st.number_field_prime_criterion_3 finite_family_eq finset_card_eq measure_independence_eq finite_type_eq real_identity
      finite_norm_bound_7 finset_spec_1
  have prime_measure_spec : finite_nilpotence_condition := st.prime_measure_spec arithmetic_bound_condition_2 finite_family_eq finite_index_identity finite_type_eq
  have base_condition_of_polynomial_relation : base_condition := st.base_condition_of_polynomial_relation midpoint finset_card_eq
  have nnreal_log_spec : finite_prime_condition_11 := st.nnreal_log_spec number_field_prime_criterion_3 base_condition_of_polynomial_relation
  have nnreal_log_bound : finite_type_prime_condition_1 := st.nnreal_log_bound auxiliary_condition_25 number_field_bound_16 nnreal_estimate number_field_prime_criterion_3 prime_measure_spec
      nnreal_log_spec
  have real_log_identity_1 : prime_counting_hypothesis := st.real_log_identity_1 finite_family_eq finset_card_eq fin_spec natural_number_bound_2 finite_type_eq real_identity
  have number_field_norm_bound_2 : finite_prime_family_estimate_1 := st.number_field_norm_bound_2 finite_family_eq finite_index_identity finite_type_eq number_field_prime_criterion_3
  have nnreal_log_estimate : prime_family_condition := st.nnreal_log_estimate finite_family_eq finset_card_eq measure_independence_eq finite_type_eq real_identity
  have finite_family_bound_11 : prime_average_bound := st.finite_family_bound_11 finite_family_eq measure_independence_eq finite_family_eq_1 finite_type_eq real_identity
  have prime_cardinality_bound_1 : prime_density_hypothesis := st.prime_cardinality_bound_1 finite_family_eq finite_index_identity finite_type_eq
  have prime_residue_identity : place_system_condition_under_eval := st.prime_residue_identity scale_compatibility finite_family_eq_1
  have nnreal_real_spec : arithmetic_matrix_rank_condition := st.nnreal_real_spec auxiliary_condition_25 finite_family_eq finset_card_eq nnreal_estimate measure_independence_eq
      finite_type_eq real_identity
  have nnreal_coe_relation : arithmetic_matrix_lifting_condition := st.nnreal_coe_relation auxiliary_condition_25 nnreal_estimate measure_independence_eq
  have finite_nnreal_bound : arithmetic_matrix_periodicity := st.finite_nnreal_bound finite_family_eq finset_card_eq finite_index_spec_1 measure_independence_eq finite_type_eq real_identity nnreal_estimate
      nnreal_coe_relation
  have residue_finset_identity : arithmetic_matrix_condition_7 := st.residue_finset_identity arithmetic_bound_condition_2 scale_compatibility scale_condition_6 nnreal_estimate
  have prime_finset_spec : number_field_matrix_specialization_condition := st.prime_finset_spec arithmetic_bound_condition_2
  have nat_bound_1 : specialization_number_field_matrix_condition := st.nat_bound_1 arithmetic_bound_condition_2 finite_family_eq finite_type_eq prime_finset_spec
  have number_field_card_bound_1 : arithmetic_matrix_condition_2 := st.number_field_card_bound_1 measure_independence_eq finite_family_eq_1 finite_set_identity residue_finset_identity prime_finset_spec
  have real_bound_identity : arithmetic_matrix_condition_1 := st.real_bound_identity arithmetic_bound_condition_2 prime_residue_identity nat_bound_1 number_field_card_bound_1
  have log_bound_spec : arithmetic_matrix_reduction := st.log_bound_spec auxiliary_condition_25 nnreal_estimate measure_independence_eq real_bound_identity upperBound
  have corner : residue_specialization_field_condition := st.corner base_condition_15 finite_family_eq measure_independence_eq finite_family_eq_1 finite_type_eq real_identity
  have finite_nnreal_condition : arithmetic_matrix_bound_2 := st.finite_nnreal_condition auxiliary_condition_25 nnreal_estimate finite_family_eq_1 real_bound_identity
  have prime_fintype_spec : arithmetic_matrix_comparison := st.prime_fintype_spec finite_family_eq_1 nat_bound_1 number_field_card_bound_1
  have congruence : matrix_subgroup_condition := st.congruence prime_norm_bound_holds_1 nnreal_estimate measure_independence_eq finite_family_eq_1 finite_set_identity number_field_nnreal_spec
      nnreal_real_spec
    residue_finset_identity nat_bound_1 number_field_card_bound_1
  have liouville : Liouville := st.liouville finite_family_eq measure_independence_eq finite_family_eq_1 finite_set_identity finite_type_eq real_identity
      matrix_norm_cutoff
    real_bound_identity log_bound_spec corner
  have reduction : ResidueFieldSpecialization := st.reduction arithmetic_bound_condition_2 prime_norm_bound_holds_1 finite_family_eq finite_type_eq nat_bound_1
      number_field_card_bound_1
  have natural_number_estimate_2 : number_field_matrix_condition_9 := st.natural_number_estimate_2
  have polynomial_parts : masked_coefficient_condition := st.polynomial_parts
  have number_field_finset_spec : prime_bound_of_matrix_estimate := st.number_field_finset_spec prime_norm_bound_holds_1 natural_number_estimate_2
  have residue_identity_1 : arithmetic_matrix_specialization_condition := st.residue_identity_1 finite_family_eq_1
  have h_loc_15081 : finite_prime_condition_2 := finite_prime_of_descent finite_family_eq finset_identity_1 number_field_valuation_spec_1 number_field_prime_criterion_3
      nnreal_log_bound real_log_identity_1
    number_field_norm_bound_2 nnreal_log_estimate finite_family_bound_11 prime_cardinality_bound_1
  have nat_bound : matrix_scale_transfer := st.nat_bound natural_number_estimate_2 polynomial_parts residue_identity_1 h_loc_15081
      finite_nnreal_bound
    finite_nnreal_condition prime_fintype_spec congruence liouville reduction number_field_finset_spec
  have arithmetic_log_bound : degree_lower_bound_and_dyadic_scales := st.arithmetic_log_bound
  have finite_set_bound_5 : real_bound_condition := st.finite_set_bound_5 arithmetic_condition_9
  have log_exp_identity : block_model_weight_bound := st.log_exp_identity
  have finite_prime_estimate_2 : finite_number_field_condition_2 := st.finite_prime_estimate_2 log_exp_identity
  have prime_theorem_eq : number_field_prime_condition_10 := st.prime_theorem_eq h_arg_2270 finite_set_bound_5 log_exp_identity
  have integer_nat_relation : finite_place_family_condition := st.integer_nat_relation log_exp_identity finite_prime_estimate_2 prime_theorem_eq finset_weight_bound
  have nonnegative_arithmetic_bound : prime_splitting_condition_2 := st.nonnegative_arithmetic_bound prime_norm_bound_holds_1 log_exp_identity
  have number_field_finset_bound_3 : quotient_block_prime_conditions := st.number_field_finset_bound_3 arithmetic_bound_condition_2 prime_norm_bound_holds_1 scale_condition_6 finite_nnreal_spec finite_arithmetic_condition_1 log_exp_identity
      finite_prime_estimate_2
    prime_theorem_eq integer_nat_relation
  intro F _ _ T s m J hyp one blo_104
  obtain ⟨A₀, frob⟩ := arith
  obtain ⟨d₀⟩ := nonempty_subspace_degree A₀
  obtain ⟨B, dg, height_bound_of_log_estimate⟩ := extend A₀ d₀ F frob
  obtain ⟨nm, n0, -, -⟩ := E.RationalUltrascale.cubic_splitting_size_bounds hyp
  obtain ⟨tol, V, U, p, j₀, t, par⟩ := arithmetic_log_bound F T.n m J n0 nm blo_104
  obtain ⟨G⟩ := h_arg_14413 F T.n (U ^ 13) n0
  obtain ⟨Ω⟩ := natural_bound F
  obtain ⟨s₁, s₂⟩ := finite_set_bound_5 F _ _ _ _ _ _ _ _ G par
  obtain ⟨S₀, num, exi_138, sizes, -, ξ, cont⟩ :=
      level d₀ T.n J t _ n0 par.level.1 par.level.2.1 par.level.2.2
    (fun z hz => ⟨(s₁ z hz).1, (s₁ z hz).2.1⟩) s₂
  let A : MaskedCoefficientBounds := ⟨F, A₀, d₀, B, dg⟩
  obtain ⟨S, exists_invariant_of_bounded_degree⟩ := scale_condition_5 (A := A) S₀ ξ (exists_bihomogeneous_coordinates A) (S₀.parameter_nonneg_4.trans num.exists_integral_lift_of_integer.2.1) cont
  have pre : FermionicVacuumRelations (A := A) S₀ S _ _ (100 * m ^ 3) V U p j₀ J t G Ω :=
      ⟨par, num, exi_138, exists_invariant_of_bounded_degree, sizes, height_bound_of_log_estimate⟩
  exact nat_bound (A := A) T (block_model_of_quotient S (100 * m ^ 3) V U j₀ J t Ω) s m _
    ⟨nonnegative_arithmetic_bound pre, (number_field_finset_bound_3 pre).1, (number_field_finset_bound_3 pre).2⟩ hyp one rfl tol

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
