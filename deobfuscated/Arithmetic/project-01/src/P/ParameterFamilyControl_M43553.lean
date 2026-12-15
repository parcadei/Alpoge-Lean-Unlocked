import P.ExplicitInequalities_M86570

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

structure ParameterFamilyControl : Prop where
  prime_ideal_condition_holds_2 : lattice_span_and_projective_evaluation
  differential_of_matrix_submodule : lattice_span_and_projective_evaluation → ideal_class_condition
  matrix_submodule_implication : lattice_span_and_projective_evaluation → ideal_class_condition_4
  complex_matrix_of_submodule_data : lattice_span_and_projective_evaluation → ideal_class_condition → ideal_class_condition_4 → paired_label_condition_sub
  complex_subfield : polarized_period_relations
  number_field_intermediate_field : ideal_norm_condition_3
  compare : lattice_span_and_projective_evaluation → operator_matrix_transport_and_adjoint
  number_field_matrix_of_submodule : ideal_class_condition_4 → ideal_norm_condition_3 → operator_matrix_transport_and_adjoint → dedekind_integrality_condition_17
  theta_bound_sq : ideal_class_condition → ideal_class_condition_4 → polarized_period_relations → dedekind_integrality_condition_17 → number_field_ideal_condition_15
  matrix_finset_property : exists_split_polarized_torus_embedding
  rational_matrix_of_complex : ideal_class_condition → ideal_class_condition_4 → paired_label_condition_sub → linear_period_action_of_rank_failure
  finite_matrix_family_property_3 : torus_hom_lifting
  log_height_multiples_le_quadratic : quadratic_height_growth
  polynomial_of_number_field_matrix : ideal_class_condition_4 → polarized_period_relations → dedekind_integrality_condition_17 → number_ring_condition_2
  theta_index_difference_of_proportional_summands : sub_mem_of_theta_proportionality
  uniform_prime_ideal_bound_holds : uniform_prime_ideal_bound
  prime_criterion_of_integrality : ideal_class_condition_4 → polarized_period_relations → dedekind_integrality_condition_17 → quadratic_height_growth → number_ring_condition_2 → sub_mem_of_theta_proportionality → uniform_prime_ideal_bound →
    field_bound_of_weighted_order
  dedekind_condition_of_prime : dedekind_integrality_condition_17 → number_field_ideal_condition_15 → linear_period_action_of_rank_failure → torus_hom_lifting → field_bound_of_weighted_order → coordinate_weight_condition
  integer_matrix_submodule : explicit_inequalities_dedekind_condition
  eventually_transfer_to_alg_closed_fields : explicit_inequalities_dedekind_condition → IntegralZeroSetBounds
  inside : explicit_inequalities_dedekind_condition → dedekind_ideal_inequality_condition
  geometric_matrix_result : dedekind_prime_ideal_condition_2
  dedekind_arithmetic_condition_holds_4 : dedekind_arithmetic_condition_71
  geometric_matrix_of_submodule_data : lattice_span_and_projective_evaluation → ideal_class_condition → ideal_class_condition_4 → number_field_ideal_factorization_condition
  lift_of_relations : number_field_ideal_factorization_condition → valuation_lift_with_prescribed_residue
  analytic_differential_of_geometry : number_field_ideal_factorization_condition → is_fractional_ideal
  geometric_matrix_property : endomorphism_embedding_condition
  number_field_geometry_property_1 : iterated_derivative_bound_away_from_primes
  siegel_height_transfer_holds : siegel_height_transfer
  exists_limit_log_height_div_sq : dedekind_number_ring_condition
  differential_membership_iff : ideal_class_condition_4 → polarized_period_relations → ideal_norm_condition_3 → operator_matrix_transport_and_adjoint → dedekind_integrality_condition_17 → dedekind_prime_ideal_condition_2 → dedekind_arithmetic_condition_71 → number_field_ideal_factorization_condition →
    valuation_lift_with_prescribed_residue → dedekind_number_ring_condition → AbelianSetting_1.height_representation_and_dense_point_condition
  named : AbelianSetting_1.height_representation_and_dense_point_condition → ideal_norm_condition_3 → dedekind_integrality_condition_17 → number_field_ideal_condition_15 → exists_split_polarized_torus_embedding → uniform_prime_ideal_bound → coordinate_weight_condition →
    IntegralZeroSetBounds → dedekind_ideal_inequality_condition → dedekind_prime_ideal_condition_2 → dedekind_arithmetic_condition_71 → number_field_ideal_factorization_condition → valuation_lift_with_prescribed_residue → is_fractional_ideal → endomorphism_embedding_condition → iterated_derivative_bound_away_from_primes →
    siegel_height_transfer → ExplicitInequalities_1
  sizes : CommonModulusApproximation_1
  monotone : height_and_growth_bounds_mono

theorem ParameterFamilyControl.integer_ring_of_bounds (h : ParameterFamilyControl) : integer_ring_condition :=
  have ex := h.differential_of_matrix_submodule h.prime_ideal_condition_holds_2
  have un := h.matrix_submodule_implication h.prime_ideal_condition_holds_2
  have co := h.compare h.prime_ideal_condition_holds_2
  have exists_uniform_power_eq := h.number_field_matrix_of_submodule un h.number_field_intermediate_field co
  have pa := h.theta_bound_sq ex un h.complex_subfield exists_uniform_power_eq
  have matrix_transform_bound_mono_1 := h.geometric_matrix_of_submodule_data h.prime_ideal_condition_holds_2 ex un
  have wo := h.differential_membership_iff un h.complex_subfield h.number_field_intermediate_field co exists_uniform_power_eq h.geometric_matrix_result h.dedekind_arithmetic_condition_holds_4 matrix_transform_bound_mono_1 (h.lift_of_relations matrix_transform_bound_mono_1) h.exists_limit_log_height_div_sq
  ⟨wo, h.named wo h.number_field_intermediate_field exists_uniform_power_eq pa h.matrix_finset_property h.uniform_prime_ideal_bound_holds
    (h.dedekind_condition_of_prime exists_uniform_power_eq pa (h.rational_matrix_of_complex ex un (h.complex_matrix_of_submodule_data h.prime_ideal_condition_holds_2 ex un)) h.finite_matrix_family_property_3
      (h.prime_criterion_of_integrality un h.complex_subfield exists_uniform_power_eq h.log_height_multiples_le_quadratic (h.polynomial_of_number_field_matrix un h.complex_subfield exists_uniform_power_eq) h.theta_index_difference_of_proportional_summands h.uniform_prime_ideal_bound_holds))
    (h.eventually_transfer_to_alg_closed_fields h.integer_matrix_submodule) (h.inside h.integer_matrix_submodule) h.geometric_matrix_result h.dedekind_arithmetic_condition_holds_4 matrix_transform_bound_mono_1 (h.lift_of_relations matrix_transform_bound_mono_1) (h.analytic_differential_of_geometry matrix_transform_bound_mono_1)
    h.geometric_matrix_property h.number_field_geometry_property_1 h.siegel_height_transfer_holds, h.sizes, h.monotone⟩

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
