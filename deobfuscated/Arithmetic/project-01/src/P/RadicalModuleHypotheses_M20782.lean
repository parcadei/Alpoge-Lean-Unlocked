import P.SublatticeShiftAndTailConditions_M24443
import P.ArithmeticGrowthOfAuxiliaryBounds_M39457

namespace ProjectiveVarieties_1

structure RadicalIdealConditions : Prop where
  radical_ideal_condition : analytic_polynomial_condition_14
  finite_field_condition_1 : polynomial_system_jacobian_and_base_change
  finite_ideal_condition_2 : analytic_section_coordinate_condition
  ideal_matrix_of_smoothness : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws → polynomial_analytic_condition_1
  ideal_field_of_smooth_hypersurface : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws → analytic_polynomial_condition_14 → polynomial_analytic_condition_1 → integral_projective_family_move_1
  finite_ring_of_ideal_matrix : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws → polynomial_system_jacobian_and_base_change → polynomial_analytic_condition_1 → polynomial_bounds_under_linear_change
  cramer : linear_system_solution_quot_size_bound
  exists_nonsingular_derivative_matrix : NormalizedMomentBounds
  prime_ideal_of_moment_bounds : NormalizedMomentBounds → analytic_relation_condition
  radical : analytic_polynomial_condition_14 → polynomial_system_jacobian_and_base_change → analytic_section_coordinate_condition → analytic_relation_condition → analytic_polynomial_condition
  local_ratio_and_ne_zero : analytic_polynomial_condition_14 → polynomial_system_jacobian_and_base_change → analytic_section_coordinate_condition → linear_system_solution_quot_size_bound → NormalizedMomentBounds → projective_polynomial_condition
  finite_field_condition_9 : polynomial_system_jacobian_and_base_change → linear_system_solution_quot_size_bound → analytic_estimate_condition_2
  common_zero_eq_zero : analytic_polynomial_condition_14 → polynomial_system_jacobian_and_base_change → affine_ratio_polynomial_system_condition
  solutions : polynomial_system_jacobian_and_base_change → local_section_polynomial_condition_1
  free : polynomial_system_jacobian_and_base_change → IndependentTriple
  exists_formally_smooth_localization : polynomial_system_jacobian_and_base_change → uniform_extension_property
  ideal_field_condition_1 : analytic_family_hypothesis
  reg : polynomial_system_jacobian_and_base_change → IndependentTriple → uniform_extension_property → analytic_family_hypothesis → EquivariantDomainMap
  finite_field_of_equivariant_map : polynomial_system_jacobian_and_base_change → analytic_polynomial_condition → projective_polynomial_condition → affine_ratio_polynomial_system_condition → local_section_polynomial_condition_1 → EquivariantDomainMap → analytic_polynomial_hypothesis_6
  equivariant_descent : analytic_polynomial_condition_14 → polynomial_system_jacobian_and_base_change → linear_system_solution_quot_size_bound → analytic_polynomial_condition → analytic_estimate_condition_2 → affine_ratio_polynomial_system_condition → local_section_polynomial_condition_1 → EquivariantDomainMap → analytic_polynomial_hypothesis_6 → polynomial_bounds_over_fraction_field
  field_of_equivariant_domain_map : analytic_polynomial_condition_14 → polynomial_system_jacobian_and_base_change → analytic_section_coordinate_condition → analytic_polynomial_condition → local_section_polynomial_condition_1 → EquivariantDomainMap → polynomial_bounds_over_fraction_field → polynomial_family_bounds_over_fraction_field
  finite_submodule_of_smoothness : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws → analytic_polynomial_condition_14 → polynomial_system_jacobian_and_base_change → analytic_section_coordinate_condition → polynomial_analytic_condition_1 → integral_projective_family_move_1 → polynomial_bounds_under_linear_change → analytic_evaluation_property
  finite_field_of_ideal_conditions : analytic_polynomial_condition_14 → polynomial_system_jacobian_and_base_change → linear_system_solution_quot_size_bound → analytic_estimate_condition_2 → finite_witness_for_polynomial_family_bounds
  finite_field_reduction : polynomial_system_jacobian_and_base_change → finite_witness_for_direction_descent
  residue_field_data : analytic_polynomial_condition_14 → polynomial_system_jacobian_and_base_change → local_section_polynomial_condition_1 → EquivariantDomainMap → local_factor_prime_condition
  ideal_submodule_of_field : analytic_polynomial_condition_14 → polynomial_system_jacobian_and_base_change → projective_polynomial_condition → projective_family_bounds_and_ideal_recovery
  exists_chart_for_parameter_fiber : AnalyticLocalSection
  divides : NormalizedMomentBounds → AnalyticLocalSection → polynomial_generation_over_subrings
  finite_indices_of_prime_ideals : polynomial_system_jacobian_and_base_change → analytic_relation_condition → polynomial_generation_over_subrings → analytic_bound_condition → analytic_polynomial_condition_3
  finite_indices_of_integral_polynomials : polynomial_system_jacobian_and_base_change → analytic_polynomial_condition → analytic_polynomial_condition_3 → analytic_evaluation_condition_1

structure RadicalIdealCriteria : Prop where
  subst : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws
  sat : analytic_polynomial_condition_14
  gen : polynomial_system_jacobian_and_base_change
  field : analytic_section_coordinate_condition
  move : polynomial_analytic_condition_1
  ideal_field_of_smooth_hypersurface : integral_projective_family_move_1
  smooth : polynomial_bounds_under_linear_change
  prime_ideal_of_moment_bounds : analytic_relation_condition
  radical : analytic_polynomial_condition
  common_zero_eq_zero : affine_ratio_polynomial_system_condition
  field_of_equivariant_domain_map : polynomial_family_bounds_over_fraction_field
  nice : analytic_evaluation_property
  finite_field_of_ideal_conditions : finite_witness_for_polynomial_family_bounds
  finite_field_reduction : finite_witness_for_direction_descent
  residue_field_data : local_factor_prime_condition
  ideal_submodule_of_field : projective_family_bounds_and_ideal_recovery

structure RadicalModuleHypotheses : Prop extends RadicalIdealCriteria where
  matrix_action_on_polynomial : adjoint_quadratic_local_valuation_hypothesis
  exists_ratio_generators : arithmetic_valuation_hypothesis
  analytic_germ_comparison_1 : matrix_polynomial_derivation_sum_rule

structure DedekindValuationImplications : Prop where
  ring_condition_13 : adjoint_quadratic_local_valuation_hypothesis
  ring_submodule_condition : arithmetic_valuation_hypothesis
  matrix_submodule_condition_7 : matrix_polynomial_derivation_sum_rule
  valuation_integrality_4 : RadicalModuleHypotheses → arithmetic_action_intermediate_valuation
  polynomial_continuity_7 : RadicalModuleHypotheses → chart_polynomial_condition_1
  field_valuation_condition_22 : RadicalModuleHypotheses → iterated_derivative_bound_matrix_action
  field_ring_condition_4 : RadicalModuleHypotheses → cone_transform_of_field_points
  finite_field_condition_2 : RadicalModuleHypotheses → iterated_derivative_bound_matrix_action → cone_transform_of_field_points → number_field_valuation_bound_1
  tangent : RadicalModuleHypotheses → chart_polynomial_condition_1 → Tangent_1
  valuation_of_hypersurface_lift : adjoint_quadratic_local_valuation_hypothesis → SmoothHypersurfaces_1.Lift → intermediate_valuation_condition_1
  polynomial_valuation_condition_7 : adjoint_quadratic_local_valuation_hypothesis → valued_field_extension_condition_3
  base : RadicalModuleHypotheses → SmoothHypersurfaces_1.valuation_comparison_condition_8 → intermediate_valuation_condition_1 → valued_field_extension_condition_3 → Base
  dyadic_power_le_rpow : RadicalModuleHypotheses → arithmetic_action_intermediate_valuation → iterated_derivative_bound_matrix_action → intermediate_valuation_condition_1 → valued_field_extension_condition_3 → SmoothHypersurfaces_1.valuation_subring_finite_subcover → number_field_valuation_bound_3
  analytic_metric_condition : SmoothHypersurfaces_1.RegularDerivation → analytic_curve_with_prescribed_derivation
  coeff_with_one : RadicalModuleHypotheses → evaluation_derivative_linear_combination
  norm_sub_le_of_small_ball : SmoothHypersurfaces_1.centralizes_rational_vector.analytic_differentiability_condition → bilinear_growth_of_intertwiner_bounds
  positive : SmoothHypersurfaces_1.vector_family_size_laws_and_bound → evaluation_derivative_linear_combination → point_family_bound
  ring_condition_of_analytic : RadicalModuleHypotheses → analytic_curve_with_prescribed_derivation → evaluation_derivative_linear_combination → bounded_degree_map_invariant_under_gl
  matrix_condition_of_independence : RadicalModuleHypotheses → SmoothHypersurfaces_1.vector_family_size_laws_and_bound → analytic_curve_with_prescribed_derivation → evaluation_derivative_linear_combination → valuation_growth_condition_10
  log_two_mul_prod_max_inv_rpow : SmoothHypersurfaces_1.RegularDerivation → evaluation_derivative_linear_combination → bilinear_growth_of_intertwiner_bounds → log_derivative_valuation_condition
  dedekind_ideal_condition_holds_4 : RadicalModuleHypotheses → SmoothHypersurfaces_1.vector_family_size_laws_and_bound → log_derivative_valuation_condition → dedekind_ideal_condition_13
  core : RadicalModuleHypotheses → arithmetic_action_intermediate_valuation → SmoothHypersurfaces_1.valuation_comparison_condition_8 → SmoothHypersurfaces_1.UniformTestBounds → point_family_bound → bounded_degree_map_invariant_under_gl → valuation_growth_condition_10 → dedekind_ideal_condition_13 → SmoothHypersurfaces_1.finite_log_jacobian_valuation_cover →
    translated_threshold_valuation_condition → Core
  valuation_matrix_of_core : RadicalModuleHypotheses → arithmetic_action_intermediate_valuation → SmoothHypersurfaces_1.valuation_comparison_condition_8 → Core → matrix_action_coefficient_derivation_formula
  valuation_condition_of_geometric_reduction : RadicalModuleHypotheses → SmoothHypersurfaces_1.valuation_comparison_condition_8 → valued_field_extension_condition_3 → Base → SmoothHypersurfaces_1.exists_frame_with_integral_products → SmoothHypersurfaces_1.log_deriv_linear_combination → matrix_action_coefficient_derivation_formula → number_field_valuation_bound_3 → PointSubgroupData
  specialise_1 : adjoint_quadratic_local_valuation_hypothesis → SmoothHypersurfaces_1.IntegralZeroSetBounds → SmoothHypersurfaces_1.polynomial_size_dedekind_prime_condition → SmoothHypersurfaces_1.specialized_root_polynomial_size_bound → local_dedekind_condition
  exists_finite_prime_witnesses : uniform_bound_of_local_polynomial_conditions
  exists_iterate_stable_prime_subset : RadicalModuleHypotheses → arithmetic_action_intermediate_valuation → PointSubgroupData → SmoothHypersurfaces_1.log_height_ratio_bound_by_discriminant → SmoothHypersurfaces_1.polynomial_size_dedekind_prime_condition → local_dedekind_condition → uniform_bound_of_local_polynomial_conditions → TranslatedThresholdFamily
  coordinate_ring_quotient_mk : RadicalModuleHypotheses → number_field_valuation_bound_1 → cone_transform_of_field_points → Tangent_1 → analytic_curve_with_prescribed_derivation → evaluation_derivative_linear_combination → analytic_evaluation_condition_1 → chart_compatibility_of_local_smoothness

structure RadicalDerivationHypotheses : Prop where
  matrix_linear_independence_4 : nonzero_val_witness_condition
  ideal_condition_5 : RadicalIdealCriteria → local_ideal_condition_of_flat_projective_family
  finite_ring_condition : RadicalIdealCriteria → local_ideal_condition_of_polynomial_directions
  derive : ideal_bound_condition_2
  aeval_aeval_eq_zero_or_pow_mul_unit : RadicalIdealCriteria → binary_polynomial_value_condition_1
  constant : RadicalIdealCriteria → number_field_ideal_hypothesis_2
  ratio : RadicalIdealCriteria → nonzero_val_witness_condition → number_field_ideal_hypothesis_2 → characteristic_radius_condition
  ideal_valuation_condition_2 : nonzero_val_witness_condition → integral_tangent_generators_exist
  ideal_valuation_of_independence : RadicalIdealCriteria → nonzero_val_witness_condition → ideal_bound_condition_2 → binary_polynomial_value_condition_1 → integral_tangent_generators_exist → valuation_bound_and_det_unit_condition
  sep : RadicalIdealCriteria → nonzero_val_witness_condition → local_ideal_condition_of_flat_projective_family → characteristic_radius_condition → valuation_bound_and_det_unit_condition → FilteredValuationUnit
  closure : analytic_section_coordinate_condition → field_extension_type
  field_valuation_condition : RadicalModuleHypotheses → local_ideal_condition_of_flat_projective_family → field_extension_type → bounded_sum_intermediate_field_condition
  integral_valuation_condition_7 : RadicalModuleHypotheses → FilteredValuationUnit → field_extension_type → bounded_sum_intermediate_field_condition → bounded_sum_dedekind_extension_condition
  special_linear_element_1 : adjoint_quadratic_local_valuation_hypothesis → nilpotent_eq_zero_of_transform_eq_zero
  witt_transform_of_linear_independent : adjoint_quadratic_local_valuation_hypothesis → dedekind_domain_field_condition_2
  exists_semisimple_nilpotent_decomposition : adjoint_quadratic_local_valuation_hypothesis → matrix_annihilator_diagonal_nilpotent_split
  trace_span_of_paired_scalars : RadicalModuleHypotheses → bounded_sum_intermediate_field_condition → bounded_sum_dedekind_extension_condition → nilpotent_eq_zero_of_transform_eq_zero → dedekind_domain_field_condition_2 → matrix_annihilator_diagonal_nilpotent_split → Stab
  submodule_valuation_of_radical : RadicalModuleHypotheses → chart_polynomial_condition_1 → mem_span_iff_map_mem_and_homogeneous
  field_valuation_condition_17 : RadicalModuleHypotheses → Stab → mem_span_iff_map_mem_and_homogeneous → uniform_iterated_derivative_bound
  integral_ideal_condition_8 : RadicalModuleHypotheses → Stab → projective_ideal_eq_bot_or_cone_presentation
  arithmetic_field_condition : adjoint_quadratic_local_valuation_hypothesis → SmoothHypersurfaces_1.valuation_comparison_condition_8 → SmoothHypersurfaces_1.specialized_root_polynomial_size_bound → uniform_bound_of_local_polynomial_conditions → matrix_entry_size_of_polynomial_action
  inertia_action_of_finite_order : RadicalModuleHypotheses → SmoothHypersurfaces_1.polynomial_size_local_condition → cone_transform_of_field_points → local_ideal_condition_of_polynomial_directions → uniform_bound_of_local_polynomial_conditions → SublatticeShiftAndTailConditions
  radial_contraction_of_theta_locus : adjoint_quadratic_local_valuation_hypothesis → SmoothHypersurfaces_1.polynomial_size_local_condition → SearchEncodingBounds
  bounded_representation_of_valuation_tests : RadicalModuleHypotheses → SmoothHypersurfaces_1.polynomial_size_local_condition → SmoothHypersurfaces_1.polynomial_size_dedekind_prime_condition → SmoothHypersurfaces_1.polynomial_relation_condition_1 → SmoothHypersurfaces_1.dedekind_factorization_property → number_field_valuation_bound_1 → bounded_sum_intermediate_field_condition → bounded_sum_dedekind_extension_condition → uniform_iterated_derivative_bound →
    matrix_entry_size_of_polynomial_action → SublatticeShiftAndTailConditions → SearchEncodingBounds → ∀ a b, 0 < a → polynomial_bound_of_iterated_derivative_bounds a b → ideal_parameter_bound a b
  global : RadicalModuleHypotheses → SmoothHypersurfaces_1.polynomial_size_local_condition → SmoothHypersurfaces_1.polynomial_size_dedekind_prime_condition → SmoothHypersurfaces_1.PoleBoundData → number_field_valuation_bound_1 → bounded_sum_intermediate_field_condition → bounded_sum_dedekind_extension_condition → SublatticeShiftAndTailConditions → SearchEncodingBounds → absolute_value_sum_dedekind_condition
  OverField_1 : RadicalModuleHypotheses → SmoothHypersurfaces_1.polynomial_size_dedekind_prime_condition → number_field_valuation_bound_1 → projective_ideal_eq_bot_or_cone_presentation → absolute_value_sum_dedekind_condition → ∀ a b, 0 < a → ideal_parameter_bound a b → Szpiro_1 a b
  quantitative_smooth_hypersurfaces : ∀ a b, Szpiro_1 a b → shafarevich_finiteness_3 a b

theorem radical_criteria_of_valuation_implications (f : SmoothHypersurfaces_1.DedekindValuationImplications) (l : RadicalIdealConditions) : RadicalIdealCriteria :=
  have exists_subst_hom_preserving_constant := f.multivariate_polynomial_condition_12
  have mv := l.ideal_matrix_of_smoothness exists_subst_hom_preserving_constant
  have com_124 := l.ideal_field_of_smooth_hypersurface exists_subst_hom_preserving_constant l.radical_ideal_condition mv
  have cont_diff_at_smul_fderiv_apply := l.finite_ring_of_ideal_matrix exists_subst_hom_preserving_constant l.finite_field_condition_1 mv
  have lp := l.prime_ideal_of_moment_bounds l.exists_nonsingular_derivative_matrix
  have bounded_relation_complexity_of_section_coordinate := l.radical l.radical_ideal_condition l.finite_field_condition_1 l.finite_ideal_condition_2 lp
  have ge := l.local_ratio_and_ne_zero l.radical_ideal_condition l.finite_field_condition_1 l.finite_ideal_condition_2 l.cramer l.exists_nonsingular_derivative_matrix
  have ci := l.finite_field_condition_9 l.finite_field_condition_1 l.cramer
  have nz := l.common_zero_eq_zero l.radical_ideal_condition l.finite_field_condition_1
  have subgroup_image_eq_orbit := l.solutions l.finite_field_condition_1
  have weierstrass_invariants_and_torsion_mem := l.reg l.finite_field_condition_1 (l.free l.finite_field_condition_1) (l.exists_formally_smooth_localization l.finite_field_condition_1) l.ideal_field_condition_1
  have invariant_eq_prod_one_sub_sq := l.equivariant_descent l.radical_ideal_condition l.finite_field_condition_1 l.cramer bounded_relation_complexity_of_section_coordinate ci nz subgroup_image_eq_orbit weierstrass_invariants_and_torsion_mem (l.finite_field_of_equivariant_map l.finite_field_condition_1 bounded_relation_complexity_of_section_coordinate ge nz subgroup_image_eq_orbit weierstrass_invariants_and_torsion_mem)
  ⟨exists_subst_hom_preserving_constant, l.radical_ideal_condition, l.finite_field_condition_1, l.finite_ideal_condition_2, mv, com_124, cont_diff_at_smul_fderiv_apply, lp, bounded_relation_complexity_of_section_coordinate, nz,
    l.field_of_equivariant_domain_map l.radical_ideal_condition l.finite_field_condition_1 l.finite_ideal_condition_2 bounded_relation_complexity_of_section_coordinate subgroup_image_eq_orbit weierstrass_invariants_and_torsion_mem invariant_eq_prod_one_sub_sq,
    l.finite_submodule_of_smoothness exists_subst_hom_preserving_constant l.radical_ideal_condition l.finite_field_condition_1 l.finite_ideal_condition_2 mv com_124 cont_diff_at_smul_fderiv_apply, l.finite_field_of_ideal_conditions l.radical_ideal_condition l.finite_field_condition_1 l.cramer ci,
    l.finite_field_reduction l.finite_field_condition_1, l.residue_field_data l.radical_ideal_condition l.finite_field_condition_1 subgroup_image_eq_orbit weierstrass_invariants_and_torsion_mem, l.ideal_submodule_of_field l.radical_ideal_condition l.finite_field_condition_1 ge⟩

theorem radical_module_of_ideal_and_valuation_conditions (f : SmoothHypersurfaces_1.DedekindValuationImplications) (l : RadicalIdealConditions) (m : DedekindValuationImplications) : RadicalModuleHypotheses :=
  ⟨radical_criteria_of_valuation_implications f l, m.ring_condition_13, m.ring_submodule_condition, m.matrix_submodule_condition_7⟩

theorem point_subgroup_of_valuation_conditions (f : SmoothHypersurfaces_1.DedekindValuationImplications) (x : SmoothHypersurfaces_1.ValuationExtensionAxioms) (padic_series_coeff : SmoothHypersurfaces_1.centralizes_rational_vector.analytic_differentiability_condition) (ope_100 : translated_threshold_valuation_condition) (l : RadicalIdealConditions)
    (m : DedekindValuationImplications) : PointSubgroupData :=
  have k := radical_module_of_ideal_and_valuation_conditions f l m
  have el := m.valuation_integrality_4 k
  have definable_of_prime_presentations := m.coeff_with_one k
  have matrix_transform_bound_mono_1 := m.valuation_of_hypersurface_lift k.matrix_action_on_polynomial f.lift
  have sl := m.polynomial_valuation_condition_7 k.matrix_action_on_polynomial
  have co := m.core k el f.smooth_hypersurface_condition_1 f.der_100 (m.positive f.matrix_independence definable_of_prime_presentations) (m.ring_condition_of_analytic k (m.analytic_metric_condition f.flow) definable_of_prime_presentations)
    (m.matrix_condition_of_independence k f.matrix_independence (m.analytic_metric_condition f.flow) definable_of_prime_presentations) (m.dedekind_ideal_condition_holds_4 k f.matrix_independence (m.log_two_mul_prod_max_inv_rpow f.flow definable_of_prime_presentations (m.norm_sub_le_of_small_ball padic_series_coeff)))
    x.chart_submodule_1 ope_100
  m.valuation_condition_of_geometric_reduction k f.smooth_hypersurface_condition_1 sl (m.base k f.smooth_hypersurface_condition_1 matrix_transform_bound_mono_1 sl) (f.hypersurface_valuation_condition_1 (f.desc f.smooth_hypersurface_condition_1)) x.hypersurface_valuation_condition_2
    (m.valuation_matrix_of_core k el f.smooth_hypersurface_condition_1 co) (m.dyadic_power_le_rpow k el (m.field_valuation_condition_22 k) matrix_transform_bound_mono_1 sl x.hypersurface_valuation_condition_4)

theorem analytic_polynomial_compatibility (f : SmoothHypersurfaces_1.DedekindValuationImplications) (x : SmoothHypersurfaces_1.ValuationExtensionAxioms) (padic_series_coeff : SmoothHypersurfaces_1.centralizes_rational_vector.analytic_differentiability_condition) (ope_100 : translated_threshold_valuation_condition) (l : RadicalIdealConditions)
    (m : DedekindValuationImplications) : TranslatedThresholdFamily :=
  have k := radical_module_of_ideal_and_valuation_conditions f l m
  m.exists_iterate_stable_prime_subset k (m.valuation_integrality_4 k) (point_subgroup_of_valuation_conditions f x padic_series_coeff ope_100 l m) x.number_field_valuation_condition_18 f.logarithmic_height_condition_8
    (m.specialise_1 k.matrix_action_on_polynomial f.eventually_transfer_to_alg_closed_fields f.logarithmic_height_condition_8 f.sizeRoot_1) m.exists_finite_prime_witnesses

theorem analytic_differential_of_ideal_conditions (f : SmoothHypersurfaces_1.DedekindValuationImplications) (mul_idempotent_both : analytic_bound_condition) (l : RadicalIdealConditions) (m : DedekindValuationImplications) : chart_compatibility_of_local_smoothness :=
  have k := radical_module_of_ideal_and_valuation_conditions f l m
  m.coordinate_ring_quotient_mk k (m.finite_field_condition_2 k (m.field_valuation_condition_22 k) (m.field_ring_condition_4 k)) (m.field_ring_condition_4 k) (m.tangent k (m.polynomial_continuity_7 k)) (m.analytic_metric_condition f.flow)
    (m.coeff_with_one k) (l.finite_indices_of_integral_polynomials k.gen k.radical (l.finite_indices_of_prime_ideals k.gen k.prime_ideal_of_moment_bounds (l.divides l.exists_nonsingular_derivative_matrix l.exists_chart_for_parameter_fiber) mul_idempotent_both))

theorem valuation_bound_of_translated_thresholds {a b : ℕ} (hm : rational_matrix_bound a b) (cl : chart_compatibility_of_local_smoothness) (ge : TranslatedThresholdFamily) : polynomial_bound_of_iterated_derivative_bounds a b := by
  intro s N n d r
  obtain ⟨c, θ, mul_idempotent_both, tor⟩ := hm N n d (PairedCoordinateIndices s N d)
  obtain ⟨𝒞, h⟩ := cl s N n d a b θ tor
  obtain ⟨c', hc⟩ := ge s N n d a b c θ 𝒞 mul_idempotent_both r
  exact ⟨c', fun K _ _ hr M F h0 hF => hc K hr M F h0 ((h K F).2 hF)⟩

theorem arithmetic_growth_of_auxiliary_bounds {a b : ℕ} (ha : 0 < a) (ge : polynomial_bound_of_iterated_derivative_bounds a b) (f : SmoothHypersurfaces_1.DedekindValuationImplications) (l : RadicalIdealConditions) (m : DedekindValuationImplications) (t : RadicalDerivationHypotheses) :
    shafarevich_finiteness_3 a b ∧ Szpiro_1 a b :=
  have k := radical_module_of_ideal_and_valuation_conditions f l m
  have mem_level_three_of_related := k.toRadicalIdealCriteria
  have admissible_polynomial_family_estimate := m.finite_field_condition_2 k (m.field_valuation_condition_22 k) (m.field_ring_condition_4 k)
  have mm := t.ideal_condition_5 mem_level_three_of_related
  have cl := t.closure k.field
  have fl := t.field_valuation_condition k mm cl
  have sf := t.integral_valuation_condition_7 k (t.sep mem_level_three_of_related t.matrix_linear_independence_4 mm (t.ratio mem_level_three_of_related t.matrix_linear_independence_4 (t.constant mem_level_three_of_related))
    (t.ideal_valuation_of_independence mem_level_three_of_related t.matrix_linear_independence_4 t.derive (t.aeval_aeval_eq_zero_or_pow_mul_unit mem_level_three_of_related) (t.ideal_valuation_condition_2 t.matrix_linear_independence_4))) cl fl
  have st := t.trace_span_of_paired_scalars k fl sf (t.special_linear_element_1 k.matrix_action_on_polynomial) (t.witt_transform_of_linear_independent k.matrix_action_on_polynomial) (t.exists_semisimple_nilpotent_decomposition k.matrix_action_on_polynomial)
  have ta := t.inertia_action_of_finite_order k f.height_one_condition_4 (m.field_ring_condition_4 k) (t.finite_ring_condition mem_level_three_of_related) m.exists_finite_prime_witnesses
  have sz := t.radial_contraction_of_theta_locus k.matrix_action_on_polynomial f.height_one_condition_4
  have map_tensor_action_1 := t.bounded_representation_of_valuation_tests k f.height_one_condition_4 f.logarithmic_height_condition_8
    (f.exists_supported_symplectic_reduction f.height_one_condition_4 (f.dualBasis f.reduced) (f.traceDual f.height_one_condition_4) f.number_field_condition_36) f.galois_condition_2 admissible_polynomial_family_estimate fl sf
    (t.field_valuation_condition_17 k st (t.submodule_valuation_of_radical k (m.polynomial_continuity_7 k))) (t.arithmetic_field_condition k.matrix_action_on_polynomial f.smooth_hypersurface_condition_1 f.sizeRoot_1 m.exists_finite_prime_witnesses) ta sz a b ha ge
  have h := t.OverField_1 k f.logarithmic_height_condition_8 admissible_polynomial_family_estimate (t.integral_ideal_condition_8 k st) (t.global k f.height_one_condition_4 f.logarithmic_height_condition_8 f.glue admissible_polynomial_family_estimate fl sf ta sz) a b ha map_tensor_action_1
  ⟨t.quantitative_smooth_hypersurfaces a b h, h⟩

theorem shafarevich_finiteness_of_radical_derivation {a b : ℕ} (ha : 0 < a) (hm : rational_matrix_bound a b) (f : SmoothHypersurfaces_1.DedekindValuationImplications) (x : SmoothHypersurfaces_1.ValuationExtensionAxioms) (padic_series_coeff : SmoothHypersurfaces_1.centralizes_rational_vector.analytic_differentiability_condition)
    (ope_100 : translated_threshold_valuation_condition) (mul_idempotent_both : analytic_bound_condition) (l : RadicalIdealConditions) (m : DedekindValuationImplications) (t : RadicalDerivationHypotheses) :
    shafarevich_finiteness_3 a b ∧ Szpiro_1 a b :=
  arithmetic_growth_of_auxiliary_bounds ha (valuation_bound_of_translated_thresholds hm (analytic_differential_of_ideal_conditions f mul_idempotent_both l m) (analytic_polynomial_compatibility f x padic_series_coeff ope_100 l m)) f l m t

end ProjectiveVarieties_1
