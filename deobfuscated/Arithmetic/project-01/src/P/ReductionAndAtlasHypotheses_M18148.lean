import P.RadicalModuleHypotheses_M20782
import P.DifferentiablePointGerm_M64778
import P.SquareCornerBounds_M83745

namespace ProjectiveVarieties_1

structure ReductionAndAtlasHypotheses : Prop extends RadicalModuleHypotheses where
  cramer : linear_system_solution_quot_size_bound
  exists_nonsingular_derivative_matrix : NormalizedMomentBounds
  local_ratio_and_ne_zero : projective_polynomial_condition
  finite_field_condition_9 : analytic_estimate_condition_2
  solutions : local_section_polynomial_condition_1
  reg : EquivariantDomainMap
  valuation_integrality_4 : arithmetic_action_intermediate_valuation
  polynomial_continuity_7 : chart_polynomial_condition_1
  field_valuation_condition_22 : iterated_derivative_bound_matrix_action
  field_ring_condition_4 : cone_transform_of_field_points
  finite_field_condition_2 : number_field_valuation_bound_1
  tangent : Tangent_1
  polynomial_valuation_condition_7 : valued_field_extension_condition_3
  base : Base
  dyadic_power_le_rpow : number_field_valuation_bound_3
  analytic_metric_condition : analytic_curve_with_prescribed_derivation
  coeff_with_one : evaluation_derivative_linear_combination
  norm_sub_le_of_small_ball : bilinear_growth_of_intertwiner_bounds
  specialise_1 : local_dedekind_condition
  exists_finite_prime_witnesses : uniform_bound_of_local_polynomial_conditions
  matrix_linear_independence_4 : nonzero_val_witness_condition
  ideal_condition_5 : local_ideal_condition_of_flat_projective_family
  finite_ring_condition : local_ideal_condition_of_polynomial_directions
  derive : ideal_bound_condition_2
  ratio : characteristic_radius_condition
  ideal_valuation_condition_2 : integral_tangent_generators_exist
  closure : field_extension_type
  field_valuation_condition : bounded_sum_intermediate_field_condition
  integral_valuation_condition_7 : bounded_sum_dedekind_extension_condition
  field_valuation_condition_17 : uniform_iterated_derivative_bound
  integral_ideal_condition_8 : projective_ideal_eq_bot_or_cone_presentation
  arithmetic_field_condition : matrix_entry_size_of_polynomial_action
  inertia_action_of_finite_order : SublatticeShiftAndTailConditions
  radial_contraction_of_theta_locus : SearchEncodingBounds
  global : absolute_value_sum_dedekind_condition
  finite_valuation_condition_15 : translated_threshold_valuation_condition
  smooth_hypersurface_condition_1 : SmoothHypersurfaces_1.valuation_comparison_condition_8
  der_100 : SmoothHypersurfaces_1.UniformTestBounds
  flow : SmoothHypersurfaces_1.RegularDerivation
  matrix_independence : SmoothHypersurfaces_1.vector_family_size_laws_and_bound
  hypersurface_valuation_condition_4 : SmoothHypersurfaces_1.valuation_subring_finite_subcover
  hypersurface_valuation_condition_2 : SmoothHypersurfaces_1.log_deriv_linear_combination
  chart_submodule_1 : SmoothHypersurfaces_1.finite_log_jacobian_valuation_cover
  eventually_transfer_to_alg_closed_fields : SmoothHypersurfaces_1.IntegralZeroSetBounds
  height_one_condition_4 : SmoothHypersurfaces_1.polynomial_size_local_condition
  logarithmic_height_condition_8 : SmoothHypersurfaces_1.polynomial_size_dedekind_prime_condition
  sizeRoot_1 : SmoothHypersurfaces_1.specialized_root_polynomial_size_bound
  dualBasis : SmoothHypersurfaces_1.adapted_derivation_basis
  exists_supported_symplectic_reduction : SmoothHypersurfaces_1.polynomial_relation_condition_1
  galois_condition_2 : SmoothHypersurfaces_1.dedekind_factorization_property

structure UniformDehomogenizationBounds : Prop where
  exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1
  dvd_of_locally_bounded_ratio : UniformBounds_1.valuation_comparison_principle_1
  dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion
  finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws
  rel : UniformBounds_1.siegel_family_number_field_valuation_condition
  exi_138 : UniformBounds_1.eventual_linear_change_height_criterion
  exists_ring_model_of_product_independence : UniformBounds_1.prime_arithmetic_condition
  pow : UniformBounds_1.differential_span_height_comparison
  algebraic_descent_of_valuation_tests : UniformBounds_1.valuation_extension_hypothesis_7
  associated_valuation : UniformBounds_1.prime_power_valuation_comparison
  exists_integral_commutator_expansion : UniformBounds_1.minor_function_space

structure LevelDisplacementHypotheses : Prop where
  rings : ReductionAndAtlasHypotheses → ValuationRingParametrization
  integral_of_reduction : ReductionAndAtlasHypotheses → integrally_closed_of_smooth_domain
  mem_range_of_mem_all_dvr : ReductionAndAtlasHypotheses → mem_base_ring_of_valuation_tests
  finite_field_of_reduction : ReductionAndAtlasHypotheses → valuation_absolute_value_condition_2
  ring_condition_of_reduction : ReductionAndAtlasHypotheses → absolute_valuation_condition
  frobenius_lift_approximation : ReductionAndAtlasHypotheses → witt_growth_condition
  witt_coordinate_lift_with_extra_var : ReductionAndAtlasHypotheses → recursive_weight_jacobian_identity
  finite_ring_of_reduction : ReductionAndAtlasHypotheses → exists_unit_derivation_minor_1
  patches : ReductionAndAtlasHypotheses → integrally_closed_of_smooth_domain → absolute_valuation_condition → recursive_weight_jacobian_identity → exists_unit_derivation_minor_1 → valuation_compatibility_9 → exists_filtered_coordinate_model
  abs_val_of_reduction : ReductionAndAtlasHypotheses → witt_growth_condition → bounded_homogeneous_model_criterion
  valuation_of_reduction : ReductionAndAtlasHypotheses → witt_growth_condition → polynomial_coordinate_model_criterion
  abs_val_valuation_of_reduction : ReductionAndAtlasHypotheses → witt_growth_condition → coordinate_model_compatibility_criterion
  exists_finsupp_finite_place_exponents : ReductionAndAtlasHypotheses → MarkedSubalgebraFamily
  exists_injective_partition_area_formula : ReductionAndAtlasHypotheses → rank_one_valuation_condition
  null : ReductionAndAtlasHypotheses → operator_compatibility
  polynomial_of_marked_subalgebras : ReductionAndAtlasHypotheses → MarkedSubalgebraFamily → quotient_jacobian_det_identity
  intermediate_field_of_compatibility : ReductionAndAtlasHypotheses → rank_one_valuation_condition → operator_compatibility → quotient_jacobian_det_identity → abs_valuation_compatibility_1
  abs_val_of_intermediate_field : ReductionAndAtlasHypotheses → witt_growth_condition → abs_valuation_compatibility_1 → indexed_coordinate_model_criterion
  irred : ReductionAndAtlasHypotheses → UniformDehomogenizationBounds → Irred_1
  polynomial_valuation_condition_holds_4 : ReductionAndAtlasHypotheses → UniformDehomogenizationBounds → exists_unit_derivation_minor_1 → specialized_root_with_unit_values
  intermediate_valuation_of_integral_data : ReductionAndAtlasHypotheses → UniformDehomogenizationBounds → geometric_reduction_of_integral_family
  polynomial_valuation_condition_63 : ReductionAndAtlasHypotheses → UniformDehomogenizationBounds → recursive_weight_jacobian_identity → exists_unit_derivation_minor_1 → etale_solutions_and_general_type
  projective_module_condition : ReductionAndAtlasHypotheses → UniformDehomogenizationBounds → valuation_extension_condition_214
  projective_integrality : ReductionAndAtlasHypotheses → UniformDehomogenizationBounds → valuation_extension_condition_214 → valuation_extension_condition_34
  integral_of_derivation_valuation_bounds : ReductionAndAtlasHypotheses → UniformDehomogenizationBounds → mem_base_ring_of_valuation_tests → valuation_extension_condition_214 → valuation_extension_condition_34 → DifferentiablePointGerm
  integral : ReductionAndAtlasHypotheses → UniformDehomogenizationBounds → recursive_weight_jacobian_identity → exists_unit_derivation_minor_1 → DifferentiablePointGerm → Integral
  intermediate_valuation_of_integrality : ReductionAndAtlasHypotheses → UniformDehomogenizationBounds → integrally_closed_of_smooth_domain → valuation_absolute_value_condition_2 → Integral → homogeneous_representation_of_paired_bounds
  eq_of_coefficient_map_eq : ReductionAndAtlasHypotheses → UniformDehomogenizationBounds → recursive_weight_jacobian_identity → etale_solutions_and_general_type → homogeneous_representation_of_paired_bounds → rational_exponent_condition
  curve_field_twist_criterion : ReductionAndAtlasHypotheses → UniformDehomogenizationBounds → SemilinearNormComparison
  field_algebra_of_integral_data : ReductionAndAtlasHypotheses → UniformDehomogenizationBounds → intermediate_field_valuation_condition_3
  polynomial_algebra_1 : ReductionAndAtlasHypotheses → UniformDehomogenizationBounds → rational_exponent_condition → SemilinearNormComparison → intermediate_field_valuation_condition_3 → valuation_transfer_condition_1
  bound_in_genus : ReductionAndAtlasHypotheses → UniformDehomogenizationBounds → valuative_descent_condition_1
  product : ReductionAndAtlasHypotheses → UniformDehomogenizationBounds → valuative_descent_condition_1 → intermediate_field_valuation_comparison_1
  root : ReductionAndAtlasHypotheses → UniformDehomogenizationBounds → LocalPeriodChart
  local_exponent_sum_sub_correction : ReductionAndAtlasHypotheses → UniformDehomogenizationBounds → Irred_1 → specialized_root_with_unit_values → geometric_reduction_of_integral_family → etale_solutions_and_general_type → Integral → valuation_transfer_condition_1 → intermediate_field_valuation_comparison_1 → LocalPeriodChart → rational_matrix_bound_3
  finset_of_reduction : ReductionAndAtlasHypotheses → chart_number_field_extension_condition
  polynomial_property_of_reduction : ReductionAndAtlasHypotheses → evaluation_chart_frequent_nonvanishing → extend_family_off_zero_locus
  valuation_of_reduction_atlas : ReductionAndAtlasHypotheses → evaluation_chart_frequent_nonvanishing
  subset_chains : ReductionAndAtlasHypotheses → separated_basis_arithmetic_scheme_condition
  finite_indices_of_geometry : ReductionAndAtlasHypotheses → chart_number_field_extension_condition → extend_family_off_zero_locus → separated_basis_arithmetic_scheme_condition → valuation_integrality_condition_7
  matrix_condition_of_geometry : ReductionAndAtlasHypotheses → separated_basis_arithmetic_scheme_condition → valuation_field_condition_6
  connected : ReductionAndAtlasHypotheses → presentation_parameter_condition
  bounded : ReductionAndAtlasHypotheses → chart_number_field_extension_condition → extend_family_off_zero_locus → separated_basis_arithmetic_scheme_condition → presentation_parameter_condition → intermediate_valuation_condition_5 → Bounded_1
  locally_constant_of_closed_fibers : ReductionAndAtlasHypotheses → chart_number_field_extension_condition → evaluation_chart_frequent_nonvanishing → valuation_extension_hypothesis_25 → constant_of_chart_locally_constant
  line : ReductionAndAtlasHypotheses → chart_number_field_extension_condition → extend_family_off_zero_locus → evaluation_chart_frequent_nonvanishing → separated_basis_arithmetic_scheme_condition → valuation_extension_hypothesis_25 → discriminant_error_bound
  finite_ring_of_geometry : ReductionAndAtlasHypotheses → separated_basis_arithmetic_scheme_condition → bounded_valuation_extension_condition
  matrix_condition_of_polynomial_data : ReductionAndAtlasHypotheses → chart_number_field_extension_condition → extend_family_off_zero_locus → separated_basis_arithmetic_scheme_condition → ScaledIntegralLift
  base_property_1 : ReductionAndAtlasHypotheses → valuation_integrality_condition_7 → unit_ball_integral_sum_bound
  finite_matrix_of_reduction : ReductionAndAtlasHypotheses → intermediate_valuation_compatibility_1
  finite_algebra_of_bounded_reduction : ReductionAndAtlasHypotheses → arithmetic_valuation_hypothesis_3 → rational_matrix_bound_3 → ValuationRingParametrization → exists_filtered_coordinate_model → bounded_homogeneous_model_criterion → polynomial_coordinate_model_criterion → coordinate_model_compatibility_criterion → indexed_coordinate_model_criterion → extend_family_off_zero_locus → valuation_integrality_condition_7 → Bounded_1 → valued_tower_condition_1
  valuation_of_discriminant_bound : ReductionAndAtlasHypotheses → ValuationRingParametrization → separated_basis_arithmetic_scheme_condition → constant_of_chart_locally_constant → discriminant_error_bound → bounded_valuation_extension_condition → intermediate_valuation_compatibility_1 → subalgebra_derivation_criterion
  complexify_polynomial : ReductionAndAtlasHypotheses → valuation_mem_of_independent_linear_combination
  valuation_condition_of_matrix_1 : ReductionAndAtlasHypotheses → valuation_mem_of_independent_linear_combination → intermediate_valuation_compatibility_1 → subalgebra_derivation_criterion → valuation_restriction_condition_7
  reduction_of_even_theta_relations : ReductionAndAtlasHypotheses → log_derivative_unit_det_criterion → valued_tower_condition_1 → valuation_field_condition_6 → ScaledIntegralLift → unit_ball_integral_sum_bound → valuation_restriction_condition_7 → valuation_lift_condition
  matrix_valuation_of_reduction : ReductionAndAtlasHypotheses → valuation_lift_condition → valuation_compatibility_condition
  valuation_field_of_reduction : ReductionAndAtlasHypotheses → valuation_extension_condition_100
  intermediate_valuation_of_matrix : ReductionAndAtlasHypotheses → valuation_compatibility_condition → valuation_extension_condition_100 → local_expansion_over_valuation_subrings
  saturation_and_local_expansion_control : ReductionAndAtlasHypotheses → local_expansion_over_valuation_subrings → intermediate_field_valuation_condition_64
  abs_val_finset_of_dedekind_field : ReductionAndAtlasHypotheses → MarkedSubalgebraFamily → polynomial_transfer_valuation_bounds
  present : ReductionAndAtlasHypotheses → absolute_height_condition_26
  number_field_valuation_of_intermediate : ReductionAndAtlasHypotheses → local_expansion_over_valuation_subrings → evaluated_ratio_log_height_bound → matrix_height_of_derivative_bounds
  field_valuation_of_reduction : ReductionAndAtlasHypotheses → number_field_absolute_value_condition_63
  valued_extension_condition_holds_2 : ReductionAndAtlasHypotheses → number_field_absolute_value_condition_38
  number_field_valuation_of_reduction : ReductionAndAtlasHypotheses → infinite_absolute_value_condition
  local_derivation_defect : ReductionAndAtlasHypotheses → number_field_absolute_value_condition_63 → number_field_absolute_value_condition_38 → infinite_absolute_value_condition → square_corner_absolute_value_condition
  ideal_of_reduction : ReductionAndAtlasHypotheses → bounded_ideal_divisor_and_remainders
  field_of_ideal : ReductionAndAtlasHypotheses → bounded_ideal_divisor_and_remainders → exists_bounded_linear_change
  aux_valuation_of_reduction : ReductionAndAtlasHypotheses → exists_change_with_bounded_coefficients
  reduce : ReductionAndAtlasHypotheses → square_corner_absolute_value_condition → exists_bounded_linear_change → exists_change_with_bounded_coefficients → integer_polynomial_pair_condition
  cartier_image_polynomial : ReductionAndAtlasHypotheses → matrix_height_of_derivative_bounds → integer_polynomial_pair_condition → ∀ a b, 0 < a → 0 < b → ideal_parameter_bound a b

theorem reduction_atlas_of_radical_derivations (f : SmoothHypersurfaces_1.DedekindValuationImplications) (x : SmoothHypersurfaces_1.ValuationExtensionAxioms) (padic_series_coeff : SmoothHypersurfaces_1.centralizes_rational_vector.analytic_differentiability_condition) (ope_100 : translated_threshold_valuation_condition) (l : RadicalIdealConditions) (m : DedekindValuationImplications)
    (t : RadicalDerivationHypotheses) : ReductionAndAtlasHypotheses :=
  have k := radical_module_of_ideal_and_valuation_conditions f l m
  have mem_level_three_of_related := k.toRadicalIdealCriteria
  have gg := m.field_ring_condition_4 k
  have admissible_polynomial_family_estimate := m.finite_field_condition_2 k (m.field_valuation_condition_22 k) gg
  have matrix_transform_bound_mono_1 := m.valuation_of_hypersurface_lift k.matrix_action_on_polynomial f.lift
  have sl := m.polynomial_valuation_condition_7 k.matrix_action_on_polynomial
  have mm := t.ideal_condition_5 mem_level_three_of_related
  have cl := t.closure k.field
  have fl := t.field_valuation_condition k mm cl
  have bounded_relation_complexity_of_section_coordinate := t.ratio mem_level_three_of_related t.matrix_linear_independence_4 (t.constant mem_level_three_of_related)
  have sf := t.integral_valuation_condition_7 k (t.sep mem_level_three_of_related t.matrix_linear_independence_4 mm bounded_relation_complexity_of_section_coordinate
    (t.ideal_valuation_of_independence mem_level_three_of_related t.matrix_linear_independence_4 t.derive (t.aeval_aeval_eq_zero_or_pow_mul_unit mem_level_three_of_related) (t.ideal_valuation_condition_2 t.matrix_linear_independence_4))) cl fl
  have st := t.trace_span_of_paired_scalars k fl sf (t.special_linear_element_1 k.matrix_action_on_polynomial) (t.witt_transform_of_linear_independent k.matrix_action_on_polynomial) (t.exists_semisimple_nilpotent_decomposition k.matrix_action_on_polynomial)
  have ta := t.inertia_action_of_finite_order k f.height_one_condition_4 gg (t.finite_ring_condition mem_level_three_of_related) m.exists_finite_prime_witnesses
  have sz := t.radial_contraction_of_theta_locus k.matrix_action_on_polynomial f.height_one_condition_4
  ⟨k, l.cramer, l.exists_nonsingular_derivative_matrix, l.local_ratio_and_ne_zero k.sat k.gen k.field l.cramer l.exists_nonsingular_derivative_matrix, l.finite_field_condition_9 k.gen l.cramer, l.solutions k.gen,
    l.reg k.gen (l.free k.gen) (l.exists_formally_smooth_localization k.gen) l.ideal_field_condition_1, m.valuation_integrality_4 k, m.polynomial_continuity_7 k, m.field_valuation_condition_22 k, gg, admissible_polynomial_family_estimate,
    m.tangent k (m.polynomial_continuity_7 k), sl, m.base k f.smooth_hypersurface_condition_1 matrix_transform_bound_mono_1 sl, m.dyadic_power_le_rpow k (m.valuation_integrality_4 k) (m.field_valuation_condition_22 k) matrix_transform_bound_mono_1 sl x.hypersurface_valuation_condition_4,
    m.analytic_metric_condition f.flow, m.coeff_with_one k, m.norm_sub_le_of_small_ball padic_series_coeff, m.specialise_1 k.matrix_action_on_polynomial f.eventually_transfer_to_alg_closed_fields f.logarithmic_height_condition_8 f.sizeRoot_1, m.exists_finite_prime_witnesses, t.matrix_linear_independence_4,
    mm, t.finite_ring_condition mem_level_three_of_related, t.derive, bounded_relation_complexity_of_section_coordinate, t.ideal_valuation_condition_2 t.matrix_linear_independence_4, cl, fl, sf, t.field_valuation_condition_17 k st (t.submodule_valuation_of_radical k (m.polynomial_continuity_7 k)),
    t.integral_ideal_condition_8 k st, t.arithmetic_field_condition k.matrix_action_on_polynomial f.smooth_hypersurface_condition_1 f.sizeRoot_1 m.exists_finite_prime_witnesses, ta, sz,
    t.global k f.height_one_condition_4 f.logarithmic_height_condition_8 f.glue admissible_polynomial_family_estimate fl sf ta sz, ope_100, f.smooth_hypersurface_condition_1, f.der_100, f.flow, f.matrix_independence, x.hypersurface_valuation_condition_4,
    x.hypersurface_valuation_condition_2, x.chart_submodule_1, f.eventually_transfer_to_alg_closed_fields, f.height_one_condition_4, f.logarithmic_height_condition_8, f.sizeRoot_1, f.dualBasis f.reduced,
    f.exists_supported_symplectic_reduction f.height_one_condition_4 (f.dualBasis f.reduced) (f.traceDual f.height_one_condition_4) f.number_field_condition_36, f.galois_condition_2⟩

theorem valuation_conditions_of_reduction_atlas (o : ReductionAndAtlasHypotheses) (u : UniformDehomogenizationBounds) (q : LevelDisplacementHypotheses) (analytic_polynomial_condition_94 : arithmetic_valuation_hypothesis_3) (h_loc_24332 : valuation_compatibility_9) (h_loc_19346 : intermediate_valuation_condition_5)
    (h_loc_7512 : valuation_extension_hypothesis_25) (h_loc_14923 : log_derivative_unit_det_criterion) : local_expansion_over_valuation_subrings ∧ intermediate_field_valuation_condition_64 :=
  have h_loc_19244 := q.rings o
  have h_loc_10034 := q.integral_of_reduction o
  have h_loc_2358 := q.mem_range_of_mem_all_dvr o
  have h_loc_15031 := q.finite_field_of_reduction o
  have h_loc_4852 := q.ring_condition_of_reduction o
  have h_loc_3650 := q.frobenius_lift_approximation o
  have h_loc_3107 := q.witt_coordinate_lift_with_extra_var o
  have h_loc_21251 := q.finite_ring_of_reduction o
  have h_loc_20952 := q.patches o h_loc_10034 h_loc_4852 h_loc_3107 h_loc_21251 h_loc_24332
  have h_loc_15799 := q.abs_val_of_reduction o h_loc_3650
  have h_loc_25059 := q.valuation_of_reduction o h_loc_3650
  have h_loc_2753 := q.abs_val_valuation_of_reduction o h_loc_3650
  have h_loc_146 := q.exists_finsupp_finite_place_exponents o
  have h_loc_13026 := q.exists_injective_partition_area_formula o
  have h_loc_622 := q.null o
  have h_loc_4715 := q.polynomial_of_marked_subalgebras o h_loc_146
  have h_loc_3498 := q.intermediate_field_of_compatibility o h_loc_13026 h_loc_622 h_loc_4715
  have h_loc_12727 := q.abs_val_of_intermediate_field o h_loc_3650 h_loc_3498
  have h_loc_22589 := q.irred o u
  have h_loc_15863 := q.polynomial_valuation_condition_holds_4 o u h_loc_21251
  have h_loc_18712 := q.intermediate_valuation_of_integral_data o u
  have h_loc_24696 := q.polynomial_valuation_condition_63 o u h_loc_3107 h_loc_21251
  have h_loc_4650 := q.projective_module_condition o u
  have h_loc_5418 := q.projective_integrality o u h_loc_4650
  have h_loc_22819 := q.integral_of_derivation_valuation_bounds o u h_loc_2358 h_loc_4650 h_loc_5418
  have h_loc_24229 := q.integral o u h_loc_3107 h_loc_21251 h_loc_22819
  have h_loc_11952 := q.intermediate_valuation_of_integrality o u h_loc_10034 h_loc_15031 h_loc_24229
  have h_loc_14486 := q.eq_of_coefficient_map_eq o u h_loc_3107 h_loc_24696 h_loc_11952
  have h_loc_862 := q.curve_field_twist_criterion o u
  have h_loc_5118 := q.field_algebra_of_integral_data o u
  have h_loc_6024 := q.polynomial_algebra_1 o u h_loc_14486 h_loc_862 h_loc_5118
  have h_loc_3170 := q.bound_in_genus o u
  have h_loc_20186 := q.product o u h_loc_3170
  have hRoot := q.root o u
  have h_loc_24042 := q.local_exponent_sum_sub_correction o u h_loc_22589 h_loc_15863 h_loc_18712 h_loc_24696 h_loc_24229 h_loc_6024 h_loc_20186 hRoot
  have h_loc_8832 := q.finset_of_reduction o
  have h_loc_729 := q.polynomial_property_of_reduction o (q.valuation_of_reduction_atlas o)
  have h_loc_2665 := q.valuation_of_reduction_atlas o
  have h_loc_1132 := q.subset_chains o
  have h_loc_4580 := q.finite_indices_of_geometry o h_loc_8832 h_loc_729 h_loc_1132
  have h_loc_16878 := q.matrix_condition_of_geometry o h_loc_1132
  have h_loc_7509 := q.connected o
  have h_loc_15756 := q.bounded o h_loc_8832 h_loc_729 h_loc_1132 h_loc_7509 h_loc_19346
  have h_loc_18607 := q.locally_constant_of_closed_fibers o h_loc_8832 h_loc_2665 h_loc_7512
  have h_loc_22129 := q.line o h_loc_8832 h_loc_729 h_loc_2665 h_loc_1132 h_loc_7512
  have h_loc_4703 := q.finite_ring_of_geometry o h_loc_1132
  have h_loc_11333 := q.matrix_condition_of_polynomial_data o h_loc_8832 h_loc_729 h_loc_1132
  have h_loc_13538 := q.base_property_1 o h_loc_4580
  have h_loc_25049 := q.finite_matrix_of_reduction o
  have h_loc_18932 := q.finite_algebra_of_bounded_reduction o analytic_polynomial_condition_94 h_loc_24042 h_loc_19244 h_loc_20952 h_loc_15799 h_loc_25059 h_loc_2753 h_loc_12727 h_loc_729 h_loc_4580 h_loc_15756
  have h_loc_8758 := q.valuation_of_discriminant_bound o h_loc_19244 h_loc_1132 h_loc_18607 h_loc_22129 h_loc_4703 h_loc_25049
  have h_loc_10814 := q.complexify_polynomial o
  have h_loc_19340 := q.valuation_condition_of_matrix_1 o h_loc_10814 h_loc_25049 h_loc_8758
  have h_loc_21892 := q.reduction_of_even_theta_relations o h_loc_14923 h_loc_18932 h_loc_16878 h_loc_11333 h_loc_13538 h_loc_19340
  have h_loc_21309 := q.matrix_valuation_of_reduction o h_loc_21892
  have h_loc_3800 := q.valuation_field_of_reduction o
  have h_loc_15620 := q.intermediate_valuation_of_matrix o h_loc_21309 h_loc_3800
  have h_loc_4274 := q.saturation_and_local_expansion_control o h_loc_15620
  ⟨h_loc_15620, h_loc_4274⟩

theorem effective_reduction_of_height_transfer (o : ReductionAndAtlasHypotheses) (q : LevelDisplacementHypotheses) (t : RadicalDerivationHypotheses) (h_loc_15620 : local_expansion_over_valuation_subrings) (h_arg_1698 : evaluated_ratio_log_height_bound) : intermediate_field_valuation_extension_1 :=
  have h_loc_3819 := q.number_field_valuation_of_intermediate o h_loc_15620 h_arg_1698
  have h_loc_21579 := q.field_valuation_of_reduction o
  have h_loc_24975 := q.valued_extension_condition_holds_2 o
  have h_loc_17441 := q.number_field_valuation_of_reduction o
  have h_loc_8081 := q.local_derivation_defect o h_loc_21579 h_loc_24975 h_loc_17441
  have h_loc_2444 := q.ideal_of_reduction o
  have h_loc_9266 := q.field_of_ideal o h_loc_2444
  have h_loc_16830 := q.aux_valuation_of_reduction o
  have h_loc_3553 := q.reduce o h_loc_8081 h_loc_9266 h_loc_16830
  have h_loc_23967 := q.cartier_image_polynomial o h_loc_3819 h_loc_3553
  fun a b ha hb =>
    have h := t.OverField_1 o.toRadicalModuleHypotheses o.logarithmic_height_condition_8 o.finite_field_condition_2 o.integral_ideal_condition_8 o.global a b ha (h_loc_23967 a b ha hb)
    ⟨t.quantitative_smooth_hypersurfaces a b h, h⟩

end ProjectiveVarieties_1
