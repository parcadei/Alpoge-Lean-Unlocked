import P.ContainsSpecialLinear_M76984
import P.LocalMatrixCriteria_M63273

namespace ProjectiveVarieties_1.K

structure UniformHypersurfaceHypotheses : Prop extends rational_shadow_condition where
  smooth_hypersurface_condition_1 : SmoothHypersurfaces_1.valuation_comparison_condition_8
  der_100 : SmoothHypersurfaces_1.UniformTestBounds
  hypersurface_valuation_condition_4 : SmoothHypersurfaces_1.valuation_subring_finite_subcover
  hypersurface_valuation_condition_2 : SmoothHypersurfaces_1.log_deriv_linear_combination
  hypersurface_valuation_condition_1 : SmoothHypersurfaces_1.exists_frame_with_integral_products
  mem_range_of_mem_all_dvr : ProjectiveVarieties_1.mem_base_ring_of_valuation_tests
  projective_module_condition : ProjectiveVarieties_1.valuation_extension_condition_214
  projective_integrality : ProjectiveVarieties_1.valuation_extension_condition_34
  integral_of_derivation_valuation_bounds : ProjectiveVarieties_1.DifferentiablePointGerm
  rings : ProjectiveVarieties_1.ValuationRingParametrization
  projective_valuation_data : ProjectiveVarieties_1.log_derivative_unit_det_criterion
  valuation_field_condition_28 : B.valuation_cover_by_derivation_stable_algebras
  exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1
  dvd_of_locally_bounded_ratio : UniformBounds_1.valuation_comparison_principle_1
  dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion
  finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws
  rel : UniformBounds_1.siegel_family_number_field_valuation_condition
  exists_ring_model_of_product_independence : UniformBounds_1.prime_arithmetic_condition
  pow : UniformBounds_1.differential_span_height_comparison
  eta : UniformBounds_1.differential_measure_bound_by_function
  derivation_of_leibniz_1 : UniformBounds_1.theta_integrality_condition
  aev_100 : UniformBounds_1.coordinate_ratio_analyticity_and_matrix_ode
  finite_bounds_of_algebraic_bounds : UniformBounds_1.valuation_minimality_under_restriction
  norm_kronecker_eq_mul : UniformBounds_1.multivariate_polynomial_condition_14
  intermediate_valuation_condition_holds_4 : UniformBounds_1.intermediate_valuation_condition_7
  uniform_valuation_bound_of_dehomogenization : UniformBounds_1.local_monomial_factorization_condition
  uniform_bound_of_submodule_bound : UniformBounds_1.nonvanishing_product_sum_embedding_bound
  valuation_estimate_of_uniform_bounds : root_coordinate_subspace.valuation_units_for_representation_family

structure FieldAtlasPrinciples : Prop where
  fields : UniformHypersurfaceHypotheses → indexed_field_extension_principle
  transform_coordinates : UniformHypersurfaceHypotheses → absolute_value_condition_53
  atlas : UniformHypersurfaceHypotheses → indexed_field_extension_principle → PolynomialReconstructionConditions
  finsupp_of_data : UniformHypersurfaceHypotheses → domination_or_nonnegative_separator
  abs_val_valuation_of_data : UniformHypersurfaceHypotheses → exists_normalized_nonarchimedean_extension
  germ : UniformHypersurfaceHypotheses → Germ
  number_field_polynomial_condition_holds_17 : UniformHypersurfaceHypotheses → PolynomialReconstructionConditions → domination_or_nonnegative_separator → exists_normalized_nonarchimedean_extension → Germ → repeated_integral_tuple_data_nonempty
  positive : UniformHypersurfaceHypotheses → point_family_bound
  finite_matrix_of_data : UniformHypersurfaceHypotheses → exists_lower_rank_derivation_estimates
  exists_nonsingular_derivative_matrix : UniformHypersurfaceHypotheses → NormalizedMomentBounds
  submodule_condition_of_data : UniformHypersurfaceHypotheses → finrank_span_pow_bound_by_trdeg
  count : UniformHypersurfaceHypotheses → finrank_span_pow_bound_by_trdeg → Count_1
  constants : UniformHypersurfaceHypotheses → absolute_value_valuation_compatibility_1
  restrict : UniformHypersurfaceHypotheses → absolute_value_valuation_compatibility
  finite_algebra_of_data : UniformHypersurfaceHypotheses → valuation_bound_condition
  field_algebra_of_data : UniformHypersurfaceHypotheses → valuation_norm_bound_2
  finite_valuation_of_data : UniformHypersurfaceHypotheses → weighted_sum_mem_valuation_subring
  valuation_bound_of_uniform_bounds : UniformHypersurfaceHypotheses → absolute_value_extension_condition_35
  diagonal : UniformHypersurfaceHypotheses → valuation_norm_bound_2 → weighted_sum_mem_valuation_subring → absolute_value_extension_condition_35 → PolynomialEliminationData
  contra : UniformHypersurfaceHypotheses → absolute_value_extension_property_1
  subfield_valuation_condition_holds : UniformHypersurfaceHypotheses → repeated_integral_tuple_data_nonempty → point_family_bound → exists_lower_rank_derivation_estimates → NormalizedMomentBounds → Count_1 → absolute_value_valuation_compatibility_1 → absolute_value_valuation_compatibility → valuation_bound_condition → PolynomialEliminationData → absolute_value_extension_property_1 → subfield_valuation_condition_2
  valuation_of_field_extension : UniformHypersurfaceHypotheses → indexed_field_extension_principle → absolute_value_condition_53 → exists_index_bounded_multiplicities
  dedekind_ideal_condition_holds_4 : UniformHypersurfaceHypotheses → indexed_field_extension_principle → absolute_value_condition_53 → dedekind_ideal_condition_13
  universal_coeff_polynomial : UniformHypersurfaceHypotheses → indexed_field_extension_principle → absolute_value_restriction_property
  matrix_valuation_of_intermediate_field : UniformHypersurfaceHypotheses → valuation_bound_condition → subfield_valuation_condition_2 → exists_index_bounded_multiplicities → dedekind_ideal_condition_13 → absolute_value_restriction_property → valuation_compatibility_condition_13
  toFrame : UniformHypersurfaceHypotheses → valuation_compatibility_condition_13 → special_linear_absolute_valuation_condition

theorem arithmetic_growth_of_auxiliary_bounds (o : UniformHypersurfaceHypotheses) (q : FieldAtlasPrinciples) : subfield_valuation_condition_2 ∧ special_linear_absolute_valuation_condition :=
  have h_loc_3035 := q.fields o
  have h_loc_20931 := q.transform_coordinates o
  have h_loc_19222 := q.atlas o h_loc_3035
  have h_loc_1917 := q.finsupp_of_data o
  have h_loc_608 := q.abs_val_valuation_of_data o
  have h_loc_16952 := q.germ o
  have h_loc_12388 := q.number_field_polynomial_condition_holds_17 o h_loc_19222 h_loc_1917 h_loc_608 h_loc_16952
  have h_loc_6674 := q.positive o
  have h_loc_21408 := q.finite_matrix_of_data o
  have h_loc_17748 := q.exists_nonsingular_derivative_matrix o
  have h_loc_20706 := q.submodule_condition_of_data o
  have h_loc_10044 := q.count o h_loc_20706
  have h_loc_12295 := q.constants o
  have h_loc_4133 := q.restrict o
  have h_loc_21098 := q.finite_algebra_of_data o
  have h_loc_2123 := q.field_algebra_of_data o
  have h_loc_11779 := q.finite_valuation_of_data o
  have h_loc_21145 := q.diagonal o h_loc_2123 h_loc_11779 (q.valuation_bound_of_uniform_bounds o)
  have h_loc_7410 := q.contra o
  have h_loc_13655 := q.subfield_valuation_condition_holds o h_loc_12388 h_loc_6674 h_loc_21408 h_loc_17748 h_loc_10044 h_loc_12295 h_loc_4133 h_loc_21098 h_loc_21145 h_loc_7410
  have h_loc_15501 := q.valuation_of_field_extension o h_loc_3035 h_loc_20931
  have h_loc_8136 := q.dedekind_ideal_condition_holds_4 o h_loc_3035 h_loc_20931
  have h_loc_5404 := q.universal_coeff_polynomial o h_loc_3035
  have h_loc_633 := q.matrix_valuation_of_intermediate_field o h_loc_21098 h_loc_13655 h_loc_15501 h_loc_8136 h_loc_5404
  have h_loc_2876 := q.toFrame o h_loc_633
  ⟨h_loc_13655, h_loc_2876⟩

end ProjectiveVarieties_1.K
