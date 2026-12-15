import P.PairedCoreHypotheses_M58493
import P.ComapTrivialOrDiscrete_M12794
import P.ConfigurationMapNormalization_M05557
import P.ExistsInverseWithDenominator_M13956
import P.ValuativeFieldConditionOfMatrixBounds_M73490
import P.LocalizedIndicatorWeightSubEq_M74173
import P.DistLeOfRareResidueError_M77888
import P.NumberFieldOfSystemBounds_M16714
import P.PolynomialArithmeticOfAuxiliaryConditi_M42248
import P.PolynomialAndDedekindConditionsOfLifti_M05445
import P.PadicComplexValuation_M63054

set_option autoImplicit false

namespace differentiable_function_integral_estimate.J
open SiegelGeometry BasicData

theorem core_polynomial_condition_1 : G.prime_power_window_of_arithmetic_family :=
  G.polynomial_bound_of_scaled_corrections (PairedCoreConstructions.coefficient_norm_of_paired_core ⟨⟩) (PairedCoreConstructions.nondegenerate_matrix_conditions_of_core ⟨⟩) (PairedCoreConstructions.dependence_and_separation_of_paired_core ⟨⟩) (PairedCoreConstructions.siegel_continuity_of_paired_core ⟨⟩)
    (PairedCoreConstructions.adjoint_triple_of_core ⟨⟩) (PairedCoreConstructions.analytic_continuation_of_core_1 ⟨⟩) (PairedCoreConstructions.analytic_finite_condition_of_core ⟨⟩) (PairedCoreConstructions.scaled_corrections_mem_of_paired_core ⟨⟩)

theorem number_field_polynomial_spec_2 : square_corner_number_field_polynomial_condition :=
  G.polynomial_reduction_of_level_relations (PairedCoreConstructions.coefficient_norm_of_paired_core ⟨⟩) (PairedCoreConstructions.nondegenerate_matrix_conditions_of_core ⟨⟩) (PairedCoreConstructions.dependence_and_separation_of_paired_core ⟨⟩) (PairedCoreConstructions.siegel_continuity_of_paired_core ⟨⟩)
    (PairedCoreConstructions.adjoint_triple_of_core ⟨⟩) (PairedCoreConstructions.analytic_continuation_of_core_1 ⟨⟩) (PairedCoreConstructions.analytic_finite_condition_of_core ⟨⟩) (PairedCoreConstructions.scaled_corrections_mem_of_paired_core ⟨⟩) (PolynomialMatrix_4.J.mem_witness_subsets_iff)
    (finite_place_chordal_distance_properties.analytic_condition_of_frame PolynomialMatrix_4.J.exists_bounded_generating_system PolynomialMatrix_4.com_108.finite_matrix_subspace_property) (PolynomialMatrix_4.com_108.eqn (PairedCoreConstructions.weighted_degree_of_paired_core_1 ⟨⟩) PolynomialMatrix_4.com_108.cut) (PolynomialMatrix_4.J.height_comparison_of_auxiliary_hypotheses)

theorem configuration_map_normalization {n : ℕ} (hn : 5 ≤ n) : G.WittCoordinateRelations (n + 1) :=
  have exists_uniform_exponent_for_matrix_coefficients := valuation_growth_of_paired_core ⟨⟩
  have l := complex_matrix_identities ⟨⟩
  have b := complex_matrix_hypotheses_of_core ⟨⟩
  have go := G.arithmetic_level_of_five_le core_polynomial_condition_1 (hn.trans n.le_succ)
  have al := is_admissible_matrix.C.modular_bound_of_period_transform exists_uniform_exponent_for_matrix_coefficients l b.hB1 go b.adm_100 b.admissible_submodule_condition_2 b.analytic_polynomial_condition_13 b.admissible_polynomial_analyticity b.intermediate_field_matrix_2 b.group_admissibility
  have fa := is_admissible_matrix.holds_for_admissible_forms.metric_and_finite_place_bounds is_admissible_matrix.holds_for_admissible_forms.exists_complementary_rank_minor (extension_of_admissible_forms ⟨⟩) go
  have ju := is_admissible_matrix.metric_bound_of_approximation exists_uniform_exponent_for_matrix_coefficients l (admissible_matrix_of_core ⟨⟩) b (differential_coordinates_of_paired_core ⟨⟩) go al fa.1
  have tendsto_diagonal_of_uniform := is_admissible_matrix.number_field_bound_of_modular_estimate exists_uniform_exponent_for_matrix_coefficients l b go al
  ⟨go, is_admissible_matrix.C.number_field_bound_of_intermediate_field exists_uniform_exponent_for_matrix_coefficients l b.hB1 go b.adm_100 b.intermediate_field_matrix_2, al, is_admissible_matrix.C.polynomial_bound_succ_of_intermediate_field exists_uniform_exponent_for_matrix_coefficients l b.hB1 (G.arithmetic_level_of_five_le core_polynomial_condition_1 hn) b.adm_100 b.analytic_polynomial_condition_13 b.intermediate_field_matrix_2,
    fa.1, fa.2, ju, tendsto_diagonal_of_uniform, is_admissible_matrix.metric_bound_of_period_transform exists_uniform_exponent_for_matrix_coefficients l b go ju tendsto_diagonal_of_uniform, is_admissible_matrix.galois_equivariant_correspondence_growth.K.infinite_place_ideal_bound _⟩

theorem bracket_map_of_fixed_vector : G.WittCoordinateRelations 6 := configuration_map_normalization le_rfl
theorem trace_matrix_mul_vec_eq_zero : G.WittCoordinateRelations 7 := configuration_map_normalization (by norm_num)
theorem measure_bound_at_eight : G.WittCoordinateRelations 8 := configuration_map_normalization (by norm_num)
theorem measure_condition_nine : G.WittCoordinateRelations 9 := configuration_map_normalization (by norm_num)
theorem valuation_refinement_polynomial_bound : H.absolute_value_growth_function_condition (PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images 20) := G.refined_degree_bound (PairedCoreConstructions.scaled_corrections_mem_of_paired_core ⟨⟩)
theorem arithmetic_polynomial_of_analytic_data : H.height_le_mul_field_constant_add_finrank := G.number_field_of_differential_lattice (tensor_lattice_of_paired_core ⟨⟩)
theorem exi_104 : H.integral_form_condition := G.exists_inverse_with_denominator_1 trace_matrix_mul_vec_eq_zero.correspondence_growth
theorem number_field_of_system_bounds : L.torus_lie_lift_expression_bound := L.number_field_of_system_bounds (complex_span_extension ⟨⟩) (finite_system_of_core ⟨⟩) number_field_polynomial_spec_2
theorem ranked_value_space_of_polynomial_relations (g M : ℕ) (l : Ari_100 8 g M) : is_admissible_matrix.galois_equivariant_correspondence_growth.Lw g M := G.correspondence_growth_of_matrix_bound core_polynomial_condition_1 PolynomialMatrix_4.J.mem_witness_subsets_iff (l.mono (by norm_num) le_rfl)
  (L.correspondence_field_bound (complex_span_extension ⟨⟩) (finite_system_of_core ⟨⟩) number_field_polynomial_spec_2 (l.exists_auxiliary_constant.mono (by norm_num) le_rfl))
theorem analytic_submodule_compatibility : is_admissible_matrix.lie_submodule_uniform_exponent_bound :=
  is_admissible_matrix.period_coordinate_list.analytic_submodule_compatibility (coefficient_norm_of_paired_core ⟨⟩) (nondegenerate_matrix_conditions_of_core ⟨⟩) (lie_trace_nondegeneracy_of_paired_core ⟨⟩) (siegel_abs_val_of_core ⟨⟩) (type_a_root_relations_of_paired_core ⟨⟩) (admissible_field_property_of_paired_core ⟨⟩) (group_field_of_paired_core ⟨⟩)
    (continuous_group_of_paired_core ⟨⟩) (admissible_continuity_of_core_1 ⟨⟩) (admissible_mod_of_core ⟨⟩) (analytic_condition_of_paired ⟨⟩) (continuation_of_paired_core ⟨⟩)
theorem matrix_submodule_of_analytic_compatibility : is_admissible_matrix.quartic_theta_matrix_submodule_condition :=
  is_admissible_matrix.period_coordinate_list.matrix_submodule_of_analytic_compatibility (coefficient_norm_of_paired_core ⟨⟩) (nondegenerate_matrix_conditions_of_core ⟨⟩) (lie_trace_nondegeneracy_of_paired_core ⟨⟩) (siegel_abs_val_of_core ⟨⟩) (type_a_root_relations_of_paired_core ⟨⟩) (admissible_field_property_of_paired_core ⟨⟩) (group_field_of_paired_core ⟨⟩)
    (continuous_group_of_paired_core ⟨⟩) (admissible_continuity_of_core_1 ⟨⟩) (admissible_mod_of_core ⟨⟩) (analytic_condition_of_paired ⟨⟩) (continuation_of_paired_core ⟨⟩)

structure FiniteSystemHypotheses : Prop where
  iso : square_corner_polynomial_hypothesis
  polynomial_matrix_of_admissible : finite_polynomial_family_for_frames
  lie_102 : period_matrix_condition
  finite_set_condition_of_polynomial : number_field_degree_condition
  hb : differential_data_point_height_bound
  inv_product_pos_and_le_inv_mul_pow : square_corner_number_field_condition
  matrix_bound_of_lattice_data : coefficient_growth_of_conjugate_order
  sl : rational_local_matrix_span_bound
  pair : polynomial_height_hypothesis_1
  exists_uniform_integral_span_bound : number_field_height_of_polynomial_height
  exists_extension_of_basis_agreement : number_field_matrix_condition_4
  size : ∀ g M r 𝔲 (D : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲) R, Ari_100 9 g M → rep_top_eq_smul g r M R → D.BoundedCoefficientFamily (is_admissible_matrix.theta_coordinate_value_pow_four_transform g r) (PolynomialMatrix_4.E 9 R)

theorem polynomial_arithmetic_of_auxiliary_conditions (c : period_matrix_condition) : orbit_image_count_and_theta_bound :=
  S.polynomial_arithmetic_of_auxiliary_conditions PolynomialMatrix_4.projection_sum_smul_eq_self (valuation_growth_of_paired_core ⟨⟩) (complex_matrix_identities ⟨⟩) (complex_matrix_hypotheses_of_core ⟨⟩) N.number_field_polynomial_condition_holds_15 number_field_polynomial_spec_2 c bracket_map_of_fixed_vector.alg matrix_submodule_of_analytic_compatibility

theorem polynomial_condition_of_finite_system (o : FiniteSystemHypotheses) : square_corner_polynomial_hypothesis_1 :=
  polynomial_height_of_field_condition (matrix_coordinate_polynomial_of_core ⟨⟩) (G.valuative_field_condition_of_matrix_bounds measure_condition_nine.alg o.size)
    (o.exists_extension_of_basis_agreement K.g_of_lefschetz_and_symmetric_operators o.iso o.polynomial_matrix_of_admissible o.finite_set_condition_of_polynomial o.matrix_bound_of_lattice_data (o.exists_uniform_integral_span_bound o.finite_set_condition_of_polynomial o.hb o.inv_product_pos_and_le_inv_mul_pow) o.sl o.pair) (polynomial_arithmetic_of_auxiliary_conditions o.lie_102)
    (A.all PolynomialMatrix_4.projection_sum_smul_eq_self (scalar_extension_matrix_of_core ⟨⟩))

theorem polynomial_system_of_valuation_bounds (o : FiniteSystemHypotheses) : subgroup_growth_of_domain_height_bound ∧ orbit_height_of_height_degree_bound :=
  is_admissible_matrix.subfield_descent.polynomial_and_dedekind_conditions_of_lifting (valuation_growth_of_paired_core ⟨⟩) (complex_matrix_identities ⟨⟩) (admissible_matrix_of_core ⟨⟩) (complex_matrix_hypotheses_of_core ⟨⟩) (analytic_differential_condition_of_paired_core_1 ⟨⟩) number_field_polynomial_spec_2 bracket_map_of_fixed_vector.alg bracket_map_of_fixed_vector.multiadditive_extension
    (polynomial_condition_of_finite_system o)

end differentiable_function_integral_estimate.J
