module
public import P.DifferentialGeneratingSystem_M33067
import P.ExistsPeriodEndomorphism_M04637
import P.IsTermOrderedIsoMulInv_M55487
import P.DeformedAnticommutator_M38830
import P.PadicValuedComplexSubfieldOfShift_M61378

@[expose] public section

namespace Ari_102.PolynomialEliminationData

private theorem Choice.exists_bounded_integral_realization {k : subgroup_set_condition} {scaled_product_le_scaled_sq : FiniteGrowthConstants} {P : FiniteScaleParameters} {g : ArithmeticParameterTuple} (h : Choice k scaled_product_le_scaled_sq P g) : HomogeneousEliminationData k scaled_product_le_scaled_sq P := by
  exact ⟨
    h.def_101, h.ist_100, h.matrix_criterion_of_valuation_reduction, h.parameter_product_le_1, h.cubic_threshold_le, h.order_dvd_two_pow, h.mul_count_le_two_pow_succ, h.parameter_product_le_degree,
    h.one_le_gamma, h.gamma_le_two_pow_index, h.offset_add_mul_lt_two_pow, h.scaled_gamma_left_le_pow_two, h.first_threshold_lower_bound, h.index_add_margin_le_q, h.level_succ_le_q, h.scaled_height_le_y,
    h.nine_mul_y_mul_pow_le_two_pow, h.two_pow_mul_sigma_le_n, h.auxiliary_cost_le, h.auxiliary_size_bounds_1, h.combined_cost_le_scaled_card, h.mixed_anticommutator_eq_scaled_delta, h.padic_field_derivation, h.ad_on_lower_blocks,
    h.height_le_left_dyadic_scale, h.period_comparison_family, h.exists_quartic_decomposition, h.exists_square_decomposition_of_quartic, h.exi_119, h.exists_affine_fourth_power_repr, h.count_le_succ_height_mul_pi, h.height_succ_le_pow_two,
    h.base_le_threshold, h.adjoint_relation_of_local_coordinates, h.evr_100, h.blm_100, h.def_100, h.par_102, h.auxiliary_height_bound, h.ist_101,
    h.ite_101, h.ite_102, h.fou_104, h.iterate_five_apply, h.iterate_six_apply, h.mul_le_two_pow, h.parameter_product_le_degree_1, h.one_le_gamma_right,
    h.gamma_le_two_pow, h.error_lt_two_pow, h.one_le_secondary_scale, h.card_le_y, h.shifted_sq_mul_le_two_pow, h.two_pow_mul_sigma_le, h.scaled_sum_le_bound, h.auxiliary_size_bounds,
    h.weighted_card_sum_le, h.dyadic_index_product_le, h.double_sum_le_two_pow, h.finite_size_lt_two_pow_lambda, h.second_q_le_two_pow, h.sigma_orbit_bound, h.weight_mul_time_pow_five_le_x, h.x_le_two_pow_time,
    h.weight_mul_size_le_two_pow_time, h.base_add_scaled_cost_le, h.is_term_conditional_prod, h.valuation_bound_mapped_linear_sum, h.incompatible_normalized_graphs, h.analytic_complexity_bound, h.valuation_bound_of_zero_free_polydisc, h.mixed_generators_anticommute,
    h.deformed_anticommutator, h.cubic_parameter_bound, h.delta_le_initial_mul_pow_two, h.differential_criterion_of_chordal_bounds, h.index_le_threshold, h.scaled_height_le_dyadic_bound, h.scaled_sq_le_base_constant, h.scaled_product_le_constant,
    h.scaled_sum_le_degree, h.triple_pow_le_dyadic, h.weighted_card_sum_le_volume, h.pow_mul_pow_le, h.scaled_initial_volume_le_volume, h.scaled_volume_le_two_pow, h.triple_pow_le_index, h.weight_sum_mul_index_le,
    h.two_pow_mul_index_le, h.transfer_le_scale, h.transfer_sq_le_pow, h.constant_le_z, h.log_shift_pow_le_lambda, h.log_sq_bound_le_kt, h.weighted_transfer_product_le, h.two_pow_mul_scale_pow_le,
    h.constant_mul_initial_le, h.sq_mul_lam_mul_le_two_pow, h.two_le_transfer, h.dyadic_estimate_of_coordinate_bound⟩

set_option linter.unusedVariables false in
theorem exists_homogeneous_polynomial (k : subgroup_set_condition) (h1 : 1 ≤ k.a) (h2 : 1 ≤ k.e) (h3 : 1 ≤ k.K) : ∃ e', 8 ≤ e' ∧ ∀ scaled_product_le_scaled_sq : FiniteGrowthConstants, scaled_product_le_scaled_sq.e' = e' →
    0 < scaled_product_le_scaled_sq.K → ∃ P, HomogeneousEliminationData k scaled_product_le_scaled_sq P := by
  obtain ⟨e', lie_bracket_eq_zero_of_ne, hc⟩ := matrix_span_of_local_relations k h1 h3
  refine ⟨e', lie_bracket_eq_zero_of_ne, fun scaled_product_le_scaled_sq h_le_8537 _ => ?_⟩
  obtain ⟨P, g, hP⟩ := hc scaled_product_le_scaled_sq h_le_8537
  exact ⟨P, hP.exists_bounded_integral_realization⟩

end Ari_102.PolynomialEliminationData
