module

public import P.UpRealRationalCoordinates_M18624

@[expose] public section

namespace Ari_102.PolynomialEliminationData.Choice
open Log_1 FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)

variable {k : subgroup_set_condition} {scaled_product_le_scaled_sq : FiniteGrowthConstants} {P : FiniteScaleParameters} {g : ArithmeticParameterTuple} (h : Choice k scaled_product_le_scaled_sq P g)
include h

theorem def_101 : 1 ≤ P.I₁ := by elimination_of_distinct_indices h
theorem ist_100 : 0 + 3 ≤ 2 ^ P.I₁ := by
  h_arg_5829 h
  ad_span_le_iff h
theorem matrix_criterion_of_valuation_reduction : 1 ≤ P.Co := h.exists_uniform_valuation_bound_of_is_algebraic.Co.lo.localized_indicator_weight_sub_eq
theorem parameter_product_le_1 : k.K * P.Co ≤ P.coordinate_map_condition := by
  h_arg_5829 h
  ad_span_le_iff h
theorem cubic_threshold_le : k.n₀ * (P.Co + P.coordinate_map_condition) ^ 3 ≤ P.no := by
  h_arg_5829 h
  ad_span_le_iff h
theorem order_dvd_two_pow : P.no ∣ 2 ^ (P.l + 1) := by
  rw [h.exists_uniform_valuation_bound_of_is_algebraic.no]
  exact pow_dvd_pow _ (by elimination_of_distinct_indices h)
theorem mul_count_le_two_pow_succ : k.K * P.no ≤ 2 ^ (P.l + 1) := by
  h_arg_5829 h
  ad_span_le_iff h
theorem parameter_product_le_degree : k.K * (P.Co + P.coordinate_map_condition) * P.no ≤ P.D₁ := by
  h_arg_5829 h
  ad_span_le_iff h
theorem one_le_gamma : 1 ≤ P.γ₁ := h.exists_uniform_valuation_bound_of_is_algebraic.γ₁.lo.localized_indicator_weight_sub_eq
theorem gamma_le_two_pow_index : P.γ₁ ≤ 2 ^ P.I₁ := by
  h_arg_5829 h
  ad_span_le_iff h
theorem offset_add_mul_lt_two_pow : 6561 + k.a * P.I₁ < 2 ^ P.padic_subfield_condition := by
  h_arg_5829 h
  ad_span_le_iff h
theorem scaled_gamma_left_le_pow_two : 2 ^ (k.a * P.I₁ + 1) * P.γ₁ ≤ 2 ^ (P.l + 1) := by
  h_arg_5829 h
  ad_span_le_iff h
theorem first_threshold_lower_bound : 6561 + k.a * P.I₁ + P.padic_subfield_condition ≤ P.q₁ := by elimination_of_distinct_indices h
theorem index_add_margin_le_q : 0 + k.a + 1000 ≤ P.q₁ := by
  have := h.sc.regular_level_log_bounds
  elimination_of_distinct_indices h
theorem level_succ_le_q : P.l + 1 ≤ P.q₁ := by elimination_of_distinct_indices h
theorem scaled_height_le_y : 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.skew_adjoint_of_hermitian_contraction) ≤ P.y := by
  h_arg_5829 h
  ad_span_le_iff h
theorem nine_mul_y_mul_pow_le_two_pow : (0 + 3) ^ 2 * P.y * 2 ^ (k.a * P.I₁) ≤ 2 ^ P.T' := by
  h_arg_5829 h
  ad_span_le_iff h
theorem two_pow_mul_sigma_le_n : 2 ^ (k.a * P.I₁) * P.σ₁ ≤ P.n₁ := by
  h_arg_5829 h
  ad_span_le_iff h
theorem auxiliary_cost_le :
    P.c₁ + 1 * (2 ^ (k.a * P.I₁) * P.n₁) * (4 * (k.K * 2 ^ (P.l + 1) * eta_100 (2 ^ (P.l + 1))) + 3) + P.s ≤ P.left_dyadic_scale := by
  h_arg_5829 h
  ad_span_le_iff h
theorem auxiliary_size_bounds_1 : (finite_support_parameters k.K P.Co P.coordinate_map_condition (P.l + 1)).AuxiliarySizeBounds P.left_dyadic_scale (1 * (2 ^ (k.a * P.I₁) * P.n₁)) P.σ₁ := by
  have : Moc_103 (P.Co * 2 ^ (P.l + 1) / k.K) (2 * g.A₁ + 2 * g.ζ + (P.l + 1) - g.ν) :=
    (h.exists_uniform_valuation_bound_of_is_algebraic.Co.lo.mul (.lie_factor_iso_scale _)).hol_100 h.scaled_error_bounds.K h.K (by elimination_of_distinct_indices h)
  have : Moc_103 (P.coordinate_map_condition * 2 ^ (P.l + 1) / k.K) (4 * g.A₁ + 3 * g.ζ + (P.l + 1) - g.ν) :=
    (h.exists_uniform_valuation_bound_of_is_algebraic.coordinate_map_condition.lo.mul (.lie_factor_iso_scale _)).hol_100 h.scaled_error_bounds.K h.K (by elimination_of_distinct_indices h)
  simp only [MonomialParameters.AuxiliarySizeBounds, finite_support_parameters]
  h_arg_5829 h
  constructor <;> ad_span_le_iff h
theorem combined_cost_le_scaled_card : 2 * (k.a * (P.I₁ + 2) * P.n₁ + P.γ₁ * (2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.skew_adjoint_of_hermitian_contraction) * 2 ^ P.T')) ≤
    2 ^ P.T * ((P.H + 1) * card P.complex_parameter_condition_1) * (2 ^ (k.a * P.I₁ + 1) * P.γ₁) := by
  h_arg_5829 h
  ad_span_le_iff h
theorem mixed_anticommutator_eq_scaled_delta : 1 ≤ P.y := h.exists_uniform_valuation_bound_of_is_algebraic.y.lo.localized_indicator_weight_sub_eq
theorem padic_field_derivation : 0 < P.D₁ := h.exists_uniform_valuation_bound_of_is_algebraic.D₁.lo.localized_indicator_weight_sub_eq
theorem ad_on_lower_blocks : P.D₁ ≤ P.D := by
  h_arg_5829 h
  ad_span_le_iff h
theorem height_le_left_dyadic_scale : P.h ≤ P.left_dyadic_scale := by
  h_arg_5829 h
  ad_span_le_iff h
theorem period_comparison_family : P.left_dyadic_scale ≤ P.right_scale_spec := by
  h_arg_5829 h
  ad_span_le_iff h

theorem exists_quartic_decomposition : 0 < P.q := h.exists_uniform_valuation_bound_of_is_algebraic.q.lo.localized_indicator_weight_sub_eq
theorem exists_square_decomposition_of_quartic : P.q * (P.H + 1) * 2 ^ (P.T / 2 + 3) ≤ (P.H + 1) * P.π := by
  h_arg_5829 h
  ad_span_le_iff h
theorem exi_119 : (P.H + 1) * P.π + P.ArithmeticProjectorData * 2 + P.skew_adjoint_of_hermitian_contraction ≤ 2 ^ P.T := by
  h_arg_5829 h
  ad_span_le_iff h
theorem exists_affine_fourth_power_repr : k.cp * (Nat.log 2 P.q + 1) * (P.H + 1) * ((P.H + 1) * P.π) ≤ P.q * P.ThetaAdditionLaw := by
  have : bounded_lattice_pairs_of_mem (Nat.log 2 P.q + 1) g.ν := h.small ((Nat.succ_le_succ h.exists_uniform_valuation_bound_of_is_algebraic.q.up.derivation_bound_of_gauss_valuation).trans (by elimination_of_distinct_indices h))
  h_arg_5829 h
  ad_span_le_iff h
theorem count_le_succ_height_mul_pi : P.ThetaAdditionLaw ≤ (P.H + 1) * P.π := by
  h_arg_5829 h
  ad_span_le_iff h
theorem height_succ_le_pow_two : P.H + 1 ≤ 2 ^ P.b := by
  h_arg_5829 h
  ad_span_le_iff h
theorem base_le_threshold : P.b ≤ P.T := by elimination_of_distinct_indices h
theorem adjoint_relation_of_local_coordinates : 10 ^ 8 ≤ P.T := by
  h_arg_5829 h
  ad_span_le_iff h
theorem evr_100 : 2 ^ (k.a * P.I₁) * P.n₁ ≤ P.k₀ * 2 ^ P.T := by
  h_arg_5829 h
  ad_span_le_iff h
theorem blm_100 : k.a * P.n₁ ≤ 2 ^ P.I₁ * (P.ArithmeticProjectorData * 2 ^ P.T) := by
  h_arg_5829 h
  ad_span_le_iff h
theorem def_100 : card (P.finite_index_data_4 k) ≤ 2 ^ P.T := by
  h_arg_5829 h
  ad_span_le_iff h
theorem par_102 : (P.k₀ + k.e * P.I₁ + P.ArithmeticProjectorData + P.skew_adjoint_of_hermitian_contraction + (P.H + 1) * (P.π + card P.complex_parameter_condition_1 *
      (2 ^ (k.a * P.I₁ + 1) + card (P.minimal_pole_at_shifted_level k) + card (P.finite_index_data_4 k)) + 1)) *
      (10 ^ 5 + 4 * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ + P.padic_subfield_condition +
        (0 + k.a + 1) * (P.l + 1 + (k.a * P.I₁ + 1)) + 10 * P.T) ^ 1030 ≤ P.definable_exists_of_reindexing := by
  h_arg_5829 h
  ad_span_le_iff h
theorem auxiliary_height_bound : P.definable_exists_of_reindexing ≤ 2 ^ P.T := by
  h_arg_5829 h
  ad_span_le_iff h

end Ari_102.PolynomialEliminationData.Choice
