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

theorem ist_101 : 1 ≤ P.I₂ := by
  elimination_of_distinct_indices h
theorem ite_101 : P.α k + 3 ≤ 2 ^ P.I₂ := by
  h_arg_11381 h; ad_span_le_iff h
theorem ite_102 : 1 ≤ P.is_valuation_admissible := by
  exact (Choice.exists_uniform_valuation_bound_of_is_algebraic h).is_valuation_admissible.lo.localized_indicator_weight_sub_eq
theorem fou_104 : k.K * P.is_valuation_admissible ≤ P.right_exponent_spec := by
  h_arg_11381 h; ad_span_le_iff h
theorem iterate_five_apply : k.n₀ * (P.is_valuation_admissible + P.right_exponent_spec) ^ 3 ≤ P.integral_matrix_hypotheses_of_growth := by
  h_arg_11381 h; ad_span_le_iff h
theorem iterate_six_apply : P.integral_matrix_hypotheses_of_growth ∣ 2 ^ P.l₂ := by
  rw [(Choice.exists_uniform_valuation_bound_of_is_algebraic h).integral_matrix_hypotheses_of_growth]; exact Nat.pow_dvd_pow 2 (by elimination_of_distinct_indices h)
theorem mul_le_two_pow : k.K * P.integral_matrix_hypotheses_of_growth ≤ 2 ^ P.l₂ := by
  h_arg_11381 h; ad_span_le_iff h
theorem parameter_product_le_degree_1 : k.K * (P.is_valuation_admissible + P.right_exponent_spec) * P.integral_matrix_hypotheses_of_growth ≤ P.D₁ := by
  h_arg_11381 h; ad_span_le_iff h
theorem one_le_gamma_right : 1 ≤ P.γ₂ := by
  exact (Choice.exists_uniform_valuation_bound_of_is_algebraic h).γ₂.lo.localized_indicator_weight_sub_eq
theorem gamma_le_two_pow : P.γ₂ ≤ 2 ^ P.I₂ := by
  exact (Choice.exists_uniform_valuation_bound_of_is_algebraic h).γ₂.up
theorem error_lt_two_pow : 6561 + 2 * (k.e * P.I₁) * (4 * 4 ^ P.α k) + k.a * P.I₂ < 2 ^ P.dyadic_bound_eq := by
  rw [(Choice.lin h).dyadic_bound_eq]; h_arg_11381 h; ad_span_le_iff h
theorem one_le_secondary_scale : 1 ≤ P.y₂ k := by
  exact (Choice.local_subgroup_bound_for_second_coordinate h).localized_indicator_weight_sub_eq
theorem card_le_y : card (P.generating_system_index_family k) ≤ P.y₂ k := by
  h_arg_5829 h; ad_span_le_iff h
theorem shifted_sq_mul_le_two_pow : (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ (k.a * P.I₂) ≤ 2 ^ P.T₂ := by
  h_arg_5829 h; ad_span_le_iff h
theorem two_pow_mul_sigma_le : 2 ^ (k.a * P.I₂) * P.σ₃ ≤ P.n₂ k := by
  h_arg_5829 h; ad_span_le_iff h
theorem scaled_sum_le_bound : P.c₂ + P.W₀ * 2 ^ P.T * P.finite_index_family_17 k * (4 * (k.K * 2 ^ P.l₂ * eta_100 (2 ^ P.l₂)) + 3) + P.s ≤ P.right_scale_spec := by
  h_arg_5829 h; ad_span_le_iff h
theorem auxiliary_size_bounds : (finite_support_parameters k.K P.is_valuation_admissible P.right_exponent_spec P.l₂).AuxiliarySizeBounds P.right_scale_spec (P.W₀ * 2 ^ P.T * P.finite_index_family_17 k) P.σ₂ := by
  have hK := (Choice.K h); h_arg_5829 h
  have hC : Moc_103 (P.is_valuation_admissible * 2 ^ P.l₂ / k.K) (3 * g.A₂ + 2 * P.I₂ + 3 * g.ζ + P.l₂ - g.ν) :=
    Moc_103.hol_100 (Moc_103.mul (nat_pair_condition.lo ‹_›) (Moc_103.lie_factor_iso_scale _)) ‹bounded_lattice_pairs_of_mem k.K g.ν› (by omega) (by clear * - h; elimination_of_distinct_indices h)
  have hC' : Moc_103 (P.right_exponent_spec * 2 ^ P.l₂ / k.K) (6 * g.A₂ + 4 * P.I₂ + 5 * g.ζ + P.l₂ - g.ν) :=
    Moc_103.hol_100 (Moc_103.mul (nat_pair_condition.lo ‹_›) (Moc_103.lie_factor_iso_scale _)) ‹bounded_lattice_pairs_of_mem k.K g.ν› (by omega) (by clear * - h; elimination_of_distinct_indices h)
  dsimp only [MonomialParameters.AuxiliarySizeBounds, finite_support_parameters]
  exact ⟨by ad_span_le_iff h, by ad_span_le_iff h⟩
theorem weighted_card_sum_le :
    2 * (k.a * (P.I₂ + 2) * P.n₂ k + P.γ₂ * (card (P.generating_system_index_family k) * 2 ^ P.T₂)) ≤ P.dyadic_scale * (2 ^ (k.a * P.I₂ + 1) * P.γ₂) := by
  h_arg_5829 h; ad_span_le_iff h
theorem dyadic_index_product_le : 16 * k.a * 2 ^ (k.a * P.I₂) * P.n₂ k ≤ P.combined_size_bound_1 * 2 ^ (k.a * P.I₂ + 1) := by
  h_arg_5829 h; ad_span_le_iff h
theorem double_sum_le_two_pow : ∀ b, 2 * (P.linear_independence_field_intersection b * (2 ^ (k.a * P.I₂ + 1) + card (P.finite_index_family_4 k)) + P.finite_family_1 k + 1) ≤ 2 ^ P.Λ := by
  h_arg_5829 h; intro b; cases b <;> simp only [FiniteScaleParameters.linear_independence_field_intersection, cond] <;> ad_span_le_iff h
theorem finite_size_lt_two_pow_lambda : P.finite_index_family_17 k < 2 ^ P.Λ := by
  h_arg_5829 h; ad_span_le_iff h
theorem second_q_le_two_pow : P.q₂ k ≤ 2 ^ P.Λ := by
  h_arg_5829 h; ad_span_le_iff h
theorem sigma_orbit_bound : 2 * (k.e * P.I₂) * P.σ₂ ≤ P.σ₃ * (P.OrbitChartFamily * 2 ^ P.T) := by
  h_arg_5829 h; ad_span_le_iff h
theorem weight_mul_time_pow_five_le_x : (P.W₀ + P.OrbitChartFamily + 1) * P.T ^ 5 ≤ P.x₂ := by
  h_arg_5829 h; ad_span_le_iff h
theorem x_le_two_pow_time : P.x₂ ≤ 2 ^ P.T := by
  h_arg_5829 h; ad_span_le_iff h
theorem weight_mul_size_le_two_pow_time : P.W₀ * P.finite_index_family_17 k ≤ 2 ^ P.T := by
  h_arg_5829 h; ad_span_le_iff h
theorem base_add_scaled_cost_le : P.c + P.sum_mul_map_sub_sum k * 2 ^ P.T ≤ P.c₂ := by
  h_arg_5829 h; ad_span_le_iff h

theorem is_term_conditional_prod : P.D₁ * P.differential_system_finite_index_family k + P.differential_system_finite_index_family k < 2 ^ P.d := by
  h_arg_5829 h; ad_span_le_iff h
theorem valuation_bound_mapped_linear_sum : 2 ^ P.d ≤ P.D := by
  exact (Choice.exists_uniform_valuation_bound_of_is_algebraic h).D.lo
theorem incompatible_normalized_graphs : card (P.finite_index_family_4 k) + (P.finite_configuration_data k + 1) * (P.d + 1) + 3 ≤ P.transfer_of_algebraic_independent_images := by
  h_arg_5829 h; have := Choice.finite_configuration_bound h; ad_span_le_iff h
theorem analytic_complexity_bound : 2 * P.finite_index_family_1 ≤ P.W₃ * 2 ^ (2 * P.transfer_of_algebraic_independent_images) := by
  h_arg_5829 h; have := Choice.finite_index_family_bound h
  apply valuation_subring_le_of_center_le (by h_arg_9021) (by h_arg_12907)
  clear * - h; have := (Choice.sc h).w₃; elimination_of_distinct_indices h
theorem valuation_bound_of_zero_free_polydisc : P.c + (P.sum_mul_map_sub_sum k + (P.p₂ k).S) * 2 ^ P.T + 2 * (P.finite_index_family_1 * P.transfer_of_algebraic_independent_images + 1) * 2 ^ P.T + P.s ≤ P.right_scale_spec := by
  h_arg_5829 h; have := Choice.secondary_support_bound h; ad_span_le_iff h

end Ari_102.PolynomialEliminationData.Choice
