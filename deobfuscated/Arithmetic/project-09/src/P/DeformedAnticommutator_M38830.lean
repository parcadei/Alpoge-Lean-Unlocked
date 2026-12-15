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

theorem mixed_generators_anticommute : 1 ≤ P.C₀ := h.exists_uniform_valuation_bound_of_is_algebraic.C₀.lo.localized_indicator_weight_sub_eq
theorem deformed_anticommutator : 32 * (scaled_product_le_scaled_sq.x + 1 + 1) * (P.C₀ + scaled_product_le_scaled_sq.β) ≤ P.C₀' := by
  h_arg_5829 h
  ad_span_le_iff h
theorem cubic_parameter_bound : scaled_product_le_scaled_sq.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n := by
  h_arg_5829 h
  ad_span_le_iff h
theorem delta_le_initial_mul_pow_two : P.Δ ≤ P.v₀ * 2 ^ P.T := by
  h_arg_5829 h
  ad_span_le_iff h
theorem differential_criterion_of_chordal_bounds : 0 < P.n := h.exists_uniform_valuation_bound_of_is_algebraic.n.lo.localized_indicator_weight_sub_eq
theorem index_le_threshold : P.n ≤ P.T := by
  h_arg_5829 h
  ad_span_le_iff h
theorem scaled_height_le_dyadic_bound : 256 * scaled_product_le_scaled_sq.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T := by
  h_arg_5829 h
  ad_span_le_iff h
theorem scaled_sq_le_base_constant : 512 * scaled_product_le_scaled_sq.C ^ 2 ≤ P.C₀ := by
  h_arg_5829 h
  ad_span_le_iff h
theorem scaled_product_le_constant : 256 * scaled_product_le_scaled_sq.C ^ 2 * (scaled_product_le_scaled_sq.x + 2) * (P.C₀ + scaled_product_le_scaled_sq.β) ≤ P.C₀' := by
  h_arg_5829 h
  ad_span_le_iff h
theorem scaled_sum_le_degree : (P.C₀ + P.C₀' + scaled_product_le_scaled_sq.β) * P.n ≤ P.D := by
  h_arg_5829 h
  ad_span_le_iff h
theorem triple_pow_le_dyadic : (P.T + P.T + P.T) ^ scaled_product_le_scaled_sq.C₂ ≤ 2 ^ (P.l + 1) := valuation_subring_le_of_center_le (h.padic_subfield_triple_sum.pow _) (.lie_factor_iso_scale _) (by rw [h.lin.l]; omega)
theorem weighted_card_sum_le_volume : (card P.complex_parameter_condition_1 * card (P.finite_index_data_4 k) + (P.π + (P.ThetaAdditionLaw + (P.ArithmeticProjectorData * 2 + P.skew_adjoint_of_hermitian_contraction)))) * 2 ^ (P.l + 1) ≤ P.v := by
  h_arg_5829 h
  ad_span_le_iff h
theorem pow_mul_pow_le : 2 ^ (3 * P.T / 4 + scaled_product_le_scaled_sq.C₂) * 2 ^ (P.l + 1) ≤ P.v := by
  have := h.sc.regular_level_log_bounds
  exact valuation_subring_le_of_center_le ((bounded_lattice_pairs_of_mem.lie_factor_iso_scale _).mul (.lie_factor_iso_scale _)) h.exists_uniform_valuation_bound_of_is_algebraic.v.lo (by elimination_of_distinct_indices h)
theorem scaled_initial_volume_le_volume : scaled_product_le_scaled_sq.C₂ * P.v₀ ≤ P.v := by
  h_arg_5829 h
  ad_span_le_iff h
theorem scaled_volume_le_two_pow : scaled_product_le_scaled_sq.C₂ * P.v ≤ 2 ^ P.T := by
  h_arg_5829 h
  ad_span_le_iff h
theorem triple_pow_le_index : (P.T + P.T + P.T) ^ scaled_product_le_scaled_sq.C₂ ≤ P.finite_index_system_data k := valuation_subring_le_of_center_le (h.padic_subfield_triple_sum.pow _) finite_index_local_bounds (by rw [h.lin.l]; omega)
theorem weight_sum_mul_index_le : (P.W₀ + P.OrbitChartFamily) * P.finite_index_system_data k ≤ P.v := by
  h_arg_5829 h
  ad_span_le_iff h
theorem two_pow_mul_index_le : 2 ^ (3 * P.T / 4 + scaled_product_le_scaled_sq.C₂) * P.finite_index_system_data k ≤ P.v := by
  have := h.sc.regular_level_log_bounds
  exact valuation_subring_le_of_center_le ((bounded_lattice_pairs_of_mem.lie_factor_iso_scale _).mul h.finite_index_data_bound) h.exists_uniform_valuation_bound_of_is_algebraic.v.lo (by elimination_of_distinct_indices h)
theorem transfer_le_scale : P.transfer_of_algebraic_independent_images ≤ P.T := by elimination_of_distinct_indices h
theorem transfer_sq_le_pow : P.transfer_of_algebraic_independent_images ^ 2 ≤ P.z ^ scaled_product_le_scaled_sq.e' := valuation_subring_le_of_center_le (h.exists_uniform_valuation_bound_of_is_algebraic.transfer_of_algebraic_independent_images.up.pow _) (h.exists_uniform_valuation_bound_of_is_algebraic.z.lo.pow _) h.sc.τ
theorem constant_le_z : scaled_product_le_scaled_sq.C₃ ≤ P.z := by
  h_arg_5829 h
  ad_span_le_iff h
theorem log_shift_pow_le_lambda : (Nat.log 2 P.T + 2) ^ scaled_product_le_scaled_sq.C₃ ≤ P.lam := valuation_subring_le_of_center_le (h.binary_logarithm_bound.pow _) h.exists_uniform_valuation_bound_of_is_algebraic.lam.lo h.sc.ζ
theorem log_sq_bound_le_kt : scaled_product_le_scaled_sq.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt := by
  h_arg_5829 h
  ad_span_le_iff h
theorem weighted_transfer_product_le : P.W₃ * 2 ^ (2 * P.transfer_of_algebraic_independent_images) * (P.transfer_of_algebraic_independent_images + 1) ≤ P.v := by
  have := h.sc.w₃
  exact valuation_subring_le_of_center_le ((h.exists_uniform_valuation_bound_of_is_algebraic.W₃.up.mul (.lie_factor_iso_scale _)).mul (h.exists_uniform_valuation_bound_of_is_algebraic.transfer_of_algebraic_independent_images.up.add .tendsto_of_flat_valuation_transfer)) h.exists_uniform_valuation_bound_of_is_algebraic.v.lo (by elimination_of_distinct_indices h)
theorem two_pow_mul_scale_pow_le : 2 ^ (P.T / 2 + 2 * P.transfer_of_algebraic_independent_images + P.kt) * P.T ^ scaled_product_le_scaled_sq.C₃ ≤ P.v := by
  have := h.sc.regular_level_log_bounds
  have := h.sc.kt
  exact valuation_subring_le_of_center_le ((bounded_lattice_pairs_of_mem.lie_factor_iso_scale _).mul ((h.padic_subfield_triple_sum.hei_100 (by omega)).pow _)) h.exists_uniform_valuation_bound_of_is_algebraic.v.lo (by elimination_of_distinct_indices h)
theorem constant_mul_initial_le : scaled_product_le_scaled_sq.C₃ * P.v₀ ≤ P.v := by
  h_arg_5829 h
  ad_span_le_iff h
theorem sq_mul_lam_mul_le_two_pow : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T := by
  h_arg_5829 h
  ad_span_le_iff h
theorem two_le_transfer : 2 ≤ P.transfer_of_algebraic_independent_images := by elimination_of_distinct_indices h

end Ari_102.PolynomialEliminationData.Choice
