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

theorem mixed_generators_anticommute : 1 ≤ P.C₀ := by
  h_arg_5829 h; ad_span_le_iff h
theorem deformed_anticommutator : 32 * (scaled_product_le_scaled_sq.x + 1 + 1) * (P.C₀ + scaled_product_le_scaled_sq.β) ≤ P.C₀' := by
  h_arg_5829 h; ad_span_le_iff h
theorem cubic_parameter_bound : scaled_product_le_scaled_sq.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n := by
  h_arg_5829 h; ad_span_le_iff h
theorem delta_le_initial_mul_pow_two : P.Δ ≤ P.v₀ * 2 ^ P.T := by
  h_arg_5829 h; ad_span_le_iff h
theorem differential_criterion_of_chordal_bounds : 0 < P.n := by
  h_arg_5829 h; ad_span_le_iff h
theorem index_le_threshold : P.n ≤ P.T := by
  h_arg_5829 h; ad_span_le_iff h
theorem scaled_height_le_dyadic_bound : 256 * scaled_product_le_scaled_sq.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T := by
  h_arg_5829 h; ad_span_le_iff h
theorem scaled_sq_le_base_constant : 512 * scaled_product_le_scaled_sq.C ^ 2 ≤ P.C₀ := by
  h_arg_5829 h; ad_span_le_iff h
theorem scaled_product_le_constant : 256 * scaled_product_le_scaled_sq.C ^ 2 * (scaled_product_le_scaled_sq.x + 2) * (P.C₀ + scaled_product_le_scaled_sq.β) ≤ P.C₀' := by
  h_arg_5829 h; ad_span_le_iff h
theorem scaled_sum_le_degree : (P.C₀ + P.C₀' + scaled_product_le_scaled_sq.β) * P.n ≤ P.D := by
  h_arg_5829 h; ad_span_le_iff h
theorem triple_pow_le_dyadic : (P.T + P.T + P.T) ^ scaled_product_le_scaled_sq.C₂ ≤ 2 ^ (P.l + 1) := by
  refine valuation_subring_le_of_center_le ((Choice.padic_subfield_triple_sum h).pow _) (Moc_103.lie_factor_iso_scale _) ?_
  have := (Choice.lin h).l; omega
theorem weighted_card_sum_le_volume : (card P.complex_parameter_condition_1 * card (P.finite_index_data_4 k) + (P.π + (P.ThetaAdditionLaw + (P.ArithmeticProjectorData * 2 + P.skew_adjoint_of_hermitian_contraction)))) * 2 ^ (P.l + 1) ≤ P.v := by
  h_arg_5829 h; ad_span_le_iff h
theorem pow_mul_pow_le : 2 ^ (3 * P.T / 4 + scaled_product_le_scaled_sq.C₂) * 2 ^ (P.l + 1) ≤ P.v := by
  refine valuation_subring_le_of_center_le (bounded_lattice_pairs_of_mem.mul (bounded_lattice_pairs_of_mem.lie_factor_iso_scale _) (bounded_lattice_pairs_of_mem.lie_factor_iso_scale _)) (Choice.exists_uniform_valuation_bound_of_is_algebraic h).v.lo ?_
  have := (Choice.sc h).regular_level_log_bounds; elimination_of_distinct_indices h
theorem scaled_initial_volume_le_volume : scaled_product_le_scaled_sq.C₂ * P.v₀ ≤ P.v := by
  h_arg_5829 h; ad_span_le_iff h
theorem scaled_volume_le_two_pow : scaled_product_le_scaled_sq.C₂ * P.v ≤ 2 ^ P.T := by
  h_arg_5829 h; ad_span_le_iff h
theorem triple_pow_le_index : (P.T + P.T + P.T) ^ scaled_product_le_scaled_sq.C₂ ≤ P.finite_index_system_data k := by
  refine valuation_subring_le_of_center_le ((Choice.padic_subfield_triple_sum h).pow _) Choice.finite_index_local_bounds ?_
  have := (Choice.lin h).l; omega
theorem weight_sum_mul_index_le : (P.W₀ + P.OrbitChartFamily) * P.finite_index_system_data k ≤ P.v := by
  h_arg_5829 h; ad_span_le_iff h
theorem two_pow_mul_index_le : 2 ^ (3 * P.T / 4 + scaled_product_le_scaled_sq.C₂) * P.finite_index_system_data k ≤ P.v := by
  refine valuation_subring_le_of_center_le (bounded_lattice_pairs_of_mem.mul (bounded_lattice_pairs_of_mem.lie_factor_iso_scale _) (Choice.finite_index_data_bound h)) (Choice.exists_uniform_valuation_bound_of_is_algebraic h).v.lo ?_
  have := (Choice.sc h).regular_level_log_bounds; elimination_of_distinct_indices h
theorem transfer_le_scale : P.transfer_of_algebraic_independent_images ≤ P.T := by
  h_arg_5829 h; ad_span_le_iff h
theorem transfer_sq_le_pow : P.transfer_of_algebraic_independent_images ^ 2 ≤ P.z ^ scaled_product_le_scaled_sq.e' := by
  exact valuation_subring_le_of_center_le ((Choice.exists_uniform_valuation_bound_of_is_algebraic h).transfer_of_algebraic_independent_images.up.pow 2) ((Choice.exists_uniform_valuation_bound_of_is_algebraic h).z.lo.pow _) (Choice.sc h).τ
theorem constant_le_z : scaled_product_le_scaled_sq.C₃ ≤ P.z := by
  h_arg_5829 h; ad_span_le_iff h
theorem log_shift_pow_le_lambda : (Nat.log 2 P.T + 2) ^ scaled_product_le_scaled_sq.C₃ ≤ P.lam := by
  exact valuation_subring_le_of_center_le ((Choice.binary_logarithm_bound h).pow _) (Choice.exists_uniform_valuation_bound_of_is_algebraic h).lam.lo (Choice.sc h).ζ
theorem log_sq_bound_le_kt : scaled_product_le_scaled_sq.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt := by
  h_arg_5829 h; ad_span_le_iff h
theorem weighted_transfer_product_le : P.W₃ * 2 ^ (2 * P.transfer_of_algebraic_independent_images) * (P.transfer_of_algebraic_independent_images + 1) ≤ P.v := by
  refine valuation_subring_le_of_center_le (bounded_lattice_pairs_of_mem.mul (bounded_lattice_pairs_of_mem.mul (Choice.exists_uniform_valuation_bound_of_is_algebraic h).W₃.up (bounded_lattice_pairs_of_mem.lie_factor_iso_scale _)) (bounded_lattice_pairs_of_mem.add (Choice.exists_uniform_valuation_bound_of_is_algebraic h).transfer_of_algebraic_independent_images.up bounded_lattice_pairs_of_mem.tendsto_of_flat_valuation_transfer))
    (Choice.exists_uniform_valuation_bound_of_is_algebraic h).v.lo ?_
  have := (Choice.sc h).w₃; elimination_of_distinct_indices h
theorem two_pow_mul_scale_pow_le : 2 ^ (P.T / 2 + 2 * P.transfer_of_algebraic_independent_images + P.kt) * P.T ^ scaled_product_le_scaled_sq.C₃ ≤ P.v := by
  have hτ : scaled_product_le_scaled_sq.C₃ * (g.τ + 16) ≤ scaled_product_le_scaled_sq.C₃ * (2 * g.τ) := Nat.mul_le_mul_left _ (by elimination_of_distinct_indices h)
  refine valuation_subring_le_of_center_le (bounded_lattice_pairs_of_mem.mul (bounded_lattice_pairs_of_mem.lie_factor_iso_scale _) ((Choice.transpose_up h).pow _)) (Choice.exists_uniform_valuation_bound_of_is_algebraic h).v.lo ?_
  have := (Choice.sc h).regular_level_log_bounds; have := (Choice.sc h).kt; elimination_of_distinct_indices h
theorem constant_mul_initial_le : scaled_product_le_scaled_sq.C₃ * P.v₀ ≤ P.v := by
  h_arg_5829 h; ad_span_le_iff h
theorem sq_mul_lam_mul_le_two_pow : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T := by
  h_arg_5829 h; ad_span_le_iff h
theorem two_le_transfer : 2 ≤ P.transfer_of_algebraic_independent_images := by
  h_arg_5829 h; ad_span_le_iff h

end Ari_102.PolynomialEliminationData.Choice
