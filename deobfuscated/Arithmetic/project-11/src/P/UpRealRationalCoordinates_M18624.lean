module

public import P.TransposeUp_M20205

@[expose] public section

namespace Ari_102.PolynomialEliminationData.Choice
open Log_1 FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)

variable {k : subgroup_set_condition} {scaled_product_le_scaled_sq : FiniteGrowthConstants} {P : FiniteScaleParameters} {g : ArithmeticParameterTuple} (h : Choice k scaled_product_le_scaled_sq P g)
include h

theorem initial_dimension_padic_bound : bounded_lattice_pairs_of_mem P.n₁ (g.Γ + g.p + P.T + g.ν) := by
  unfold FiniteScaleParameters.n₁
  h_arg_11381 h
  ad_mem_iterate_succ h
theorem initial_dimension_subgroup_bound : Moc_103 P.n₁ (g.Γ + g.p + P.T) := by
  have : Moc_103 (0 + 3) 0 := .witt_size_bound_of_pos_imp (by omega)
  unfold FiniteScaleParameters.n₁
  h_arg_11381 h
  h_arg_7088 h
theorem secondary_y_bound : bounded_lattice_pairs_of_mem (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1) + 60 * g.ν) := by
  unfold FiniteScaleParameters.y₂
  h_arg_11381 h
  ad_mem_iterate_succ h
theorem local_subgroup_bound_for_second_coordinate : Moc_103 (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1)) := by
  have : Moc_103 (k.a * P.I₁ + 2) 0 := .witt_size_bound_of_pos_imp (by omega)
  have : Moc_103 P.q₁ 0 := .witt_size_bound_of_pos_imp (by elimination_of_distinct_indices h)
  have := Moc_103.eta_100 (2 ^ (P.l + 1))
  unfold FiniteScaleParameters.y₂
  h_arg_11381 h
  h_arg_7088 h
theorem intermediate_dimension_padic_bound : bounded_lattice_pairs_of_mem (P.finite_state_space k) (g.A₁ + g.Γ + (P.l + 1) + 10 * g.ν) := by
  unfold FiniteScaleParameters.finite_state_space
  h_arg_11381 h
  ad_mem_iterate_succ h

theorem secondary_n_bound : bounded_lattice_pairs_of_mem (P.n₂ k) (g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  have := h.secondary_y_bound
  unfold FiniteScaleParameters.n₂
  h_arg_11381 h
  ad_mem_iterate_succ h
theorem second_dimension_subgroup_bound : Moc_103 (P.n₂ k) (g.A₁ + g.Γ + (P.l + 1) + P.T₂) := by
  have := h.local_subgroup_bound_for_second_coordinate
  have : Moc_103 (P.α k + 3) 0 := .witt_size_bound_of_pos_imp (by omega)
  unfold FiniteScaleParameters.n₂
  h_arg_7088 h
theorem padic_bound_indexed_family : bounded_lattice_pairs_of_mem (P.finite_index_family_17 k) (g.A₂ + g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  have := h.secondary_n_bound
  unfold FiniteScaleParameters.finite_index_family_17
  ad_mem_iterate_succ h
theorem auxiliary_dimension_padic_bound : bounded_lattice_pairs_of_mem (P.differential_system_finite_index_family k) (g.A₂ + P.I₂ + g.α₀ + P.l₂) := by
  unfold FiniteScaleParameters.differential_system_finite_index_family
  h_arg_11381 h
  ad_mem_iterate_succ h
theorem second_denominator_bound : bounded_lattice_pairs_of_mem (P.q₂ k) (g.A₂ + P.I₂ + g.ν) := by
  unfold FiniteScaleParameters.q₂
  h_arg_11381 h
  ad_mem_iterate_succ h
theorem padic_bound_finite_family : bounded_lattice_pairs_of_mem (P.finite_family_1 k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 4 * g.ν) := by
  have := h.card_index_set_bound
  unfold FiniteScaleParameters.finite_family_1
  ad_mem_iterate_succ h
theorem finite_index_data_bound : bounded_lattice_pairs_of_mem (P.finite_index_system_data k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 5 * g.ν) := by
  have := h.padic_bound_finite_family
  have := h.padic_bound_indexed_family
  unfold FiniteScaleParameters.finite_index_system_data
  ad_mem_iterate_succ h
omit h in
theorem finite_index_local_bounds : Moc_103 (P.finite_index_system_data k) (P.l + 1) := by
  unfold FiniteScaleParameters.finite_index_system_data FiniteScaleParameters.finite_family_1
  exact index_card_subgroup_bound.hei_100 ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (Nat.le_add_left ..))
theorem finite_index_multiplier_bound : bounded_lattice_pairs_of_mem (eta_100 (P.finite_index_system_data k)) (3 * g.ν) := h.finite_index_data_bound.eta_100 (h.small (by elimination_of_distinct_indices h))
theorem unextended_vanishing_bound : bounded_lattice_pairs_of_mem (P.hom_100 k false) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.ζ + 12 * g.ν) := by
  have := h.second_denominator_bound; have := h.padic_bound_indexed_family; have := h.auxiliary_cardinality_bound; have := h.padic_bound_finite_family
  simp only [FiniteScaleParameters.hom_100, FiniteScaleParameters.linear_independence_field_intersection, Bool.cond_false]
  h_arg_11381 h
  ad_mem_iterate_succ h
theorem extended_vanishing_bound : bounded_lattice_pairs_of_mem (P.hom_100 k true) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.A₂ + P.I₂ + g.ζ + 12 * g.ν) := by
  have := h.second_denominator_bound; have := h.padic_bound_indexed_family; have := h.auxiliary_cardinality_bound; have := h.padic_bound_finite_family
  simp only [FiniteScaleParameters.hom_100, FiniteScaleParameters.linear_independence_field_intersection, Bool.cond_true]
  h_arg_11381 h
  ad_mem_iterate_succ h
theorem finite_index_family_bound : bounded_lattice_pairs_of_mem P.finite_index_family_1 (g.w₀ + 2 * g.A₁ + 2 * (P.l + 1) + P.I₂ + 2 * g.ζ + 1) := by
  unfold FiniteScaleParameters.finite_index_family_1
  h_arg_11381 h
  ad_mem_iterate_succ h
theorem cartier_evaluation_on_open : bounded_lattice_pairs_of_mem (P.sum_mul_map_sub_sum k) (g.Ω + g.ζ + 3 * g.ν) := by
  have := h.card_complex_parameters_bound; have := h.index_family_cardinality_bound
  unfold FiniteScaleParameters.sum_mul_map_sub_sum
  ad_mem_iterate_succ h

macro "h_arg_5829 " h:ident : tactic => `(tactic|
  (h_arg_11381 $h
   have := Choice.index_family_cardinality_bound $h; have := Choice.card_auxiliary_set_bound $h; have := Choice.card_index_set_bound $h; have := Choice.auxiliary_cardinality_bound $h
   have := Choice.card_complex_parameters_bound $h; have := Choice.initial_dimension_padic_bound $h; have := Choice.initial_dimension_subgroup_bound $h; have := Choice.secondary_y_bound $h
   have := Choice.local_subgroup_bound_for_second_coordinate $h; have := Choice.intermediate_dimension_padic_bound $h; have := Choice.secondary_n_bound $h; have := Choice.second_dimension_subgroup_bound $h
   have := Choice.padic_bound_indexed_family $h; have := Choice.auxiliary_dimension_padic_bound $h; have := Choice.second_denominator_bound $h; have := Choice.padic_bound_finite_family $h
   have := Choice.finite_index_data_bound $h; have := Choice.finite_index_family_bound $h; have := Choice.cartier_evaluation_on_open $h))

theorem second_stage_size_bound : bounded_lattice_pairs_of_mem (P.p₂ k).s (g.Ω + 3 * g.ζ) := by
  have := h.unextended_vanishing_bound; have := h.extended_vanishing_bound
  simp only [FiniteScaleParameters.p₂]
  h_arg_5829 h
  ad_mem_iterate_succ h
theorem second_stage_alpha_bound : bounded_lattice_pairs_of_mem (P.p₂ k).α (g.w₀ + 8 * g.τ) := by
  simp only [FiniteScaleParameters.p₂]
  h_arg_5829 h
  ad_mem_iterate_succ h
theorem secondary_support_bound : bounded_lattice_pairs_of_mem (P.p₂ k).S (g.Ω + 3 * g.ζ) := by
  simp only [FiniteScaleParameters.p₂]
  h_arg_5829 h
  ad_mem_iterate_succ h
theorem preliminary_coefficient_bound : bounded_lattice_pairs_of_mem (P.pre k).cm (g.Ω + 4 * g.ζ) := by
  change bounded_lattice_pairs_of_mem (0 + (0 + P.finite_index_family_1 * P.transfer_of_algebraic_independent_images)) _
  h_arg_5829 h
  ad_mem_iterate_succ h
theorem preliminary_size_bound : bounded_lattice_pairs_of_mem (P.pre k).s (g.Ω + 4 * g.ζ) := by
  have := h.second_stage_size_bound
  change bounded_lattice_pairs_of_mem (P.sum_mul_map_sub_sum k + ((P.p₂ k).s + 10 * (P.finite_index_family_1 * P.transfer_of_algebraic_independent_images + 1))) _
  h_arg_5829 h
  ad_mem_iterate_succ h
theorem preliminary_alpha_bound : bounded_lattice_pairs_of_mem (P.pre k).α (g.w₀ + 9 * g.τ) := by
  have := h.second_stage_alpha_bound
  change bounded_lattice_pairs_of_mem (0 + ((P.p₂ k).α + 0)) _
  ad_mem_iterate_succ h
theorem padic_bound_preliminary_family : bounded_lattice_pairs_of_mem (P.pre k).S (g.Ω + 4 * g.ζ) := by
  have := h.secondary_support_bound
  change bounded_lattice_pairs_of_mem (P.sum_mul_map_sub_sum k + ((P.p₂ k).S + (P.finite_index_family_1 * P.transfer_of_algebraic_independent_images + 1))) _
  h_arg_5829 h
  ad_mem_iterate_succ h

theorem scaled_parameter_bound : bounded_lattice_pairs_of_mem (P.p k scaled_product_le_scaled_sq).f670928 (g.ζ + g.ν) := by
  change bounded_lattice_pairs_of_mem (3 * P.Ari_100 + 0 + (3 * P.Ari_100 + 0 + P.lam) + 0) _
  h_arg_11381 h
  ad_mem_iterate_succ h
theorem configuration_cm_bound : bounded_lattice_pairs_of_mem (P.p k scaled_product_le_scaled_sq).cm (g.Ω + 8 * g.ζ + 2 * g.ν) := by
  have := h.padic_bound_preliminary_family; have := h.preliminary_coefficient_bound; have := h.finite_index_multiplier_bound
  change bounded_lattice_pairs_of_mem (scaled_product_le_scaled_sq.C₂ * scaled_product_le_scaled_sq.K * P.Ari_100 * P.v * eta_100 (2 ^ (P.l + 1)) + 0 + (scaled_product_le_scaled_sq.C₂ * scaled_product_le_scaled_sq.K * P.Ari_100 * P.v * eta_100 (P.finite_index_system_data k) + 0 +
    P.z ^ 2 * P.lam * scaled_product_le_scaled_sq.K * P.v) + ((P.pre k).S + (P.pre k).cm)) _
  h_arg_11381 h
  ad_mem_iterate_succ h
theorem scaled_size_bound : bounded_lattice_pairs_of_mem (P.p k scaled_product_le_scaled_sq).s (g.Ω + 156 * g.ζ + 2 * g.ν) := by
  have := h.padic_bound_preliminary_family; have := h.preliminary_size_bound; have := h.finite_index_multiplier_bound
  change bounded_lattice_pairs_of_mem (scaled_product_le_scaled_sq.C₂ * scaled_product_le_scaled_sq.K * P.Ari_100 * P.v * eta_100 (2 ^ (P.l + 1)) + 0 + (scaled_product_le_scaled_sq.C₂ * scaled_product_le_scaled_sq.K * P.Ari_100 * P.v * eta_100 (P.finite_index_system_data k) + 0 +
    P.z ^ 2 * P.lam * scaled_product_le_scaled_sq.K * P.v * (P.kt + 1) ^ 2) + ((P.pre k).s + (P.pre k).S)) _
  h_arg_11381 h
  ad_mem_iterate_succ h
theorem configuration_alpha_bound : bounded_lattice_pairs_of_mem (P.p k scaled_product_le_scaled_sq).α (g.p + 12 * g.τ) := by
  have := h.preliminary_alpha_bound
  have : bounded_lattice_pairs_of_mem (P.v / 2 ^ (P.l + 1)) (g.p + 5 * g.ζ) := (h.exists_uniform_valuation_bound_of_is_algebraic.v.up.hol_100 (.lie_factor_iso_scale _)).mono (by elimination_of_distinct_indices h)
  have : bounded_lattice_pairs_of_mem (P.v / P.finite_index_system_data k) (g.p + 5 * g.ζ) := (h.exists_uniform_valuation_bound_of_is_algebraic.v.up.hol_100 finite_index_local_bounds).mono (by elimination_of_distinct_indices h)
  change bounded_lattice_pairs_of_mem (0 + P.v / 2 ^ (P.l + 1) * (P.T + P.T + P.T) ^ 11 + (0 + P.v / P.finite_index_system_data k * (P.T + P.T + P.T) ^ 11 + 0) +
    (P.pre k).α) _
  h_arg_11381 h
  ad_mem_iterate_succ h
theorem scaled_total_size_bound : bounded_lattice_pairs_of_mem (P.p k scaled_product_le_scaled_sq).S (g.Ω + 9 * g.ζ) := by
  change bounded_lattice_pairs_of_mem (scaled_product_le_scaled_sq.C₂ * P.Ari_100 * P.v + 0 + (scaled_product_le_scaled_sq.C₂ * P.Ari_100 * P.v + 0 + P.z ^ 2 * P.lam * P.v) + 0) _
  h_arg_11381 h
  ad_mem_iterate_succ h

theorem finite_configuration_bound : bounded_lattice_pairs_of_mem (P.finite_configuration_data k) (10 * g.ζ + 3 * g.ν) := by
  unfold FiniteScaleParameters.finite_configuration_data FiniteScaleParameters.i₁ FiniteScaleParameters.k₁
  h_arg_11381 h
  ad_mem_iterate_succ h
theorem up_real_rational_coordinates : bounded_lattice_pairs_of_mem (P.r k scaled_product_le_scaled_sq) (12 * g.ζ) := by
  have := h.finite_configuration_bound; have := h.scaled_parameter_bound
  unfold FiniteScaleParameters.r
  h_arg_11381 h
  ad_mem_iterate_succ h

end Ari_102.PolynomialEliminationData.Choice
