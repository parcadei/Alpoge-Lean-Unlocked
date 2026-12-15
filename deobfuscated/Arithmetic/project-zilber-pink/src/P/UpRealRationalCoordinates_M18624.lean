module
public import P.TransposeUp_M20205
import P.BilinearOperationBound_M90471

@[expose] public section

namespace Ari_102.PolynomialEliminationData.Choice
open Log_1 FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)

variable {k : subgroup_set_condition} {scaled_product_le_scaled_sq : FiniteGrowthConstants} {P : FiniteScaleParameters} {g : ArithmeticParameterTuple} (h : Choice k scaled_product_le_scaled_sq P g)
include h

theorem initial_dimension_padic_bound : bounded_lattice_pairs_of_mem P.n₁ (g.Γ + g.p + P.T + g.ν) := by
  unfold FiniteScaleParameters.n₁; h_arg_11381 h; ad_mem_iterate_succ h
theorem initial_dimension_subgroup_bound : Moc_103 P.n₁ (g.Γ + g.p + P.T) := by
  unfold FiniteScaleParameters.n₁; h_arg_11381 h
  have : Moc_103 (0 + 3) 0 := Moc_103.witt_size_bound_of_pos_imp (by omega)
  h_arg_7088 h
theorem secondary_y_bound : bounded_lattice_pairs_of_mem (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1) + 60 * g.ν) := by
  unfold FiniteScaleParameters.y₂; h_arg_11381 h; ad_mem_iterate_succ h
theorem local_subgroup_bound_for_second_coordinate : Moc_103 (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1)) := by
  unfold FiniteScaleParameters.y₂; h_arg_11381 h
  have := Moc_103.eta_100 (2 ^ (P.l + 1))
  have : Moc_103 (k.a * P.I₁ + 2) 0 := Moc_103.witt_size_bound_of_pos_imp (by omega)
  have : Moc_103 P.q₁ 0 := Moc_103.witt_size_bound_of_pos_imp (by have := h.lin.q₁; have := h.sc.regular_level_log_bounds; omega)
  h_arg_7088 h
theorem intermediate_dimension_padic_bound : bounded_lattice_pairs_of_mem (P.finite_state_space k) (g.A₁ + g.Γ + (P.l + 1) + 10 * g.ν) := by
  unfold FiniteScaleParameters.finite_state_space; h_arg_11381 h; ad_mem_iterate_succ h

theorem secondary_n_bound : bounded_lattice_pairs_of_mem (P.n₂ k) (g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  unfold FiniteScaleParameters.n₂; h_arg_11381 h; have := secondary_y_bound h; ad_mem_iterate_succ h
theorem second_dimension_subgroup_bound : Moc_103 (P.n₂ k) (g.A₁ + g.Γ + (P.l + 1) + P.T₂) := by
  unfold FiniteScaleParameters.n₂; h_arg_11381 h
  have := local_subgroup_bound_for_second_coordinate h
  have : Moc_103 (P.α k + 3) 0 := Moc_103.witt_size_bound_of_pos_imp (by omega)
  h_arg_7088 h
theorem padic_bound_indexed_family : bounded_lattice_pairs_of_mem (P.finite_index_family_17 k) (g.A₂ + g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  unfold FiniteScaleParameters.finite_index_family_17; h_arg_11381 h; have := secondary_n_bound h; ad_mem_iterate_succ h
theorem auxiliary_dimension_padic_bound : bounded_lattice_pairs_of_mem (P.differential_system_finite_index_family k) (g.A₂ + P.I₂ + g.α₀ + P.l₂) := by
  unfold FiniteScaleParameters.differential_system_finite_index_family; h_arg_11381 h; ad_mem_iterate_succ h
theorem second_denominator_bound : bounded_lattice_pairs_of_mem (P.q₂ k) (g.A₂ + P.I₂ + g.ν) := by
  unfold FiniteScaleParameters.q₂; h_arg_11381 h; ad_mem_iterate_succ h
theorem padic_bound_finite_family : bounded_lattice_pairs_of_mem (P.finite_family_1 k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 4 * g.ν) := by
  unfold FiniteScaleParameters.finite_family_1; h_arg_11381 h; have := card_index_set_bound h; ad_mem_iterate_succ h
theorem finite_index_data_bound : bounded_lattice_pairs_of_mem (P.finite_index_system_data k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 5 * g.ν) := by
  unfold FiniteScaleParameters.finite_index_system_data; h_arg_11381 h; have := padic_bound_finite_family h; have := padic_bound_indexed_family h; ad_mem_iterate_succ h
omit h in
theorem finite_index_local_bounds : Moc_103 (P.finite_index_system_data k) (P.l + 1) := by
  unfold FiniteScaleParameters.finite_index_system_data FiniteScaleParameters.finite_family_1
  exact Moc_103.hei_100 (Moc_103.hei_100 index_card_subgroup_bound (Nat.le_mul_of_pos_left _ (by positivity))) (Nat.le_add_left _ _)
theorem finite_index_multiplier_bound : bounded_lattice_pairs_of_mem (eta_100 (P.finite_index_system_data k)) (3 * g.ν) := by
  exact bounded_lattice_pairs_of_mem.eta_100 (finite_index_data_bound h) (small h (by elimination_of_distinct_indices h))
theorem unextended_vanishing_bound : bounded_lattice_pairs_of_mem (P.hom_100 k false) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.ζ + 12 * g.ν) := by
  simp only [FiniteScaleParameters.hom_100, FiniteScaleParameters.linear_independence_field_intersection, cond]; h_arg_11381 h
  have := second_denominator_bound h; have := padic_bound_indexed_family h; have := auxiliary_cardinality_bound h; have := padic_bound_finite_family h
  ad_mem_iterate_succ h
theorem extended_vanishing_bound : bounded_lattice_pairs_of_mem (P.hom_100 k true) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.A₂ + P.I₂ + g.ζ + 12 * g.ν) := by
  simp only [FiniteScaleParameters.hom_100, FiniteScaleParameters.linear_independence_field_intersection, cond]; h_arg_11381 h
  have := second_denominator_bound h; have := padic_bound_indexed_family h; have := auxiliary_cardinality_bound h; have := padic_bound_finite_family h
  ad_mem_iterate_succ h
theorem finite_index_family_bound : bounded_lattice_pairs_of_mem P.finite_index_family_1 (g.w₀ + 2 * g.A₁ + 2 * (P.l + 1) + P.I₂ + 2 * g.ζ + 1) := by
  unfold FiniteScaleParameters.finite_index_family_1; h_arg_11381 h; ad_mem_iterate_succ h
theorem cartier_evaluation_on_open : bounded_lattice_pairs_of_mem (P.sum_mul_map_sub_sum k) (g.Ω + g.ζ + 3 * g.ν) := by
  unfold FiniteScaleParameters.sum_mul_map_sub_sum; h_arg_11381 h; have := card_complex_parameters_bound h; have := index_family_cardinality_bound h; ad_mem_iterate_succ h

macro "h_arg_5829 " h:ident : tactic => `(tactic|
  (h_arg_11381 $h
   have := Choice.index_family_cardinality_bound $h; have := Choice.card_auxiliary_set_bound $h; have := Choice.card_index_set_bound $h; have := Choice.auxiliary_cardinality_bound $h
   have := Choice.card_complex_parameters_bound $h; have := Choice.initial_dimension_padic_bound $h; have := Choice.initial_dimension_subgroup_bound $h; have := Choice.secondary_y_bound $h
   have := Choice.local_subgroup_bound_for_second_coordinate $h; have := Choice.intermediate_dimension_padic_bound $h; have := Choice.secondary_n_bound $h; have := Choice.second_dimension_subgroup_bound $h
   have := Choice.padic_bound_indexed_family $h; have := Choice.auxiliary_dimension_padic_bound $h; have := Choice.second_denominator_bound $h; have := Choice.padic_bound_finite_family $h
   have := Choice.finite_index_data_bound $h; have := Choice.finite_index_family_bound $h; have := Choice.cartier_evaluation_on_open $h))

theorem second_stage_size_bound : bounded_lattice_pairs_of_mem (P.p₂ k).s (g.Ω + 3 * g.ζ) := by
  simp only [FiniteScaleParameters.p₂]; h_arg_5829 h; have := unextended_vanishing_bound h; have := extended_vanishing_bound h; ad_mem_iterate_succ h
theorem second_stage_alpha_bound : bounded_lattice_pairs_of_mem (P.p₂ k).α (g.w₀ + 8 * g.τ) := by
  simp only [FiniteScaleParameters.p₂]; h_arg_5829 h; ad_mem_iterate_succ h
theorem secondary_support_bound : bounded_lattice_pairs_of_mem (P.p₂ k).S (g.Ω + 3 * g.ζ) := by
  simp only [FiniteScaleParameters.p₂]; h_arg_5829 h; ad_mem_iterate_succ h
theorem preliminary_coefficient_bound : bounded_lattice_pairs_of_mem (P.pre k).cm (g.Ω + 4 * g.ζ) := by
  simp only [FiniteScaleParameters.pre, FiniteScaleParameters.p₁, FiniteScaleParameters.p₂, FiniteScaleParameters.p₃, FiniteFamily_1.cm_add]; h_arg_5829 h; ad_mem_iterate_succ h
theorem preliminary_size_bound : bounded_lattice_pairs_of_mem (P.pre k).s (g.Ω + 4 * g.ζ) := by
  simp only [FiniteScaleParameters.pre, FiniteScaleParameters.p₁, FiniteScaleParameters.p₃, FiniteFamily_1.lower_sum_add]; h_arg_5829 h; have := second_stage_size_bound h; ad_mem_iterate_succ h
theorem preliminary_alpha_bound : bounded_lattice_pairs_of_mem (P.pre k).α (g.w₀ + 9 * g.τ) := by
  simp only [FiniteScaleParameters.pre, FiniteScaleParameters.p₁, FiniteScaleParameters.p₃, FiniteFamily_1.alpha_add]; h_arg_5829 h; have := second_stage_alpha_bound h; ad_mem_iterate_succ h
theorem padic_bound_preliminary_family : bounded_lattice_pairs_of_mem (P.pre k).S (g.Ω + 4 * g.ζ) := by
  simp only [FiniteScaleParameters.pre, FiniteScaleParameters.p₁, FiniteScaleParameters.p₃, FiniteFamily_1.upper_sum_add]; h_arg_5829 h; have := secondary_support_bound h; ad_mem_iterate_succ h

theorem scaled_parameter_bound : bounded_lattice_pairs_of_mem (P.p k scaled_product_le_scaled_sq).f670928 (g.ζ + g.ν) := by
  simp only [FiniteScaleParameters.p, FiniteScaleParameters.uniform_arithmetic_bounds, FiniteScaleParameters.filtration_height_data, FiniteScaleParameters.valuation_det_le_of_span, counting_parameters, FiniteFamily_1.component_add]; h_arg_5829 h; ad_mem_iterate_succ h
theorem configuration_cm_bound : bounded_lattice_pairs_of_mem (P.p k scaled_product_le_scaled_sq).cm (g.Ω + 8 * g.ζ + 2 * g.ν) := by
  simp only [FiniteScaleParameters.p, FiniteScaleParameters.uniform_arithmetic_bounds, FiniteScaleParameters.filtration_height_data, FiniteScaleParameters.valuation_det_le_of_span, counting_parameters, FiniteFamily_1.cm_add]; h_arg_5829 h
  have := padic_bound_preliminary_family h; have := preliminary_coefficient_bound h; have := finite_index_multiplier_bound h
  ad_mem_iterate_succ h
theorem scaled_size_bound : bounded_lattice_pairs_of_mem (P.p k scaled_product_le_scaled_sq).s (g.Ω + 156 * g.ζ + 2 * g.ν) := by
  simp only [FiniteScaleParameters.p, FiniteScaleParameters.uniform_arithmetic_bounds, FiniteScaleParameters.filtration_height_data, FiniteScaleParameters.valuation_det_le_of_span, counting_parameters, FiniteFamily_1.lower_sum_add]; h_arg_5829 h
  have := padic_bound_preliminary_family h; have := preliminary_size_bound h; have := finite_index_multiplier_bound h
  ad_mem_iterate_succ h
theorem configuration_alpha_bound : bounded_lattice_pairs_of_mem (P.p k scaled_product_le_scaled_sq).α (g.p + 12 * g.τ) := by
  have a₁ : bounded_lattice_pairs_of_mem (P.v / 2 ^ (P.l + 1)) (g.p + 5 * g.ζ) :=
    (h.exists_uniform_valuation_bound_of_is_algebraic.v.up.hol_100 (Moc_103.lie_factor_iso_scale _)).mono (by elimination_of_distinct_indices h)
  have a₂ : bounded_lattice_pairs_of_mem (P.v / P.finite_index_system_data k) (g.p + 5 * g.ζ) := (h.exists_uniform_valuation_bound_of_is_algebraic.v.up.hol_100 finite_index_local_bounds).mono (by elimination_of_distinct_indices h)
  simp only [FiniteScaleParameters.p, FiniteScaleParameters.uniform_arithmetic_bounds, FiniteScaleParameters.filtration_height_data, FiniteScaleParameters.valuation_det_le_of_span, counting_parameters, FiniteFamily_1.alpha_add]; h_arg_5829 h
  have := preliminary_alpha_bound h
  ad_mem_iterate_succ h
theorem scaled_total_size_bound : bounded_lattice_pairs_of_mem (P.p k scaled_product_le_scaled_sq).S (g.Ω + 9 * g.ζ) := by
  simp only [FiniteScaleParameters.p, FiniteScaleParameters.uniform_arithmetic_bounds, FiniteScaleParameters.filtration_height_data, FiniteScaleParameters.valuation_det_le_of_span, counting_parameters, FiniteFamily_1.upper_sum_add]; h_arg_5829 h; ad_mem_iterate_succ h

theorem finite_configuration_bound : bounded_lattice_pairs_of_mem (P.finite_configuration_data k) (10 * g.ζ + 3 * g.ν) := by
  unfold FiniteScaleParameters.finite_configuration_data FiniteScaleParameters.i₁ FiniteScaleParameters.k₁; h_arg_5829 h; ad_mem_iterate_succ h
theorem up_real_rational_coordinates : bounded_lattice_pairs_of_mem (P.r k scaled_product_le_scaled_sq) (12 * g.ζ) := by
  unfold FiniteScaleParameters.r; h_arg_5829 h; have := finite_configuration_bound h; have := scaled_parameter_bound h; ad_mem_iterate_succ h

end Ari_102.PolynomialEliminationData.Choice
