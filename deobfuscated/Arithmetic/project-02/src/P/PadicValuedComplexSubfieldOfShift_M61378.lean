module

public import P.EventuallyReduceMulSpanPow_M71162

@[expose] public section

namespace Ari_102.PolynomialEliminationData.Choice
open Log_1 FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)

variable {k : subgroup_set_condition} {scaled_product_le_scaled_sq : FiniteGrowthConstants} {P : FiniteScaleParameters} {g : ArithmeticParameterTuple} (h : Choice k scaled_product_le_scaled_sq P g)
include h

section
variable (ε ψ cn)

theorem integer_index_card_bound : bounded_lattice_pairs_of_mem (card (P.modular_coordinate_reindexing k ε ψ cn).integer_index) (P.b + g.p) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact h.exists_uniform_valuation_bound_of_is_algebraic.H.up.mul h.exists_uniform_valuation_bound_of_is_algebraic.π.up
theorem padic_valued_complex_subfield_of_reindexing : bounded_lattice_pairs_of_mem (card (P.modular_coordinate_reindexing k ε ψ cn).finite_family_3) (g.R + 2) := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  change bounded_lattice_pairs_of_mem (P.ThetaAdditionLaw + (P.ArithmeticProjectorData + P.skew_adjoint_of_hermitian_contraction)) _
  h_arg_7682 h
  ad_mem_iterate_succ h
omit h in
theorem reindexed_auxiliary_height_eq : card (P.modular_coordinate_reindexing k ε ψ cn).AuxiliaryHypotheses = P.H * (P.π * 2 ^ P.l) := by simp
theorem auxiliary_card_bound : bounded_lattice_pairs_of_mem (card (P.modular_coordinate_reindexing k ε ψ cn).AuxiliaryHypotheses) (g.Ω + 10 * g.ζ) := by
  rw [reindexed_auxiliary_height_eq]
  h_arg_11381 h
  ad_mem_iterate_succ h
theorem auxiliary_card_refined_bound : Moc_103 (card (P.modular_coordinate_reindexing k ε ψ cn).AuxiliaryHypotheses) (g.Ω + 9 * g.ζ + g.ν) := by
  have : Moc_103 P.H (P.b - 1) := by
    have e : P.H + 1 = 2 ^ (P.b - 1) * 2 := by rw [h.exists_uniform_valuation_bound_of_is_algebraic.H, ← pow_succ, Nat.sub_add_cancel (by elimination_of_distinct_indices h)]
    have := Nat.two_pow_pos (P.b - 1)
    unfold Moc_103
    omega
  rw [reindexed_auxiliary_height_eq]
  h_arg_7682 h
  h_arg_7088 h
theorem valuation_card_bound : bounded_lattice_pairs_of_mem (card (P.modular_coordinate_reindexing k ε ψ cn).PadicComplexValuation) (g.Ω + 11 * g.ζ) := by
  have e : card (P.modular_coordinate_reindexing k ε ψ cn).PadicComplexValuation = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.skew_adjoint_of_hermitian_contraction) := by simp
  rw [e]
  h_arg_7682 h
  ad_mem_iterate_succ h
theorem derivative_denominator_card_bound : bounded_lattice_pairs_of_mem (card (P.modular_coordinate_reindexing k ε ψ cn).has_scaled_derivative_denominators) (g.p + 2 * g.τ) := by
  have e : card (P.modular_coordinate_reindexing k ε ψ cn).has_scaled_derivative_denominators = card P.complex_parameter_condition_1 * card (P.minimal_pole_at_shifted_level k) +
      (card P.complex_parameter_condition_1 * card (P.finite_index_data_4 k) + (P.π + (P.ThetaAdditionLaw + (P.ArithmeticProjectorData * 2 + P.skew_adjoint_of_hermitian_contraction)))) * (2 + (P.T + P.T)) := by
    simp only [Fintype.card_sum, Fintype.card_prod P.complex_parameter_condition_1, Fintype.card_prod (P.modular_coordinate_reindexing k ε ψ cn).complex_scalar_tuple_condition,
      Fintype.card_prod (Fin P.ArithmeticProjectorData), Fintype.card_fin, Fintype.card_bool]
  rw [e]
  h_arg_5829 h
  ad_mem_iterate_succ h
end

omit h in
theorem configuration_size_lt_rank : P.finite_configuration_data k < P.r k scaled_product_le_scaled_sq := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right ..)

omit h in
theorem generating_system_height_eventually_eq {j : ℕ} (hj : P.finite_configuration_data k ≤ j) : (P.DifferentialGeneratingSystem k).H j = P.h := by
  have : P.i₁ k ≤ P.finite_configuration_data k := Nat.le_add_right ..
  simp only [FiniteScaleParameters.DifferentialGeneratingSystem]
  split_ifs <;> omega

theorem generator_height_lt_two_pow (j : ℕ) : (P.DifferentialGeneratingSystem k).H j < 2 ^ P.w := by
  simp only [FiniteScaleParameters.DifferentialGeneratingSystem]
  h_arg_11381 h
  split_ifs <;> ad_span_le_iff h

omit h in
theorem abs_last_coordinate_le_two_pow (d : ℕ) (v : Fin (d + 1) → F) : |(leading_sign_degree d v).2| ≤ ((2 ^ d : ℕ) : ℤ) := by
  have : (Comp.integral_field_realization_norm_of_coords v : ℤ) < 2 ^ (d + 1) := by exact_mod_cast Comp.binary_encoding_lt_two_pow v
  rw [leading_sign_degree, abs_le]
  push_cast
  omega

theorem affine_relation_system_at_zero {φ} (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : (P.sub_mem_iff_valuation_lt k scaled_product_le_scaled_sq φ).AffineRelationSystem P.D 0 (P.r k scaled_product_le_scaled_sq) :=
  (Val.signed_function_satisfies_affine_relations hφ (Nat.zero_le _) le_rfl).pol_100
    (Val.signed_function_satisfies_affine_relations (fun v => h.exists_uniform_valuation_bound_of_is_algebraic.D ▸ abs_last_coordinate_le_two_pow P.d v) le_rfl ((Nat.zero_add _).trans_le configuration_size_lt_rank))

theorem affine_coefficient_le_two_pow (φ) : card (P.sub_mem_iff_valuation_lt k scaled_product_le_scaled_sq φ).WeightedColumnData * 2 ^ (P.sub_mem_iff_valuation_lt k scaled_product_le_scaled_sq φ).a ≤ 2 ^ P.map_polynomial_family_comp := by
  have finite_permutation_filtration_bound : card (P.sub_mem_iff_valuation_lt k scaled_product_le_scaled_sq φ).WeightedColumnData = P.r k scaled_product_le_scaled_sq := by
    change card (Fin ((P.H + 1) * (P.p k scaled_product_le_scaled_sq).f670928) ⊕ Fin (P.finite_configuration_data k + 1)) = _
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_comm, FiniteScaleParameters.r]
  refine valuation_subring_le_of_center_le ((finite_permutation_filtration_bound ▸ h.up_real_rational_coordinates).mul (.lie_factor_iso_scale _)) (.lie_factor_iso_scale _) ?_
  change 12 * g.ζ + (8 * P.n + 8 + (P.d + 1)) ≤ _
  rw [h.lin.map_polynomial_family_comp]
  h_arg_7682 h
  ad_span_le_iff h

theorem padic_valued_complex_subfield_of_shift : bounded_lattice_pairs_of_mem (P.h / P.D) (g.Ω + P.T) := (h.padic_valued_complex_subfield_bound.hol_100 h.exists_uniform_valuation_bound_of_is_algebraic.D.lo).mono (by elimination_of_distinct_indices h)
theorem padic_bound_zeta_multiple : bounded_lattice_pairs_of_mem P.map_polynomial_family_comp (74 * g.ζ) := h.lin.map_polynomial_family_comp ▸ h.exists_uniform_valuation_bound_of_is_algebraic.kt.up
theorem padic_bound_period_matrix : bounded_lattice_pairs_of_mem (2 ^ P.map_polynomial_family_comp) g.Ω := (bounded_lattice_pairs_of_mem.lie_factor_iso_scale _).mono (by have := h.sc.kt; elimination_of_distinct_indices h)
theorem padic_subfield_bound : bounded_lattice_pairs_of_mem P.w (g.τ + g.ν) := by
  rw [h.lin.w]
  h_arg_11381 h
  ad_mem_iterate_succ h

section
variable (ε ψ cn)

local macro "h_arg_1794" : tactic => `(tactic|
  (h_arg_5829 h
   have := h.integer_index_card_bound ε ψ cn; have := h.padic_valued_complex_subfield_of_reindexing ε ψ cn; have := h.auxiliary_card_bound ε ψ cn; have := h.valuation_card_bound ε ψ cn
   have := h.derivative_denominator_card_bound ε ψ cn; have := h.padic_valued_complex_subfield_of_shift; have := h.padic_bound_zeta_multiple; have := h.padic_bound_period_matrix; have := h.padic_subfield_bound
   have := h.padic_bound_preliminary_family; have := h.preliminary_coefficient_bound; have := h.configuration_cm_bound; have := h.scaled_size_bound; have := h.configuration_alpha_bound; have := h.up_real_rational_coordinates))

theorem integer_index_quintic_bound : (P.k₀ + (P.H + 1) * (card (P.modular_coordinate_reindexing k ε ψ cn).has_scaled_derivative_denominators + 1) +
    (k.cp * P.q ^ 2 + 1) * (card (P.modular_coordinate_reindexing k ε ψ cn).integer_index + 1)) * P.T ^ 5 ≤ P.definable_exists_of_reindexing := by
  h_arg_1794
  ad_span_le_iff h
theorem auxiliary_card_lower_bound : (P.p k scaled_product_le_scaled_sq).S ≤ card (P.modular_coordinate_reindexing k ε ψ cn).AuxiliaryHypotheses := valuation_subring_le_of_center_le h.scaled_total_size_bound (h.auxiliary_card_refined_bound ε ψ cn) (by omega)
theorem weighted_index_card_bound : 20 * P.definable_exists_of_reindexing * P.T ^ 4 + (P.H + 1) * ((P.p k scaled_product_le_scaled_sq).s + card (P.modular_coordinate_reindexing k ε ψ cn).AuxiliaryHypotheses) +
    10 ^ 4 * 2 ^ P.l * ((k.cp * P.q ^ 2 + P.l + P.H + 2) * card (P.modular_coordinate_reindexing k ε ψ cn).integer_index +
      (P.l + 2) * card (P.modular_coordinate_reindexing k ε ψ cn).finite_family_3) ≤ P.complex_transform := by
  h_arg_1794
  ad_span_le_iff h
theorem exponential_error_lt_two_pow : (10 ^ 5 * (P.complex_transform + 2 ^ P.map_polynomial_family_comp) * (P.map_polynomial_family_comp + 1) ^ 3 + 1) * 2 ^ (P.map_polynomial_family_comp + P.T) + P.D < 2 ^ P.w := by
  have kt := h.sc.kt
  have := h.padic_bound_zeta_multiple; have := h.padic_bound_period_matrix
  h_arg_7682 h
  apply valuation_lt_one_of_tendsto_zero
  · h_arg_9021
  · h_arg_12907
  · clear * - h kt
    elimination_of_distinct_indices h
theorem exists_bounded_split_parameters : 10 ^ 7 * (10 ^ 5 * (P.complex_transform + 2 ^ P.map_polynomial_family_comp) * (P.map_polynomial_family_comp + 1) ^ 4 +
    P.r k scaled_product_le_scaled_sq * (P.T + P.r k scaled_product_le_scaled_sq + 1) * (P.w + P.r k scaled_product_le_scaled_sq + 1) + P.h₀ + card (P.modular_coordinate_reindexing k ε ψ cn).PadicComplexValuation + P.T) ≤ P.y := by
  h_arg_1794
  ad_span_le_iff h
theorem alpha_add_threshold_bound : 3 * P.definable_exists_of_reindexing * P.T ^ 2 + (P.H + 1) * (P.p k scaled_product_le_scaled_sq).α + P.T ≤ 2 ^ (P.l + 1) * P.skew_adjoint_of_hermitian_contraction := by
  have := h.configuration_alpha_bound
  h_arg_11381 h
  ad_span_le_iff h
theorem height_div_degree_add_one_le : P.h / P.D + 1 ≤ P.c₁ := valuation_subring_le_of_center_le (h.padic_valued_complex_subfield_of_shift.add .tendsto_of_flat_valuation_transfer) h.exists_uniform_valuation_bound_of_is_algebraic.c₁.lo (by elimination_of_distinct_indices h)
theorem scaled_index_le_genus : (P.k₀ + card (P.modular_coordinate_reindexing k ε ψ cn).finite_family_3 * 2 ^ (P.l + 1) + card (P.modular_coordinate_reindexing k ε ψ cn).integer_index * 2 ^ P.l) * 2 ^ P.T ≤
    P.g := by
  h_arg_1794
  ad_span_le_iff h
theorem third_margin_add_error_le_first : card P.complex_parameter_condition_1 * (card (P.finite_index_data_4 k) * 2 ^ (P.l + 1) + P.finite_state_space k) * 2 ^ P.T + P.m₃ ≤ P.m₁ := by
  h_arg_5829 h
  ad_span_le_iff h
theorem height_genus_product_le_capacity : (P.H + 3) * (P.g + P.m₁) ≤ P.c := by
  h_arg_11381 h
  ad_span_le_iff h
theorem scaled_error_le_third_margin : ((P.pre k).S + (P.pre k).cm + (P.p k scaled_product_le_scaled_sq).cm) * 2 ^ P.T + P.h / P.D + 1 ≤ P.m₃ := by
  have := h.padic_bound_preliminary_family; have := h.preliminary_coefficient_bound; have := h.configuration_cm_bound; have := h.padic_valued_complex_subfield_of_shift
  h_arg_7682 h
  ad_span_le_iff h
theorem height_product_add_shift_le_height : (P.H + 4) * (P.g + P.m₃) + P.s ≤ P.h := by
  have : Moc_103 P.h (g.Ω + 22 * g.ζ + P.T) := (h.exists_uniform_valuation_bound_of_is_algebraic.h₀.lo.mul (.lie_factor_iso_scale _)).hei_100 (h.h ▸ Nat.le_succ _)
  h_arg_11381 h
  ad_span_le_iff h
theorem scaled_index_le_two_pow_shift : 64 * P.r k scaled_product_le_scaled_sq * 2 ^ (card (P.modular_coordinate_reindexing k ε ψ cn).integer_index * 2 ^ P.l * 2 ^ P.T) ≤ 2 ^ P.s := by
  refine valuation_subring_le_of_center_le (((bounded_lattice_pairs_of_mem.bounded_projection_nat_cast _ : bounded_lattice_pairs_of_mem 64 64).mul h.up_real_rational_coordinates).mul (.lie_factor_iso_scale _)) (.lie_factor_iso_scale _) ?_
  h_arg_1794
  ad_span_le_iff h
theorem index_logarithmic_estimate : 4 * P.r k scaled_product_le_scaled_sq * (2 * (P.D * P.h) + 1) ^ P.r k scaled_product_le_scaled_sq *
    2 ^ ((P.k₀ + card (P.modular_coordinate_reindexing k ε ψ cn).finite_family_3 * 2 ^ (P.l + 1)) * 2 ^ P.T) *
    (P.h + P.r k scaled_product_le_scaled_sq + card (P.modular_coordinate_reindexing k ε ψ cn).integer_index * 2 ^ P.l * 2 ^ P.T + 9) < 2 ^ P.Δ := by
  h_arg_1794
  have range : bounded_lattice_pairs_of_mem (2 * (P.D * P.h) + 1) P.w := by ad_mem_iterate_succ h
  have count : bounded_lattice_pairs_of_mem (P.h + P.r k scaled_product_le_scaled_sq + card (P.modular_coordinate_reindexing k ε ψ cn).integer_index * 2 ^ P.l * 2 ^ P.T + 9) P.w := by ad_mem_iterate_succ h
  refine valuation_lt_one_of_tendsto_zero (((((bounded_lattice_pairs_of_mem.bounded_projection_nat_cast _ : bounded_lattice_pairs_of_mem 4 4).mul h.up_real_rational_coordinates).mul (range.pow _)).mul (.lie_factor_iso_scale _)).mul count) (.lie_factor_iso_scale _) ?_
  ad_span_le_iff h
end

theorem dyadic_estimate_of_coordinate_bound (ε ψ cn φ) (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : EncodingSizeIdentities (P.modular_coordinate_reindexing k ε ψ cn) (P.sub_mem_iff_valuation_lt k scaled_product_le_scaled_sq φ) (P.DifferentialGeneratingSystem k) (P.p k scaled_product_le_scaled_sq) P.y
    (k.e * P.I₁) (P.k₁ k) (P.r k scaled_product_le_scaled_sq) P.h P.h₀ P.definable_exists_of_reindexing (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.finite_state_space k)
    P.g P.m₁ P.m₃ P.map_polynomial_family_comp P.w P.complex_transform where
  hr := rfl
  hh := h.h
  H0 := by simp [FiniteScaleParameters.DifferentialGeneratingSystem]
  H1 := generating_system_height_eventually_eq le_rfl
  H2 := generating_system_height_eventually_eq (Nat.le_sub_one_of_lt configuration_size_lt_rank)
  Hw := h.generator_height_lt_two_pow
  ok := h.affine_relation_system_at_zero hφ
  evr_100 := h.affine_coefficient_le_two_pow φ
  blm_100 := valuation_lt_one_of_tendsto_zero (bounded_lattice_pairs_of_mem.exists_rescaled_parameter_bounds.mul h.exists_uniform_valuation_bound_of_is_algebraic.D.up) (.lie_factor_iso_scale _) (by have := h.sc.kt; elimination_of_distinct_indices h)
  cells := h.height_succ_le_pow_two
  adjoint_relation_of_local_coordinates := h.adjoint_relation_of_local_coordinates
  derivation_pairing := h.base_le_threshold
  x1 := h.integer_index_quintic_bound ε ψ cn
  deformed_anticommutator := h.auxiliary_height_bound
  faces := h.auxiliary_card_lower_bound ε ψ cn
  size := h.weighted_index_card_bound ε ψ cn
  tez_100 := h.exponential_error_lt_two_pow
  operator_family_lipschitz_bound := h.exists_bounded_split_parameters ε ψ cn
  quadratic_sum_le_dyadic := h.alpha_add_threshold_bound
  c1 := h.height_div_degree_add_one_le
  g1 := h.scaled_index_le_genus ε ψ cn
  card_budget_le := h.third_margin_add_error_le_first
  height_mul_size_le := h.height_genus_product_le_capacity
  auxiliary_index_lower_bound := h.scaled_error_le_third_margin
  height_budget_le := h.height_product_add_shift_le_height
  acc := h.scaled_index_le_two_pow_shift ε ψ cn
  local_exponent_sum_sub_correction := h.index_logarithmic_estimate ε ψ cn

end Ari_102.PolynomialEliminationData.Choice
