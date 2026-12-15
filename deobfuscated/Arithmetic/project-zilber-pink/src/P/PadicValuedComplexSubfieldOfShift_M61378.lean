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
  simp only [FiniteAdditiveEncoding.integer_index, Fintype.card_prod, Fintype.card_fin]
  exact bounded_lattice_pairs_of_mem.mul h.exists_uniform_valuation_bound_of_is_algebraic.H.up h.exists_uniform_valuation_bound_of_is_algebraic.π.up
theorem padic_valued_complex_subfield_of_reindexing : bounded_lattice_pairs_of_mem (card (P.modular_coordinate_reindexing k ε ψ cn).finite_family_3) (g.R + 2) := by
  simp only [FiniteAdditiveEncoding.finite_family_3, Fintype.card_sum, Fintype.card_fin]
  exact (bounded_lattice_pairs_of_mem.add h.exists_uniform_valuation_bound_of_is_algebraic.ThetaAdditionLaw.up (bounded_lattice_pairs_of_mem.add h.exists_uniform_valuation_bound_of_is_algebraic.ArithmeticProjectorData.up h.exists_uniform_valuation_bound_of_is_algebraic.skew_adjoint_of_hermitian_contraction.up)).mono (by omega)
omit h in
theorem reindexed_auxiliary_height_eq : card (P.modular_coordinate_reindexing k ε ψ cn).AuxiliaryHypotheses = P.H * (P.π * 2 ^ P.l) := by
  simp only [FiniteAdditiveEncoding.AuxiliaryHypotheses, Fintype.card_prod, Fintype.card_fin, card_modular_matrix_space]
theorem auxiliary_card_bound : bounded_lattice_pairs_of_mem (card (P.modular_coordinate_reindexing k ε ψ cn).AuxiliaryHypotheses) (g.Ω + 10 * g.ζ) := by
  rw [reindexed_auxiliary_height_eq]
  h_arg_11381 h
  ad_mem_iterate_succ h
theorem auxiliary_card_refined_bound : Moc_103 (card (P.modular_coordinate_reindexing k ε ψ cn).AuxiliaryHypotheses) (g.Ω + 9 * g.ζ + g.ν) := by
  rw [reindexed_auxiliary_height_eq]
  h_arg_11381 h
  have hb : Moc_103 P.H (P.b - 1) := by
    have := h.exists_uniform_valuation_bound_of_is_algebraic.H
    unfold nat_pair_condition at this; unfold Moc_103
    have hb1 : 1 ≤ P.b := by elimination_of_distinct_indices h
    obtain ⟨c, hc⟩ : ∃ c, P.b = c + 1 := ⟨P.b - 1, by omega⟩
    rw [hc, pow_succ] at this; rw [hc]; simp only [Nat.add_sub_cancel]
    have : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    omega
  h_arg_7088 h
theorem valuation_card_bound : bounded_lattice_pairs_of_mem (card (P.modular_coordinate_reindexing k ε ψ cn).PadicComplexValuation) (g.Ω + 11 * g.ζ) := by
  simp only [FiniteAdditiveEncoding.PadicComplexValuation, FiniteAdditiveEncoding.integer_index, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, card_modular_matrix_space]
  h_arg_11381 h
  ad_mem_iterate_succ h
theorem derivative_denominator_card_bound : bounded_lattice_pairs_of_mem (card (P.modular_coordinate_reindexing k ε ψ cn).has_scaled_derivative_denominators) (g.p + 2 * g.τ) := by
  rw [show card (P.modular_coordinate_reindexing k ε ψ cn).has_scaled_derivative_denominators = card P.complex_parameter_condition_1 * card (P.minimal_pole_at_shifted_level k) + (card P.complex_parameter_condition_1 * card (P.finite_index_data_4 k) +
      (P.π + (P.ThetaAdditionLaw + (P.ArithmeticProjectorData * 2 + P.skew_adjoint_of_hermitian_contraction)))) * (2 + (P.T + P.T)) by
    simp only [FiniteAdditiveEncoding.has_scaled_derivative_denominators, FiniteAdditiveEncoding.complex_scalar_tuple_condition, FiniteAdditiveEncoding.PrimeAdicLiftingHypotheses, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]]
  h_arg_5829 h
  ad_mem_iterate_succ h
end

omit h in
theorem configuration_size_lt_rank : P.finite_configuration_data k < P.r k scaled_product_le_scaled_sq := by
  unfold FiniteScaleParameters.r; omega

omit h in
theorem generating_system_height_eventually_eq {j : ℕ} (hj : P.finite_configuration_data k ≤ j) : (P.DifferentialGeneratingSystem k).H j = P.h := by
  simp only [FiniteScaleParameters.DifferentialGeneratingSystem, FiniteScaleParameters.finite_configuration_data, FiniteScaleParameters.i₁] at hj ⊢
  have h1 : ¬ j < 1 + k.e * P.I₁ := by omega
  have h2 : ¬ j < 1 + k.e * P.I₁ + (P.H + 1) * P.k₁ k := by omega
  simp [h1, h2]

theorem generator_height_lt_two_pow (j : ℕ) : (P.DifferentialGeneratingSystem k).H j < 2 ^ P.w := by
  simp only [FiniteScaleParameters.DifferentialGeneratingSystem]
  h_arg_11381 h
  split_ifs
  · ad_span_le_iff h
  · ad_span_le_iff h
  · ad_span_le_iff h
  · ad_span_le_iff h

omit h in
theorem abs_last_coordinate_le_two_pow (d : ℕ) (v : Fin (d + 1) → F) : |(leading_sign_degree d v).2| ≤ ((2 ^ d : ℕ) : ℤ) := by
  simp only [leading_sign_degree]
  have h1 := Comp.binary_encoding_lt_two_pow v
  rw [pow_succ] at h1
  have h2 : ((Comp.integral_field_realization_norm_of_coords v : ℕ) : ℤ) < 2 ^ d * 2 := by exact_mod_cast h1
  have h3 : (0 : ℤ) ≤ Comp.integral_field_realization_norm_of_coords v := Nat.cast_nonneg _
  push_cast
  rw [abs_le]; constructor <;> linarith

theorem affine_relation_system_at_zero {φ} (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : (P.sub_mem_iff_valuation_lt k scaled_product_le_scaled_sq φ).AffineRelationSystem P.D 0 (P.r k scaled_product_le_scaled_sq) := by
  apply Val.AffineRelationSystem.pol_100
  · exact Val.signed_function_satisfies_affine_relations hφ (Nat.zero_le _) (by unfold FiniteScaleParameters.r; omega)
  · refine Val.signed_function_satisfies_affine_relations (fun v => (abs_last_coordinate_le_two_pow _ v).trans ?_) le_rfl (by unfold FiniteScaleParameters.r; omega)
    exact_mod_cast (le_of_eq (h.exists_uniform_valuation_bound_of_is_algebraic.D : P.D = 2 ^ P.d).symm)

theorem affine_coefficient_le_two_pow (φ) : card (P.sub_mem_iff_valuation_lt k scaled_product_le_scaled_sq φ).WeightedColumnData * 2 ^ (P.sub_mem_iff_valuation_lt k scaled_product_le_scaled_sq φ).a ≤ 2 ^ P.map_polynomial_family_comp := by
  have hr : card (P.sub_mem_iff_valuation_lt k scaled_product_le_scaled_sq φ).WeightedColumnData = P.r k scaled_product_le_scaled_sq := by
    show card (Fin ((P.H + 1) * (P.p k scaled_product_le_scaled_sq).f670928) ⊕ Fin (P.finite_configuration_data k + 1)) = _
    simp only [Fintype.card_sum, Fintype.card_fin, FiniteScaleParameters.r]; omega
  rw [hr]
  show P.r k scaled_product_le_scaled_sq * 2 ^ ((8 * P.n + 8) + (P.d + 1)) ≤ 2 ^ P.map_polynomial_family_comp
  calc P.r k scaled_product_le_scaled_sq * 2 ^ ((8 * P.n + 8) + (P.d + 1)) ≤ 2 ^ (12 * g.ζ) * 2 ^ ((8 * P.n + 8) + (P.d + 1)) :=
        Nat.mul_le_mul_right _ h.up_real_rational_coordinates
    _ = 2 ^ (12 * g.ζ + ((8 * P.n + 8) + (P.d + 1))) := by rw [← pow_add]
    _ ≤ 2 ^ P.map_polynomial_family_comp := Nat.pow_le_pow_right (by norm_num) ?_
  rw [h.lin.map_polynomial_family_comp]
  h_arg_11381 h
  ad_span_le_iff h

theorem padic_valued_complex_subfield_of_shift : bounded_lattice_pairs_of_mem (P.h / P.D) (g.Ω + P.T) := by
  h_arg_11381 h
  have := h.exists_uniform_valuation_bound_of_is_algebraic.D.lo
  ad_mem_iterate_succ h
theorem padic_bound_zeta_multiple : bounded_lattice_pairs_of_mem P.map_polynomial_family_comp (74 * g.ζ) := by
  rw [h.lin.map_polynomial_family_comp]; exact h.exists_uniform_valuation_bound_of_is_algebraic.kt.up
theorem padic_bound_period_matrix : bounded_lattice_pairs_of_mem (2 ^ P.map_polynomial_family_comp) g.Ω := by
  apply (bounded_lattice_pairs_of_mem.lie_factor_iso_scale _).mono
  rw [h.lin.map_polynomial_family_comp]
  have h1 := h.sc.kt.2
  have h2 := h.sc.order.2.2.2.2.2
  omega
theorem padic_subfield_bound : bounded_lattice_pairs_of_mem P.w (g.τ + g.ν) := by
  rw [h.lin.w]
  exact (bounded_lattice_pairs_of_mem.mul (bounded_lattice_pairs_of_mem.hei_100 (bounded_lattice_pairs_of_mem.lie_factor_iso_scale 2) (by norm_num : 3 ≤ 2 ^ 2)) h.transpose_up).mono (by have := h.sc.order.1; omega)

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
theorem weighted_index_card_bound : 20 * P.definable_exists_of_reindexing * P.T ^ 4 + (P.H + 1) * ((P.p k scaled_product_le_scaled_sq).s + card (P.modular_coordinate_reindexing k ε ψ cn).AuxiliaryHypotheses) +
    10 ^ 4 * 2 ^ P.l * ((k.cp * P.q ^ 2 + P.l + P.H + 2) * card (P.modular_coordinate_reindexing k ε ψ cn).integer_index +
      (P.l + 2) * card (P.modular_coordinate_reindexing k ε ψ cn).finite_family_3) ≤ P.complex_transform := by
  h_arg_1794
  ad_span_le_iff h
theorem exponential_error_lt_two_pow : (10 ^ 5 * (P.complex_transform + 2 ^ P.map_polynomial_family_comp) * (P.map_polynomial_family_comp + 1) ^ 3 + 1) * 2 ^ (P.map_polynomial_family_comp + P.T) + P.D < 2 ^ P.w := by
  h_arg_5829 h
  have := h.padic_bound_zeta_multiple; have := h.padic_bound_period_matrix
  apply valuation_lt_one_of_tendsto_zero
  · h_arg_9021
  · h_arg_12907
  · clear * - h
    have := h.sc.kt
    elimination_of_distinct_indices h
theorem exists_bounded_split_parameters : 10 ^ 7 * (10 ^ 5 * (P.complex_transform + 2 ^ P.map_polynomial_family_comp) * (P.map_polynomial_family_comp + 1) ^ 4 +
    P.r k scaled_product_le_scaled_sq * (P.T + P.r k scaled_product_le_scaled_sq + 1) * (P.w + P.r k scaled_product_le_scaled_sq + 1) + P.h₀ + card (P.modular_coordinate_reindexing k ε ψ cn).PadicComplexValuation + P.T) ≤ P.y := by
  h_arg_1794
  ad_span_le_iff h
theorem alpha_add_threshold_bound : 3 * P.definable_exists_of_reindexing * P.T ^ 2 + (P.H + 1) * (P.p k scaled_product_le_scaled_sq).α + P.T ≤ 2 ^ (P.l + 1) * P.skew_adjoint_of_hermitian_contraction := by
  h_arg_5829 h
  have := h.configuration_alpha_bound
  ad_span_le_iff h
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
  h_arg_5829 h
  have := h.padic_bound_preliminary_family; have := h.preliminary_coefficient_bound; have := h.configuration_cm_bound; have := h.padic_valued_complex_subfield_of_shift
  ad_span_le_iff h
theorem height_product_add_shift_le_height : (P.H + 4) * (P.g + P.m₃) + P.s ≤ P.h := by
  h_arg_11381 h
  have hh : Moc_103 P.h (g.Ω + 22 * g.ζ + P.T) := by
    unfold Moc_103; rw [h.h, (h.exists_uniform_valuation_bound_of_is_algebraic.h₀ : P.h₀ = _), ← pow_add]; omega
  ad_span_le_iff h
theorem scaled_index_le_two_pow_shift : 64 * P.r k scaled_product_le_scaled_sq * 2 ^ (card (P.modular_coordinate_reindexing k ε ψ cn).integer_index * 2 ^ P.l * 2 ^ P.T) ≤ 2 ^ P.s := by
  h_arg_1794
  apply valuation_subring_le_of_center_le (bounded_lattice_pairs_of_mem.mul (bounded_lattice_pairs_of_mem.mul (bounded_lattice_pairs_of_mem.hei_100 (bounded_lattice_pairs_of_mem.lie_factor_iso_scale 6) (by norm_num)) h.up_real_rational_coordinates) (bounded_lattice_pairs_of_mem.lie_factor_iso_scale _)) (Moc_103.lie_factor_iso_scale _)
  ad_span_le_iff h
theorem index_logarithmic_estimate : 4 * P.r k scaled_product_le_scaled_sq * (2 * (P.D * P.h) + 1) ^ P.r k scaled_product_le_scaled_sq *
    2 ^ ((P.k₀ + card (P.modular_coordinate_reindexing k ε ψ cn).finite_family_3 * 2 ^ (P.l + 1)) * 2 ^ P.T) *
    (P.h + P.r k scaled_product_le_scaled_sq + card (P.modular_coordinate_reindexing k ε ψ cn).integer_index * 2 ^ P.l * 2 ^ P.T + 9) < 2 ^ P.Δ := by
  h_arg_1794
  have hD : bounded_lattice_pairs_of_mem (2 * (P.D * P.h) + 1) P.w := by ad_mem_iterate_succ h
  have hc : bounded_lattice_pairs_of_mem (P.h + P.r k scaled_product_le_scaled_sq + card (P.modular_coordinate_reindexing k ε ψ cn).integer_index * 2 ^ P.l * 2 ^ P.T + 9) P.w := by ad_mem_iterate_succ h
  apply valuation_lt_one_of_tendsto_zero (bounded_lattice_pairs_of_mem.mul (bounded_lattice_pairs_of_mem.mul (bounded_lattice_pairs_of_mem.mul (bounded_lattice_pairs_of_mem.mul (bounded_lattice_pairs_of_mem.hei_100 (bounded_lattice_pairs_of_mem.lie_factor_iso_scale 2) (by norm_num)) h.up_real_rational_coordinates) (bounded_lattice_pairs_of_mem.pow hD _))
    (bounded_lattice_pairs_of_mem.lie_factor_iso_scale _)) hc) (Moc_103.lie_factor_iso_scale _)
  ad_span_le_iff h
end

theorem dyadic_estimate_of_coordinate_bound (ε ψ cn φ) (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : EncodingSizeIdentities (P.modular_coordinate_reindexing k ε ψ cn) (P.sub_mem_iff_valuation_lt k scaled_product_le_scaled_sq φ) (P.DifferentialGeneratingSystem k) (P.p k scaled_product_le_scaled_sq) P.y
    (k.e * P.I₁) (P.k₁ k) (P.r k scaled_product_le_scaled_sq) P.h P.h₀ P.definable_exists_of_reindexing (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.finite_state_space k)
    P.g P.m₁ P.m₃ P.map_polynomial_family_comp P.w P.complex_transform := by
  exact {
    hr := rfl
    hh := h.h
    H0 := by simp [FiniteScaleParameters.DifferentialGeneratingSystem]
    H1 := generating_system_height_eventually_eq (by simp [FiniteScaleParameters.finite_configuration_data, FiniteScaleParameters.i₁])
    H2 := generating_system_height_eventually_eq (by unfold FiniteScaleParameters.r; omega)
    Hw := h.generator_height_lt_two_pow
    ok := h.affine_relation_system_at_zero hφ
    evr_100 := h.affine_coefficient_le_two_pow φ
    blm_100 := valuation_lt_one_of_tendsto_zero (bounded_lattice_pairs_of_mem.mul bounded_lattice_pairs_of_mem.exists_rescaled_parameter_bounds h.exists_uniform_valuation_bound_of_is_algebraic.D.up) (Moc_103.lie_factor_iso_scale _) (by have := h.sc.kt; elimination_of_distinct_indices h)
    cells := h.height_succ_le_pow_two
    adjoint_relation_of_local_coordinates := h.adjoint_relation_of_local_coordinates
    derivation_pairing := h.base_le_threshold
    x1 := h.integer_index_quintic_bound ε ψ cn
    deformed_anticommutator := h.auxiliary_height_bound
    faces := valuation_subring_le_of_center_le h.scaled_total_size_bound (h.auxiliary_card_refined_bound ε ψ cn) (by omega)
    size := h.weighted_index_card_bound ε ψ cn
    tez_100 := h.exponential_error_lt_two_pow
    operator_family_lipschitz_bound := h.exists_bounded_split_parameters ε ψ cn
    quadratic_sum_le_dyadic := h.alpha_add_threshold_bound
    c1 := valuation_subring_le_of_center_le (bounded_lattice_pairs_of_mem.add h.padic_valued_complex_subfield_of_shift bounded_lattice_pairs_of_mem.tendsto_of_flat_valuation_transfer) h.exists_uniform_valuation_bound_of_is_algebraic.c₁.lo (by elimination_of_distinct_indices h)
    g1 := h.scaled_index_le_genus ε ψ cn
    card_budget_le := h.third_margin_add_error_le_first
    height_mul_size_le := h.height_genus_product_le_capacity
    auxiliary_index_lower_bound := h.scaled_error_le_third_margin
    height_budget_le := h.height_product_add_shift_le_height
    acc := h.scaled_index_le_two_pow_shift ε ψ cn
    local_exponent_sum_sub_correction := h.index_logarithmic_estimate ε ψ cn }

end Ari_102.PolynomialEliminationData.Choice
