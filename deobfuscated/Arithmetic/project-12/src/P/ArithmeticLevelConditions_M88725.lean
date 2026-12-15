import P.DomainVectorComparison_M97197
import P.BoundedDoubledCoordinates_M50608
import P.ValuationPolynomialEstimateOfFieldHypo_M42853

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

theorem arithmetic_level_conditions : ArithmeticLevelConditions := by
  rintro K F _ _ _ _ _ _ D a la h2 hR ⟨⟨v, v1, v2, v3⟩, -⟩ ⟨⟨k₁, x₁, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩, k₂, x₂, definable_exists_finite_coefficient_data, normal_level_polynomial_bound, definable_determinant_product_equations⟩
  haveI := hR.etale_solution_iff
  obtain ⟨C, hx, hz, -⟩ := hR.exists_block_matrix_of_scale_conditions h2
  have two : ((2 : complex_function_subalgebra K (a 1)) : F) = 2 := map_ofNat (complex_function_subalgebra K (a 1)).subtype 2
  have definable_coordinate_bounds : ∀ (c : K) (n : ℕ), n ≠ 0 → ‖c ^ n - 2‖ < 1 / 2 → ∃ g : complex_function_subalgebra K (a 1), PeriodGrowthBounds g ∧ (g : F) = algebraMap K F c ∧
      o153732 g = ‖c‖ ∧ o153732 (g ^ n) = o153732 (2 : complex_function_subalgebra K (a 1)) := fun c n hn h => by
    have := IsUltrametricDist.norm_add_le_max (c ^ n - 2) 2
    rw [sub_add_cancel, norm_pow, h2] at this
    obtain ⟨g, a1, a2, a3⟩ : ∃ g : complex_function_subalgebra K (a 1), PeriodGrowthBounds g ∧ (g : F) = algebraMap K F c ∧ o153732 g = ‖c‖ :=
      ⟨dot_product_ad_eq c ((pow_le_one_iff_of_nonneg (norm_nonneg _) hn).1
        (this.trans (max_le (h.le.trans (by norm_num)) (by norm_num)))), period_growth_of_norm_le_one _ _, rfl, norm_lift_eq _ _⟩
    refine ⟨g, a1, a2, a3, value_eq_of_sub_lt ?_⟩
    rw [← map_of_real_one_add_ad (t := a 1), map_sub, map_pow, map_ofNat, ← a2, ← two] at h
    rw [C.power_growth_estimate_of_le_pow]; exact h
  have un : ∀ c : K, ‖c - 1‖ < 1 → ∃ g : complex_function_subalgebra K (a 1), PeriodGrowthBounds g ∧ (g : F) = algebraMap K F c := fun c h => by
    have := IsUltrametricDist.norm_add_le_max (c - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact ⟨dot_product_ad_eq c (this.trans (max_le h.le le_rfl)), period_growth_of_norm_le_one _ _, rfl⟩
  obtain ⟨ω, h_loc_23326, hω⟩ := (PeriodGrowthBounds.linear_differential_operator_identity 2 : PeriodGrowthBounds (2 : complex_function_subalgebra K (a 1))).coordinate_derivative_of_simple_root (n := 16) (by norm_num)
  obtain ⟨w, hw⟩ : ∃ w, w = ω ^ 2 := ⟨_, rfl⟩
  have bounded_weighted_family_estimate : PeriodGrowthBounds w := hw ▸ h_loc_23326.pow 2
  have valuation_eight_eq_mul : w ^ 8 = 2 := by rw [hw, ← hω]; ring
  have wei_121 : w ≠ 0 := by rintro rfl; exact C.double_imaginary_cube_add_ne_zero (by simpa using valuation_eight_eq_mul.symm)
  have h_le_3310 : max (arithmetic_function_family_of_intertwining (7 / 4)) 0 = o153732 (w ^ 14) := by
    rw [max_eq_left (arithmetic_family_pos _).le, hw, ← pow_mul, sum_compl_coordinates_pow_nonneg_1,
      valuation_polynomial_estimate_of_field_hypotheses (exists_finite_order_perturbation _) (by rw [← sum_compl_coordinates_pow_nonneg_1, hω, C.power_growth_estimate_of_le_pow]) (7 / 4) (2 * 14) (by norm_num)]
  have fr : ∀ {g : complex_function_subalgebra K (a 1)}, PeriodGrowthBounds g → o153732 (g ^ 4) = o153732 (2 : complex_function_subalgebra K (a 1)) → ∃ p, PeriodGrowthBounds p ∧ g = w ^ 2 * p ∧ o153732 p = 1 :=
    fun {g} cg h => by
      have e : o153732 (g ^ 4) = o153732 ((w ^ 2) ^ 4) := h.trans (congrArg o153732 (by linear_combination -valuation_eight_eq_mul))
      have e' := le_of_pow_le_pow four_ne_zero e.ge
      obtain ⟨p, rfl, cp, -⟩ := (bounded_weighted_family_estimate.pow 2).galois_prime_set_estimate (le_of_pow_le_pow four_ne_zero e.le)
      exact ⟨p, cp cg, rfl, le_antisymm (exists_compatible_coordinate_lift _) (le_of_not_gt fun b => e'.not_gt ((bounded_weighted_family_estimate.pow 2).weight_lt_of_boundary_bound (pow_ne_zero 2 wei_121) b))⟩
  obtain ⟨μ, period_growth, h_loc_9415, h_arg_14235, number_field_eq⟩ := definable_coordinate_bounds v 8 (by norm_num) v1
  replace number_field_eq := number_field_eq.trans (congrArg o153732 valuation_eight_eq_mul.symm)
  have algebra_identity_eq_1 : o153732 μ = o153732 w := le_antisymm (le_of_pow_le_pow (by norm_num) number_field_eq.le) (le_of_pow_le_pow (by norm_num) number_field_eq.ge)
  have p0 : 0 < o153732 μ := (norm_pos_of_ne_zero_1 wei_121).trans_eq algebra_identity_eq_1.symm
  have hμ : o153732 μ < 1 := lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rw [← sum_compl_coordinates_pow_nonneg_1, number_field_eq, valuation_eight_eq_mul, C.power_growth_estimate_of_le_pow]; norm_num)
  rw [← h_arg_14235, ← h_loc_9415, is_term_sum, ← hz] at v2
  rw [← h_arg_14235, ← h_loc_9415, valuation_parameter_2, ← hx] at v3
  replace v2 : o153732 (C.z - 1 - μ * (1 + hom_200 K (a 1))) < o153732 μ := v2.exists_fixed_tripotent_of_idempotent h2 p0
  replace v3 : o153732 (C.x - hom_200 K (a 1) - μ * (1 + hom_200 K (a 1))) < o153732 μ := v3.exists_fixed_tripotent_of_idempotent h2 p0
  have m1 : o153732 (C.z - 1) ≤ o153732 μ := (congrArg o153732 (by ring)).trans_le (prime_linear_presentation_add v2.le (mul_le_left_1 μ (1 + hom_200 K (a 1))))
  have dot_product_singleton_words : o153732 (C.x - hom_200 K (a 1)) ≤ o153732 μ := (congrArg o153732 (by ring)).trans_le (prime_linear_presentation_add v3.le (mul_le_left_1 μ (1 + hom_200 K (a 1))))
  obtain ⟨b, hb, -⟩ := period_growth.galois_prime_set_estimate m1
  obtain ⟨b', hb', -⟩ := period_growth.galois_prime_set_estimate dot_product_singleton_words
  obtain ⟨K₁, c1, e1⟩ := un k₁ bracket_quadratic_form_le
  obtain ⟨K₂, curve_point_vanishing_of_fiber_hypotheses, e2⟩ := un k₂ definable_exists_finite_coefficient_data
  obtain ⟨X₁, integer_ring_criterion_of_saturation, spe_100, -, triple_sub_one_mul_eq_zero⟩ := definable_coordinate_bounds x₁ 4 (by norm_num) definable_formula_exists_arrays
  obtain ⟨X₂, curve_point_bound_of_auxiliary_bounds, finite_prime_condition_of_max_valuation_diff, -, u4⟩ := definable_coordinate_bounds x₂ 4 (by norm_num) normal_level_polynomial_bound
  obtain ⟨p, cp, rfl, valuation_eq_uniformizer_pow_2⟩ := fr integer_ring_criterion_of_saturation triple_sub_one_mul_eq_zero
  obtain ⟨q, cartier_operator_of_perfect_field, rfl, quadratic_forms_eq_sum_embeddings⟩ := fr curve_point_bound_of_auxiliary_bounds u4
  rw [← hx, ← hz, ← e1, ← spe_100] at eva_104
  rw [← hx, ← hz, ← e2, ← finite_prime_condition_of_max_valuation_diff] at definable_determinant_product_equations
  replace eva_104 : o153732 (C.x ^ 2 + K₁ * hom_200 K (a 1) ^ 2 - w ^ 2 * p * C.z) ≤ o153732 (w ^ 14) := (eva_104.value_group_bound_le h2).trans_eq h_le_3310
  replace definable_determinant_product_equations : o153732 (C.z ^ 2 + K₂ * 1 ^ 2 - w ^ 2 * q * (C.x * hom_200 K (a 1))) ≤ o153732 (w ^ 14) := (definable_determinant_product_equations.value_group_bound_le h2).trans_eq h_le_3310
  obtain ⟨r, hr, -⟩ := (bounded_weighted_family_estimate.pow 14).galois_prime_set_estimate eva_104
  obtain ⟨s, hs, -⟩ := (bounded_weighted_family_estimate.pow 14).galois_prime_set_estimate definable_determinant_product_equations
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, al, f1, f2, d1, d2, d3, analytic_complexity_bound, valuation_bound_of_zero_free_polydisc, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups, continuous_polynomial_of_lie_reduction⟩ := C.block_perturbation_estimate (a := b) (b := b') (s := s) period_growth
    (by linear_combination hb) (by linear_combination hb')
    (period_growth.lt_one_of_mul_lt_1 ((congrArg o153732 (by linear_combination -hb)).trans_lt v2))
    (period_growth.lt_one_of_mul_lt_1 ((congrArg o153732 (by linear_combination -hb')).trans_lt v3)) bounded_weighted_family_estimate valuation_eight_eq_mul algebra_identity_eq_1 cp cartier_operator_of_perfect_field c1 curve_point_vanishing_of_fiber_hypotheses valuation_eq_uniformizer_pow_2 quadratic_forms_eq_sum_embeddings hr
    (by linear_combination hs)
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2, -, -, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, coordinate_ratio_bound⟩ := domain_vector_comparison C d1 d2 d3 analytic_complexity_bound valuation_bound_of_zero_free_polydisc g1 g2 lift_compatibility_of_intertwining (dot_product_singleton_words.trans_lt hμ) (m1.trans_lt hμ) level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration determinant_bounds_of_local_subgroups continuous_polynomial_of_lie_reduction
  refine quadratic_relation_norm_bound a hR.1.one mixed_anticommutator_eq_scaled_delta y2 al (congrArg Subtype.val derivation_coordinate_eq_sum) (congrArg Subtype.val deriv_eq_sub_base_value)
    ((congrArg Subtype.val lift_compatibility_of_intertwining).trans two) ?_ ?_
  · rw [← hx, ← hz]; exact congrArg Subtype.val tensor_valuation_bound
  · rw [← hx, ← hz]; exact congrArg Subtype.val coordinate_ratio_bound

end w_arith.ValueGroupArithmetic
