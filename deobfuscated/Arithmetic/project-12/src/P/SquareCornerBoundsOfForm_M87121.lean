import P.PolynomialExpressionBoundMapOfMonomial_M95196
import P.ValuationPolynomialEstimateOfFieldHypo_M42853

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

theorem square_corner_bounds_of_form : box_parametrization_principle fun K _ _ _ _ D a la => ArithmeticScaleConditions D a la → PadicPointProximity D a la → SquareCornerBounds K a (arithmetic_function_family_of_intertwining (1 / 2)) →
    SquareCornerBounds K a (arithmetic_function_family_of_intertwining (7 / 4)) := by
  rintro K F _ _ _ _ _ _ D a la h2 hR ⟨⟨v, v1, v2, v3⟩, ⟨s, hs⟩, ⟨k, k', hβ⟩, j, hj⟩ ⟨⟨k₁, x₁, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩, k₂, x₂, definable_exists_finite_coefficient_data, normal_level_polynomial_bound, definable_determinant_product_equations⟩
  haveI := hR.etale_solution_iff
  obtain ⟨C, hx, hz, hp, -⟩ := hR.exists_block_matrix_of_scale_conditions h2
  have exists_uniform_factorial_threshold := C.exists_uniform_factorial_threshold
  have exists_factorial_unit_threshold_of_std := C.exists_factorial_unit_threshold_of_std
  obtain ⟨R₀, -⟩ := C.red [] trivial
  have le : ∀ {g : F} {q : ℝ}, Le K (a 1) g (arithmetic_function_family_of_intertwining q) → exists_fixed_tripotent_of_idempotent K (a 1) g ≤ arithmetic_function_family_of_intertwining q := fun h =>
    (h.value_group_bound_le h2).trans (max_le le_rfl (arithmetic_family_pos _).le)
  have l1 : ∀ q : ℝ, 0 ≤ q → arithmetic_function_family_of_intertwining q ≤ 1 := fun q h => Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 h)
  have lift : ∀ c : K, ‖c‖ ≤ 1 → ∃ g : complex_function_subalgebra K (a 1), PeriodGrowthBounds g ∧ (g : F) = algebraMap K F c ∧ o153732 g = ‖c‖ :=
    fun c h => ⟨dot_product_ad_eq c h, period_growth_of_norm_le_one _ _, rfl, norm_lift_eq _ _⟩
  have two : ((2 : complex_function_subalgebra K (a 1)) : F) = 2 := map_ofNat (complex_function_subalgebra K (a 1)).subtype 2
  have definable_coordinate_bounds : ∀ (c : K) (n : ℕ), n ≠ 0 → ‖c ^ n - 2‖ < 1 / 2 → ∃ g : complex_function_subalgebra K (a 1), PeriodGrowthBounds g ∧ (g : F) = algebraMap K F c ∧
      o153732 g = ‖c‖ ∧ o153732 (g ^ n - 2) < o153732 (2 : complex_function_subalgebra K (a 1)) := fun c n hn h => by
    have := IsUltrametricDist.norm_add_le_max (c ^ n - 2) 2
    rw [sub_add_cancel, norm_pow, h2] at this
    obtain ⟨g, a1, a2, a3⟩ := lift c ((pow_le_one_iff_of_nonneg (norm_nonneg _) hn).1
      (this.trans (max_le (h.le.trans (by norm_num)) (by norm_num))))
    refine ⟨g, a1, a2, a3, ?_⟩
    rw [← map_of_real_one_add_ad (t := a 1), map_sub, map_pow, map_ofNat, ← a2, ← two] at h
    rw [C.power_growth_estimate_of_le_pow]; exact h
  have un : ∀ c : K, ‖c - 1‖ < 1 → ∃ g : complex_function_subalgebra K (a 1), PeriodGrowthBounds g ∧ (g : F) = algebraMap K F c ∧ o153732 (g - 1) < 1 := fun c h => by
    have := IsUltrametricDist.norm_add_le_max (c - 1) 1
    rw [sub_add_cancel, norm_one] at this
    obtain ⟨g, a1, a2, -⟩ := lift c (this.trans (max_le h.le le_rfl))
    rw [← map_of_real_one_add_ad (t := a 1), map_sub, map_one, ← a2] at h
    exact ⟨g, a1, a2, h⟩
  obtain ⟨ω, h_loc_23326, hω⟩ := (PeriodGrowthBounds.linear_differential_operator_identity 2 : PeriodGrowthBounds (2 : complex_function_subalgebra K (a 1))).coordinate_derivative_of_simple_root (n := 16) (by norm_num)
  have f1 : o153732 ω ^ 16 = 1 / 2 := by rw [← sum_compl_coordinates_pow_nonneg_1, hω, C.power_growth_estimate_of_le_pow]
  obtain ⟨al, dependent_of_height_axioms⟩ : ∃ al, al = ω ^ 4 := ⟨_, rfl⟩
  have coeff_add_2 : PeriodGrowthBounds al := dependent_of_height_axioms ▸ h_loc_23326.pow 4
  have le_one_sub_inv_mul : al ^ 4 = 2 := by rw [dependent_of_height_axioms, ← hω]; ring
  have h_loc_15253 : ∀ (q : ℝ) (m : ℕ), q * (16 : ℕ) = (4 * m : ℕ) → arithmetic_function_family_of_intertwining q = o153732 (al ^ m) := fun q m e => by
    rw [dependent_of_height_axioms, ← pow_mul, sum_compl_coordinates_pow_nonneg_1, valuation_polynomial_estimate_of_field_hypotheses (exists_finite_order_perturbation _) f1 q _ e]
  have a0 : al ≠ 0 := by rintro rfl; exact C.double_imaginary_cube_add_ne_zero (by simpa using le_one_sub_inv_mul.symm)
  have bounded_relation_complexity_of_section_coordinate : ∀ (R : CompatibleValuationFamily K (a 1)) w, R.ρ w al = 0 := fun R w => pow_eq_zero_iff four_ne_zero |>.1 (by
    rw [← map_pow, le_one_sub_inv_mul, map_ofNat, (R.G w).two])
  have fr : ∀ {g : complex_function_subalgebra K (a 1)}, PeriodGrowthBounds g → o153732 (g ^ 4 - 2) < o153732 (2 : complex_function_subalgebra K (a 1)) → ∃ p, PeriodGrowthBounds p ∧ g = al * p ∧
      ∀ (R : CompatibleValuationFamily K (a 1)) w, R.ρ w p = 1 := fun {g} cg h => by
    obtain ⟨p, rfl, cp, -⟩ := coeff_add_2.galois_prime_set_estimate (le_of_pow_le_pow four_ne_zero ((value_eq_of_sub_lt h).trans (congrArg o153732 le_one_sub_inv_mul.symm)).le)
    refine ⟨p, cp cg, rfl, fun R w => CompatibleValuationFamily.frobenius_scaling_of_pow_mem_subring (R.G w) 2 _ 1 ?_⟩
    have := R.z ((PeriodGrowthBounds.linear_differential_operator_identity 2).lt_one_of_mul_lt_1 (g := p ^ 4 - 1) ((congrArg o153732 (by linear_combination -p ^ 4 * le_one_sub_inv_mul)).trans_lt h)) w
    rw [map_sub, map_pow, map_one] at this
    linear_combination this
  obtain ⟨μ, period_growth, h_loc_9415, h_arg_14235, number_field_eq⟩ := definable_coordinate_bounds v 8 (by norm_num) v1
  replace number_field_eq := value_eq_of_sub_lt number_field_eq
  have hμ : o153732 μ < 1 := lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rw [← sum_compl_coordinates_pow_nonneg_1, number_field_eq, C.power_growth_estimate_of_le_pow]; norm_num)
  have mu_ne_zero : μ ≠ 0 := by rintro rfl; exact (norm_pos_of_ne_zero_1 C.double_imaginary_cube_add_ne_zero).ne (by simpa [eval_det_eq_zero_of_rank_le] using number_field_eq)
  rw [← h_arg_14235, ← h_loc_9415, is_term_sum, ← hz] at v2
  rw [← h_arg_14235, ← h_loc_9415, valuation_parameter_2, ← hx] at v3
  replace v2 : o153732 (C.z - 1 - μ * (1 + hom_200 K (a 1))) < o153732 μ := v2.exists_fixed_tripotent_of_idempotent h2 (norm_pos_of_ne_zero_1 mu_ne_zero)
  replace v3 : o153732 (C.x - hom_200 K (a 1) - μ * (1 + hom_200 K (a 1))) < o153732 μ := v3.exists_fixed_tripotent_of_idempotent h2 (norm_pos_of_ne_zero_1 mu_ne_zero)
  have m1 : o153732 (C.z - 1) ≤ o153732 μ := (congrArg o153732 (by ring)).trans_le (prime_linear_presentation_add v2.le (mul_le_left_1 μ (1 + hom_200 K (a 1))))
  have dot_product_singleton_words : o153732 (C.x - hom_200 K (a 1)) ≤ o153732 μ := (congrArg o153732 (by ring)).trans_le (prime_linear_presentation_add v3.le (mul_le_left_1 μ (1 + hom_200 K (a 1))))
  have ad_cube_apply_eq_ad_apply : o153732 (2 : complex_function_subalgebra K (a 1)) < o153732 (μ ^ 4) := number_field_eq.symm.trans_lt ((congrArg o153732 (by ring)).trans_lt
    ((period_growth.pow 4).weight_lt_of_boundary_bound (pow_ne_zero 4 mu_ne_zero) ((mul_le_left_1 μ (μ ^ 3)).trans_lt hμ)))
  obtain ⟨φ, b, δ, N⟩ := C.sum_sq_norm_inner_matrix_mul_vec_eq period_growth ad_cube_apply_eq_ad_apply.le m1 dot_product_singleton_words
  have hφ : o153732 (φ ^ 4) < 1 := (positive_and_sq_eq_scaled_det (g := 1) (by
    rw [one_pow, operator_one, ← pow_mul]; exact (period_growth.pow 4).lt_one_of_mul_lt_1 ((congrArg o153732 N.two.symm).trans_lt ad_cube_apply_eq_ad_apply))).trans_eq operator_one
  have reindex_sum_matrix : ∀ (R : CompatibleValuationFamily K (a 1)) w, R.ρ w C.x = R.T w := fun R w => by
    have := R.z (dot_product_singleton_words.trans_lt hμ) w; rwa [map_sub, sub_eq_zero] at this
  have sum_mul_vec_smul : ∀ (R : CompatibleValuationFamily K (a 1)) w, R.ρ w C.z = 1 := fun R w => by
    have := R.z (m1.trans_lt hμ) w; rwa [map_sub, map_one, sub_eq_zero] at this
  have sep : ∀ (n : ℕ) (R : CompatibleValuationFamily K (a 1)) w, ∀ x ∈ (R.G w).C, ∀ y ∈ (R.G w).C, x * R.T w ^ (n + 1) + y = 0 →
      x = 0 ∧ y = 0 := fun n R w x hx y hy e => by
    obtain ⟨evr_100, blm_100⟩ := GradedFractionGenerators.zero' (R.residue_difference_mem w) hy ((GradedFractionGenerators.H.block_mem_lie_algebra_iff hx).mul (GradedFractionGenerators.H.hom_200.pow n)) (by c2 (R.G w).two, e)
    exact ⟨(mul_eq_zero.1 blm_100).resolve_right (pow_ne_zero n (GradedFractionGenerators.frame_coeff_ne_zero_of_not_translated (R.residue_difference_mem w))), evr_100⟩
  rw [← hz] at hβ
  replace hβ := le hβ
  have local_test_mul_left : ∀ i, ‖![k, k'] i‖ ≤ 1 := fun i => (exists_nonzero_coeff_expansion R₀ ![hom_200 K (a 1) ^ 8, 1] R₀.root (fun c hc e => by
    rw [Fin.sum_univ_two] at e
    exact Fin.forall_fin_two.2 (sep 7 R₀ _ _ (hc 0) _ (hc 1) (by simpa using e))) ![k, k'] i).trans (by
      rw [Fin.sum_univ_two]
      refine (congrArg (exists_fixed_tripotent_of_idempotent K (a 1)) ?_).trans_le (exists_subst_hom_preserving_constant (exists_compatible_coordinate_lift (C.z ^ 8)) (hβ.trans (l1 _ (by norm_num))))
      show algebraMap K F k * a 1 ^ 8 + algebraMap K F k' * 1 = (C.z : F) ^ 8 - _
      ring)
  obtain ⟨κ, h_loc_9676, h_loc_24655, -⟩ := lift k (local_test_mul_left 0)
  obtain ⟨κ', h_arg_5594, h_arg_8765, -⟩ := lift k' (local_test_mul_left 1)
  rw [← hp, ← hx, ← hz] at hj
  replace hj := le hj
  obtain ⟨j₀, exists_alg_equiv_of_fixed_values, period_pairing_sequence, -⟩ := lift j (by
    have blm_100 := exists_subst_hom_preserving_constant (exists_compatible_coordinate_lift C.p) (hj.trans (l1 _ (by norm_num)))
    have def_100 : exists_fixed_tripotent_of_idempotent K (a 1) ((C.x : F) * C.z) = 1 := ((congrArg o153732 (mul_one (C.x * C.z)).symm).trans (C.completion_limit_of_lie_relations fun R v => by
      rw [map_mul, reindex_sum_matrix, sum_mul_vec_smul, mul_one]; exact GradedFractionGenerators.frame_coeff_ne_zero_of_not_translated (R.residue_difference_mem v))).trans operator_one
    rwa [sub_sub_cancel, mul_assoc, action_equivariant_and_weight_invariant, def_100, mul_one] at blm_100)
  rw [← h_loc_24655, ← h_arg_8765] at hβ
  rw [← period_pairing_sequence] at hj
  have h_le_1824 := C.exists_bounded_configuration exists_alg_equiv_of_fixed_values h_loc_9676 h_arg_5594 hβ hj
  rw [h_loc_15253 (13 / 4) 13 (by norm_num)] at h_le_1824
  replace hj : o153732 (C.p - j₀ * C.x * C.z) < o153732 (2 : complex_function_subalgebra K (a 1)) := (hj.trans_eq (h_loc_15253 _ 6 (by norm_num))).trans_lt
    ((congrArg o153732 (by linear_combination al ^ 2 * le_one_sub_inv_mul)).trans_lt ((PeriodGrowthBounds.linear_differential_operator_identity 2).weight_lt_of_boundary_bound (g := al * al) C.double_imaginary_cube_add_ne_zero
      ((R₀.ker _).2 fun w => by rw [map_mul, bounded_relation_complexity_of_section_coordinate, zero_mul])))
  obtain ⟨K₁, c1, e1, u1⟩ := un k₁ bracket_quadratic_form_le
  obtain ⟨K₂, curve_point_vanishing_of_fiber_hypotheses, e2, mem_subfield_of_algebraic_sequence⟩ := un k₂ definable_exists_finite_coefficient_data
  obtain ⟨X₁, integer_ring_criterion_of_saturation, spe_100, -, triple_sub_one_mul_eq_zero⟩ := definable_coordinate_bounds x₁ 4 (by norm_num) definable_formula_exists_arrays
  obtain ⟨X₂, curve_point_bound_of_auxiliary_bounds, finite_prime_condition_of_max_valuation_diff, -, u4⟩ := definable_coordinate_bounds x₂ 4 (by norm_num) normal_level_polynomial_bound
  obtain ⟨p, cp, rfl, exists_finite_level_representatives⟩ := fr integer_ring_criterion_of_saturation triple_sub_one_mul_eq_zero
  obtain ⟨q, cartier_operator_of_perfect_field, rfl, aeval_eq_zero_iff_of_prime_relation⟩ := fr curve_point_bound_of_auxiliary_bounds u4
  rw [← hx, ← hz, ← e1, ← spe_100] at eva_104
  rw [← hx, ← hz, ← e2, ← finite_prime_condition_of_max_valuation_diff] at definable_determinant_product_equations
  replace eva_104 : o153732 (C.x ^ 2 + K₁ * hom_200 K (a 1) ^ 2 - al * p * C.z) ≤ o153732 (al ^ 2) :=
    (le eva_104).trans_eq (h_loc_15253 _ 2 (by norm_num))
  replace definable_determinant_product_equations : o153732 (C.z ^ 2 + K₂ * 1 ^ 2 - al * q * (C.x * hom_200 K (a 1))) ≤ o153732 (al ^ 2) :=
    (le definable_determinant_product_equations).trans_eq (h_loc_15253 _ 2 (by norm_num))
  obtain ⟨r, hr, -, transfer_invariant_valuation_predicate⟩ := (coeff_add_2.pow 2).galois_prime_set_estimate eva_104
  obtain ⟨s', hs', -, integral_and_residue_independent⟩ := (coeff_add_2.pow 2).galois_prime_set_estimate definable_determinant_product_equations
  replace transfer_invariant_valuation_predicate := transfer_invariant_valuation_predicate 2 (by gg)
  replace integral_and_residue_independent := integral_and_residue_independent 2 (by gg)
  obtain ⟨d1, d2, ceil_div_identities, product_space_complexity_bound, -, -, def_101⟩ := C.exists_period_growth_bounds (f := hom_200 K (a 1) ^ 2) (f' := C.z) (by gg) (by gg)
    (fun R w x hx y hy e => sep 1 R w x hx y hy (by rwa [map_pow, sum_mul_vec_smul, mul_one] at e)) transfer_invariant_valuation_predicate
  obtain ⟨d3, analytic_complexity_bound, mul_sub_ceil_div_le, h_arg_5384, -, -, ist_100⟩ := C.exists_period_growth_bounds (f := 1) (f' := C.x * hom_200 K (a 1)) (by gg) (by gg)
    (fun R w x hx y hy e => (sep 1 R w y hy x hx (by
      rw [map_one, map_mul, reindex_sum_matrix] at e; linear_combination e)).symm) integral_and_residue_independent
  have r1 : ∀ {g : complex_function_subalgebra K (a 1)} (d : complex_function_subalgebra K (a 1)), o153732 (g - 1) < 1 → ∀ (R : CompatibleValuationFamily K (a 1)) w, R.ρ w (g - al ^ 2 * d) = 1 :=
    fun d h R w => by
      have := R.z h w
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
      rw [bounded_relation_complexity_of_section_coordinate]; linear_combination this
  have r2 : ∀ {g : complex_function_subalgebra K (a 1)} (d : complex_function_subalgebra K (a 1)), (∀ (R : CompatibleValuationFamily K (a 1)) w, R.ρ w g = 1) →
      ∀ (R : CompatibleValuationFamily K (a 1)) w, R.ρ w (g + al * d) = 1 := fun d h R w => by rw [map_add, map_mul, h, bounded_relation_complexity_of_section_coordinate, zero_mul, add_zero]
  have h7 := hs.exists_fixed_tripotent_of_idempotent h2 one_pos
  have M : OrthogonalTripotentDecomposition C al (p + al * d2) (q + al * analytic_complexity_bound) (K₁ - al ^ 2 * d1) (K₂ - al ^ 2 * d3)
      (r - (d1 * hom_200 K (a 1) ^ 2 + d2 * C.z)) (s' - (d3 * 1 + analytic_complexity_bound * (C.x * hom_200 K (a 1)))) j₀ :=
    ⟨coeff_add_2, by cn, by cn, by cn, by cn, exists_alg_equiv_of_fixed_values, le_one_sub_inv_mul, fun R w => ⟨r2 _ exists_finite_level_representatives R w, r2 _ aeval_eq_zero_iff_of_prime_relation R w, r1 _ u1 R w, r1 _ mem_subfield_of_algebraic_sequence R w, (by
      have evr_100 := R.z (hj.trans (by rw [C.power_growth_estimate_of_le_pow]; norm_num)) w
      have blm_100 := R.z C.speed w
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at evr_100 blm_100
      rw [reindex_sum_matrix, sum_mul_vec_smul] at evr_100 blm_100
      exact mul_right_cancel₀ (GradedFractionGenerators.frame_coeff_ne_zero_of_not_translated (R.residue_difference_mem w)) (by linear_combination blm_100 - evr_100)), reindex_sum_matrix R w, sum_mul_vec_smul R w, bounded_relation_complexity_of_section_coordinate R w⟩,
    by gg, by gg, by linear_combination hr, by linear_combination hs', h_le_1824.1, h_le_1824.2,
    fun L π S y₀ y₁ hL period_growth_1 hπ symmetric_shear_conjugation g1 e => by
      have gp := C.gp
      refine C.exists_group_factorization L μ π _ (j₀ * y₀ - hom_200 K (a 1) * C.p) (j₀ * y₁ + C.p) hL period_growth_1 ad_cube_apply_eq_ad_apply.le m1 dot_product_singleton_words
        (((PeriodGrowthBounds.linear_differential_operator_identity 2).weight_lt_of_boundary_bound C.double_imaginary_cube_add_ne_zero ((congrArg o153732 (pow_two μ)).trans_lt ((mul_le_left_1 _ _).trans_lt hμ))).trans_le hπ)
        (by gg) (by gg) (((congrArg o153732 (by rw [e]; ring)).trans_le (N.shear_error_le_max j₀)).trans_lt
        ((max_lt (((period_growth.pow 8).weight_lt_of_boundary_bound (pow_ne_zero 8 mu_ne_zero) hφ).trans_eq number_field_eq) hj).trans_le hπ)),
    ⟨⟨s, (pow_le_one_iff_of_nonneg (nonneg_of_subadditive_homogeneous _) two_ne_zero).1 (by rw [← local_value_pow]; simpa using ad h7.le local_value_parameter_le_one)⟩, h7⟩,
    def_101, ist_100⟩
  have fin : ∀ {k p x y z r : complex_function_subalgebra K (a 1)}, PeriodGrowthBounds k → PeriodGrowthBounds p → (∀ w, R₀.ρ w k = 1) → (∀ w, R₀.ρ w p = 1) →
      x ^ 2 + k * y ^ 2 - al * p * z = al ^ 2 * r → o153732 r ≤ o153732 (al ^ 5) → admissible_support_index K (a 1) (x : F) y z (arithmetic_function_family_of_intertwining (7 / 4)) := by
    rintro k p x y z r ⟨k₀, prime_bound_of_valuation_reduction⟩ cp evr_100 blm_100 e def_100
    obtain ⟨c, aeval_tower_eq_eval_map⟩ := coeff_add_2.mul cp
    refine ⟨k₀, c, ?_, ?_, le_of_value_le ?_⟩
    · rw [← map_of_real_one_add_ad (t := a 1), map_sub, map_one, ← prime_bound_of_valuation_reduction]
      exact (R₀.ker (k - 1)).2 fun w => by rw [map_sub, evr_100, map_one, sub_self]
    · rw [← map_of_real_one_add_ad (t := a 1), map_sub, map_pow, map_ofNat, ← aeval_tower_eq_eval_map, ← two, ← C.power_growth_estimate_of_le_pow]
      exact (congrArg o153732 (show (al * p) ^ 4 - 2 = 2 * (p ^ 4 - 1) by linear_combination p ^ 4 * le_one_sub_inv_mul)).trans_lt
        ((PeriodGrowthBounds.linear_differential_operator_identity 2).weight_lt_of_boundary_bound C.double_imaginary_cube_add_ne_zero ((R₀.ker _).2 fun w => by rw [map_sub, map_pow, blm_100, map_one, one_pow, sub_self]))
    · rw [← prime_bound_of_valuation_reduction, ← aeval_tower_eq_eval_map, h_loc_15253 _ 7 (by norm_num), show al ^ 7 = al ^ 2 * al ^ 5 by ring, (coeff_add_2.pow 2).sum_compl_coordinates_mul_nonneg_1]
      exact ((congrArg o153732 e).trans ((coeff_add_2.pow 2).sum_compl_coordinates_mul_nonneg_1 r)).trans_le (mul_le_mul_of_nonneg_left def_100 (exists_finite_order_perturbation _))
  rw [SquareCornerBounds, ← hx, ← hz]
  exact ⟨fin M.arithmetic_analytic_parametrization_base_change M.cp (r1 _ u1 R₀) (r2 _ exists_finite_level_representatives R₀) M.ha M.polynomial_expression_bound_map_of_monomials.1, fin (x := C.z) (y := 1) (z := C.x * hom_200 K (a 1)) M.cl M.cartier_operator_of_perfect_field
    (r1 _ mem_subfield_of_algebraic_sequence R₀) (r2 _ aeval_eq_zero_iff_of_prime_relation R₀) (by linear_combination M.hc) M.polynomial_expression_bound_map_of_monomials.2⟩

theorem graded_operator_expansion : GradedOperatorExpansion := fun K F _ _ _ _ _ _ D a la h2 h c n =>
  ⟨_, Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num), square_corner_bounds_of_form K F D a la h2 h c n⟩
theorem polynomial_jet_compatibility_of_pos : polynomial_jet_compatibility := fun K F _ _ _ _ _ _ D a la h2 h c _ hr ⟨⟨k, x, a1, a2, a3⟩, k', x', evr_100, blm_100, def_100⟩ =>
  square_corner_bounds_of_form K F D a la h2 h c ⟨⟨k, x, a1, a2, fun w hw c hc => a3 w hw c (hr.le.trans hc)⟩,
    k', x', evr_100, blm_100, fun w hw c hc => def_100 w hw c (hr.le.trans hc)⟩

end w_arith.ValueGroupArithmetic
