import P.ChainOfInjectiveReindexing_M43144
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.weighted_degree_sequence_condition
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility)
open MvPolynomial (eval)
open is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3 (block_matrix_data matrix_differential_condition_3)
variable {g r : ℕ}

theorem normalized_inverse_of_reduced_period (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (determinant_product_equations_of_pos : binary_relation_polynomials) (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, 1 ≤ K ∧ ∀ τ ∈ exi_130 g,
    ∀ (γ : GermExpressionBound g) (B : ℝ), 1 ≤ B → has_normalized_inverse_data B (complex_of_rooted_direction_system τ) → Med_100 c (arithmeticAction_1 γ.1 τ) → has_normalized_inverse_data (K * B) (integral_matrix_over_ring ℝ γ) := by
  obtain ⟨c', h', determinant_product_equations_of_pos⟩ := determinant_product_equations_of_pos g c hc
  have shifted_commutator_sandwich_eq_zero : 0 < c⁻¹ / c' := by positivity
  have mul_106 : 0 < c'⁻¹ / c' := by positivity
  refine ⟨1 + c⁻¹ / c' + c'⁻¹ / c', by linarith, fun τ hτ γ B hB hb hr => ?_⟩
  obtain ⟨⟨-, -, analytic_tensor_entry, -⟩, -⟩ := determinant_product_equations_of_pos _ hr
  have frame_residual : ∀ i, 0 < (arithmeticAction_1 γ.1 τ i i).im := fun i => hc.trans_le (hr.2.1 i)
  have yb : ∀ i, (arithmeticAction_1 γ.1 τ i i).im ≤ c'⁻¹ * B := fun i => by
    have e : integral_matrix_over_ring ℝ γ *ᵥ integral_matrix_over_ring ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = Pi.single (.inl i) 1 := by
      rw [mulVec_mulVec, ← integral_matrix_mul_2, mul_inv_cancel, real_matrix_map_one, one_mulVec]
    obtain ⟨a, ha⟩ : ∃ a, γ⁻¹.1 a (.inl i) ≠ 0 := by
      by_contra h0
      push Not at h0
      rw [show integral_matrix_over_ring ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = 0 from funext fun a => by simp only [mulVec_single_one, col_apply, integral_matrix_over_ring, map_apply, h0, Int.cast_zero, Pi.zero_apply], mulVec_zero] at e
      simpa using congrFun e (.inl i)
    have a1 := (coordinate_sq_le_kernel l1 τ hτ B hb (integral_matrix_over_ring ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1) a).2
    rw [← norm_kernel_action_invariant exists_square_decomposition_of_quartic γ τ hτ, e, norm_kernel_single, mulVec_single_one] at a1
    have a2 : (1 : ℝ) ≤ (γ⁻¹.1 a (.inl i) : ℝ) ^ 2 := by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs ha)
    have a3 : c' * finite_type_of_open_fiber_point (arithmeticAction_1 γ.1 τ) (.inl i) (.inl i) ≤ (arithmeticAction_1 γ.1 τ i i).im⁻¹ :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) h'.le).trans (analytic_tensor_entry (.inl i) (.inl i))
    have le_one_sub_inv_mul : c' ≤ B * (arithmeticAction_1 γ.1 τ i i).im⁻¹ := by
      nlinarith [mul_le_mul_of_nonneg_left (a2.trans a1) h'.le, mul_le_mul_of_nonneg_left a3 (zero_le_one.trans hB)]
    rw [← div_eq_mul_inv, le_div_iff₀ (frame_residual i)] at le_one_sub_inv_mul
    rwa [le_inv_mul_iff₀ h']
  have bracket_quadratic_form_le : has_normalized_inverse_data ((1 + c⁻¹ / c' + c'⁻¹ / c') * B) (finite_type_of_open_fiber_point (arithmeticAction_1 γ.1 τ)) := by
    rintro (i | i) j
    · have := (le_div_iff₀' h').2 ((analytic_tensor_entry (.inl i) j).trans (inv_anti₀ hc (hr.2.1 i)))
      exact this.trans (by nlinarith)
    · have := (le_div_iff₀' h').2 ((analytic_tensor_entry (.inr i) j).trans (yb i))
      exact this.trans (by rw [mul_div_right_comm]; nlinarith)
  have definable_formula_exists_arrays := normalized_inverse_mul_symplectic _ _ bracket_quadratic_form_le
  rw [finite_type_of_open_fiber_point, mul_neg, ← mul_assoc, J_squared, neg_one_mul, neg_neg] at definable_formula_exists_arrays
  have := quadratic_norm_descent_bound l1 τ _ hr.1 _ 1 (integral_matrix_over_ring ℝ γ) zero_le_one (fun p q => (hb p q).trans (by nlinarith)) definable_formula_exists_arrays
    (fun x => by rw [norm_kernel_action_invariant exists_square_decomposition_of_quartic γ τ hτ, one_pow, one_mul]) 1 le_rfl
  rwa [one_mul, mul_one] at this

theorem exists_tensor_derivation_of_nondegenerate (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) {γ : GermExpressionBound (g + r)} (hγ : laurent_series_compatible γ) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) :
    ∃ (γ₀ : GermExpressionBound g) (b : is_admissible_matrix.is_projective_tensor_power g r ℚ) (c : IteratedIdealBounds r ℚ), exists_derivation_over_algebraic_extension γ.1 = rel_index_bound_and_finite_cover (exists_derivation_over_algebraic_extension γ₀.1) b c ∧ local_component_lifting (arithmeticAction_1 γ.1 T) = arithmeticAction_1 γ₀.1 (local_component_lifting T) ∧
      exists_positive_trace_ratio b = elliptic_quotient_parameter (arithmeticAction_1 γ.1 T) - integral_matrix_over_ring ℝ γ₀ * elliptic_quotient_parameter T ∧
      exists_positive_trace_ratio c = (is_semisimple_ad_of_commuting (arithmeticAction_1 γ.1 T)).map re - (is_semisimple_ad_of_commuting T).map re - (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) (integral_matrix_over_ring ℝ γ₀ * elliptic_quotient_parameter T) := by
  obtain ⟨p, γ₀, -, -, e1, -⟩ := (dot_product_singleton_words g r).2.2.1 γ hγ
  obtain ⟨α, h0, b, c, hc, e⟩ := (((dot_product_singleton_words g r).1 ℚ).1 _).1 p
  obtain rfl : exists_derivation_over_algebraic_extension γ₀.1 = α := (congrArg exists_derivation_over_algebraic_extension e1).trans ((congrArg algebraic_descent_of_valuation_tests e).trans (((dot_product_singleton_words g r).1 ℚ).2.2 α h0 b c).1)
  obtain ⟨t1, t2, -⟩ := (ad_cube_apply_eq_ad_apply g r).1 T hT
  have e2 : toR (exists_derivation_over_algebraic_extension γ₀.1) = integral_matrix_over_ring ℝ γ₀ := by ext i j; simp [toR, exists_derivation_over_algebraic_extension, integral_matrix_over_ring]
  have k := ((ad_cube_apply_eq_ad_apply g r).2.1 (local_component_lifting T) hT.2 (elliptic_quotient_parameter T) _ t2).2.2.2.2 _ h0 b c hc
  rw [t1, ← e, ← (exists_square_decomposition_of_quartic _).1, e2] at k
  obtain ⟨-, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, -⟩ := (ad_cube_apply_eq_ad_apply g r).2.1 _ (((exists_square_decomposition_of_quartic g).2.2.2 _ h0).2 (local_component_lifting T) hT.2).1 (integral_matrix_over_ring ℝ γ₀ * elliptic_quotient_parameter T + exists_positive_trace_ratio b)
    (is_semisimple_ad_of_commuting T + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) (integral_matrix_over_ring ℝ γ₀ * elliptic_quotient_parameter T))) (t2.add (IsSymm.map (IsSymm.add (hc.map _) (IsSymm.smul (by
      simp only [IsSymm, bilinear_operation_bound, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_assoc]
      abel) _)) _))
  rw [← k] at mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero u4
  refine ⟨γ₀, b, c, e, by rw [mem_subfield_of_algebraic_sequence, (exists_square_decomposition_of_quartic g).1], by rw [triple_sub_one_mul_eq_zero, add_sub_cancel_left], ?_⟩
  rw [u4]
  generalize (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) (integral_matrix_over_ring ℝ γ₀ * elliptic_quotient_parameter T) = x
  ext i j
  simp [exists_nonzero_twisted_power_sum]

theorem matrix_differential_of_continuation (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (determinant_product_equations_of_pos : binary_relation_polynomials) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) : matrix_differential_condition_3 := by
  intro g r c hc
  obtain ⟨K, hK, H⟩ := normalized_inverse_of_reduced_period l1 exists_square_decomposition_of_quartic determinant_product_equations_of_pos g hc
  let ι := {x : WittCoordinateLift (g + r) × GermExpressionBound (g + r) × ℝ // x.1 ∈ theta_coordinate_value_pow_four_transform g r ∧ 2 ≤ x.2.2 ∧ block_matrix_data x.2.2 x.1 ∧ laurent_series_compatible x.2.1 ∧
    period_matrix_bound_3 c (arithmeticAction_1 x.2.1.1 x.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : ∀ i, 2 ≤ B i := fun i => i.2.2.1
  choose γ₀ b s e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff using fun i : ι => exists_tensor_derivation_of_nondegenerate exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply i.2.2.2.2.1 i.2.1
  have p1 : theta_conjugation_relation B fun i => integral_matrix_over_ring ℝ (γ₀ i) := theta_conjugation_relation.theta_relation_of_weighted_norm ((weighted_norm_bound.const hB K).mul (weighted_norm_bound.analytic_at_matrix_of hB)) fun i =>
    H _ i.2.1.2 _ _ (one_le_two.trans (hB i)) i.2.2.2.1.1 (by have := i.2.2.2.2.2.2.1; rwa [e2 i] at this)
  have p2 := p1.mul hB (theta_conjugation_relation.theta_relation_of_weighted_norm (weighted_norm_bound.analytic_at_matrix_of hB) fun i : ι => i.2.2.2.1.2.1)
  have projection_eq_of_bracket_eq_zero : theta_conjugation_relation B fun i => exists_positive_trace_ratio (b i) := ((theta_conjugation_relation.theta_relation_of_weighted_norm (F := fun i : ι => elliptic_quotient_parameter (arithmeticAction_1 i.1.2.1.1 i.1.1)) (weighted_norm_bound.const hB 1)
    fun i => i.2.2.2.2.2.2.2.1).fg_adjoin_and_is_transcendence_basis hB p2).congr spe_100
  have transpose_mul_form_eq_form_mul : theta_conjugation_relation B fun i => (is_semisimple_ad_of_commuting (arithmeticAction_1 i.1.2.1.1 i.1.1)).map re := theta_conjugation_relation.theta_relation_of_weighted_norm (weighted_norm_bound.const hB 1) fun i => i.2.2.2.2.2.2.2.2
  have closed_pair_orbit_bound : theta_conjugation_relation B fun i => exists_positive_trace_ratio (s i) := ((transpose_mul_form_eq_form_mul.fg_adjoin_and_is_transcendence_basis hB (theta_conjugation_relation.theta_relation_of_weighted_norm (weighted_norm_bound.analytic_at_matrix_of hB) fun i : ι => i.2.2.2.1.2.2).chain_of_injective_reindexing).fg_adjoin_and_is_transcendence_basis hB
    ((((p2.trdeg_of_independent_coordinate_polynomials.mul hB (theta_conjugation_relation.const hB _)).mul hB projection_eq_of_bracket_eq_zero).fg_adjoin_and_is_transcendence_basis hB ((projection_eq_of_bracket_eq_zero.trdeg_of_independent_coordinate_polynomials.mul hB (theta_conjugation_relation.const hB _)).mul hB p2)).smul hB _)).congr finite_prime_condition_of_max_valuation_diff
  have bracket_quadratic_form_le : theta_conjugation_relation B fun i => exists_derivation_over_algebraic_extension (γ₀ i).1 := fun p q => (p1 p q).hei_100 fun i =>
    ((Int.norm_cast_rat _).trans (Int.norm_cast_real _).symm).le
  have eva_104 : theta_conjugation_relation B b := fun p q => (projection_eq_of_bracket_eq_zero p q).hei_100 fun i => (Rat.norm_cast_real _).ge
  have normal_level_polynomial_bound : theta_conjugation_relation B s := fun p q => (closed_pair_orbit_bound p q).hei_100 fun i => (Rat.norm_cast_real _).ge
  have definable_determinant_product_equations := eva_104.trdeg_of_independent_coordinate_polynomials.mul hB (theta_conjugation_relation.const hB (J (Fin g) ℚ))
  have h_loc_15742 : theta_conjugation_relation B fun i => rel_index_bound_and_finite_cover (exists_derivation_over_algebraic_extension (γ₀ i).1) (b i) (s i) := theta_conjugation_relation.sub' (theta_conjugation_relation.auxiliary_polynomial_bounds_pow bracket_quadratic_form_le (theta_conjugation_relation.exists_independent_test_columns (theta_conjugation_relation.const hB 0) eva_104)
    (by rintro (p | p) q; exacts [(definable_determinant_product_equations.mul hB bracket_quadratic_form_le).exi_106 p q, weighted_norm_bound.const hB 0])
    (theta_conjugation_relation.auxiliary_polynomial_bounds_pow (theta_conjugation_relation.const hB 1) (normal_level_polynomial_bound.fg_adjoin_and_is_transcendence_basis hB ((definable_determinant_product_equations.mul hB eva_104).smul hB _)) (theta_conjugation_relation.const hB 0) (theta_conjugation_relation.const hB 1))) _ _
  have definable_exists_det_product : theta_conjugation_relation B fun i => i.1.2.1.1 := fun p q => ((h_loc_15742.congr e1) p q).hei_100 fun i => (Int.norm_cast_rat _).ge
  have h_loc_2431 : theta_conjugation_relation B fun i => i.1.2.1⁻¹.1 := ((theta_conjugation_relation.const hB _).mul hB definable_exists_det_product.trdeg_of_independent_coordinate_polynomials).mul hB (theta_conjugation_relation.const hB _)
  obtain ⟨e, he⟩ := (theta_conjugation_relation.exists_independent_test_columns definable_exists_det_product h_loc_2431).norm_sq_mul_pow_le_sum_of_squares hB
  exact ⟨e, fun T h1 γ B h2 h3 h4 h5 => ⟨fun p q => he ⟨(T, γ, B), h1, h2, h3, h4, h5⟩ p (.inl q),
    fun p q => he ⟨(T, γ, B), h1, h2, h3, h4, h5⟩ p (.inr q)⟩⟩

end is_admissible_matrix.galois_equivariant_correspondence_growth
