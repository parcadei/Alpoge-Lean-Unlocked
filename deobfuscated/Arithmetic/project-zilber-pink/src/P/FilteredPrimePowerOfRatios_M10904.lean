import P.NormKroneckerEqMul_M18682
import P.PrimeWindowOfMap_M07667
import P.AnalyticAtMatrixOf_M58825
import P.NormThetaTerm_M10616

set_option autoImplicit false

noncomputable section
namespace differentiable_function_integral_estimate.G
open SiegelGeometry SiegelGeometry.N PolynomialMatrix_4 PolynomialMatrix_4.G Matrix

theorem level_divisibility_of_arithmetic_family {k g M : ℕ} (h : Ari_100 k g M) : ContainsSpecialLinear_1 (g + 65536) ∧ (∀ a, 0 < a → a ≤ E k (g + 65536) → a ∣ M) ∧
    E k (g + 65536) ≤ M :=
  ⟨Nat.le_add_left _ _, fun _ h0 l => (Nat.dvd_factorial h0 l).trans h.2,
    (Nat.self_le_factorial _).trans (Nat.le_of_dvd h.1 h.2)⟩

theorem arithmetic_bound_of_coefficient_norm (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (analytic_extension_condition_73 : holds_for_admissible_forms.lie_commutator_closure_condition) (matrix_submodule_bound_combined : holds_for_admissible_forms.AdjointGeneratingTriple) (conn : holds_for_admissible_forms.cocharacter_continuation_condition) (analytic_condition_of_core_2 : holds_for_admissible_forms.analytic_invariant_coordinates_of_nonconstant)
    (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) {g M R : ℕ} (hM : 0 < M) (hR : ContainsSpecialLinear_1 R) (hg : g ≤ R) (exists_monic_division_degree_bound : ∀ a, 0 < a → a ≤ E 4 R → a ∣ M)
    (h_le_5598 : E 4 R ≤ M) : PolynomialMatrix_4.Num_100 g M (E 20 M) := by
  obtain ⟨h_loc_10644, hbase, hconj, log_height_le_of_size_bound, hrel⟩ := ofl_100
  have bM : ContainsSpecialLinear_1 M := (hR.E 4).mono h_le_5598
  have polynomial_size_bound_5 : g ≤ M := (exists_alg_hom_of_relations 4 hg).trans h_le_5598
  have tendsto_inv_pow_at_top_zero := residue_error_bound_pos g
  have r1 := reduced_period_matrix_mono hR hg
  have h_le_1938 : dist_le_of_rare_residue_error g ≤ M := le_trans (by omega) ((up r1).trans h_le_5598)
  have h_le_1636 : ∀ n, n ≤ E 1 R → degree_chain_index_product g n * residue_error_degree_bound g ∣ M := fun n hn => exists_monic_division_degree_bound _ (Nat.mul_pos (polynomial_degree_constant_pos g n) (number_field_constant_pos_1 g))
    (up (j := 2) (exp_iterate_add 1 1 R ▸ arithmetic_product_le (hR.E 1) (exists_alg_hom_of_relations 1 hg) (by omega) hn))
  obtain ⟨analytic_complexity_bound, evr_100, bounded_polynomial_projection⟩ := hbase g (dist_le_of_rare_residue_error g) M tendsto_inv_pow_at_top_zero hM ((dvd_mul_right _ _).trans (h_le_1636 _ (by omega)))
  obtain ⟨-, hlo_149, -⟩ := hbase g (8 * dist_le_of_rare_residue_error g) M (by omega) hM ((dvd_mul_right _ _).trans (h_le_1636 _ r1))
  have c0 : (0 : ℝ) < 1 / dist_le_of_rare_residue_error g := by positivity
  rw [show (1 : ℝ) / ((8 * dist_le_of_rare_residue_error g : ℕ) : ℝ) = 1 / dist_le_of_rare_residue_error g / 8 by push_cast; ring] at hlo_149
  have hL : Sig_100 g M (relation_witness_subsets g M) := ⟨hM, analytic_complexity_bound, _, _, _, by positivity, by linarith, by positivity,
    fun τ hτ => ((h_loc_10644 g).1 τ hτ).imp fun γ h => (h_loc_10644 g).2 _ h, invariant_orthogonality_of_pos g _ c0, hlo_149⟩
  have s1 := (log_height_le_of_size_bound g).2 M hM (exists_monic_division_degree_bound _ (log_height_le_of_size_bound g).1 (number_bound_le compatible_finite_matrix_operators hR hg (exists_uniform_auxiliary_threshold hR)))
  have s2 := vanishing_bound_le_of_approx compatible_finite_matrix_operators bM polynomial_size_bound_5 le_rfl (exists_uniform_auxiliary_threshold bM)
  have bracket_quadratic_form_le := (hrel g).2 M hM (exists_monic_division_degree_bound _ (hrel g).1 (up (genus_parameter_le hR hg)))
  have definable_formula_exists_arrays : rel g M ≤ E 20 M := up (bounded_degree_non_cm_reduction bM polynomial_size_bound_5 le_rfl)
  have e1 : exists_approx_of_decomposition_invariant g (dist_le_of_rare_residue_error g) ≤ E 20 M := up (approximation_bound_le bM polynomial_size_bound_5 h_le_1938)
  have mul_vec_eq_zero_of_det_ne_zero : matrix_parameter_bound FiniteMatrixOperators.size g M ≤ E 20 M := up s2.1
  have determinant_product_equations_of_pos : matrix_rank_bound FiniteMatrixOperators.size g ≤ E 20 M := up s2.2
  have h1 : M ≤ E 20 M := le_expansion 20 M
  have h2 : M ^ (2 * g) ≤ E 20 M := up (mul_lower_le_error bM polynomial_size_bound_5 le_rfl).2
  generalize E 20 M = b at definable_formula_exists_arrays e1 mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos h1 h2 ⊢
  generalize matrix_parameter_bound FiniteMatrixOperators.size g M = A at s1 mul_vec_eq_zero_of_det_ne_zero
  generalize matrix_rank_bound FiniteMatrixOperators.size g = B at s1 determinant_product_equations_of_pos
  have e0 : (0 : ℝ) < exists_approx_of_decomposition_invariant g (dist_le_of_rare_residue_error g) := Nat.cast_pos.2 (by unfold exists_approx_of_decomposition_invariant; positivity)
  have e2 : (exists_approx_of_decomposition_invariant g (dist_le_of_rare_residue_error g) : ℝ) ≤ b := Nat.cast_le.2 e1
  have spe_100 : 1 / (b : ℝ) ≤ 1 / exists_approx_of_decomposition_invariant g (dist_le_of_rare_residue_error g) := one_div_le_one_div_of_le e0 e2
  refine ⟨(up (mul_lower_le_error hR hg hg).1).trans h_le_5598, ⟨h1, h2⟩, exists_monic_division_degree_bound 64 (by norm_num) (le_trans (by norm_num) (hR.E 4)), hL,
    number_field_prime_condition_16.galois_action_on_level l1 exists_square_decomposition_of_quartic (fun L h h' => ?_) (hconj g) hM (h_le_1636 1 (by omega)), holds_for_admissible_forms.metric_bound_of_signed_realization deriv_eq_sub_base_value analytic_extension_condition_73 matrix_submodule_bound_combined conn analytic_condition_of_core_2 hL,
    ⟨(h_loc_10644 g).1, (h_loc_10644 g).2, h_le_1938.trans h1⟩, evr_100, fun τ hτ => ?_, fun τ k _ c₀ y shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection => ?_, fun c => ?_,
    fun e c => ?_⟩
  · obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, -⟩ := hbase g 1 L one_pos h h'
    rw [Nat.cast_one, div_one] at mul_106
    exact ⟨shifted_commutator_sandwich_eq_zero, _, mul_106⟩
  · obtain ⟨⟨i, shifted_commutator_sandwich_eq_zero⟩, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := bounded_polynomial_projection τ hτ
    refine ⟨⟨i, spe_100.trans shifted_commutator_sandwich_eq_zero⟩, fun i => (mul_106 i).trans e2, fun T hT => (ad_mul_vec_eq_inclusion_mul_ad_mul_projection T hT).trans ?_⟩
    exact mul_le_mul e2 (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right spe_100
      (Finset.sum_nonneg fun i _ => c0.le.trans (hτ.2.1 i))))) (Real.exp_pos _).le (Nat.cast_nonneg _)
  · refine (s1 τ k c₀ y shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection).trans (mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.2 mul_vec_eq_zero_of_det_ne_zero)
      (pow_le_pow_right₀ (Nat.one_le_cast.2 Module.finrank_pos) determinant_product_equations_of_pos) (by positivity) (Nat.cast_nonneg _)) ?_)
    exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k)))
  · obtain ⟨P, p0, zero_free_polydisc_iff_ring_bifiltration, complex_coordinate_components⟩ := bracket_quadratic_form_le.1 c
    exact ⟨P, p0, zero_free_polydisc_iff_ring_bifiltration.mono definable_formula_exists_arrays (pow_le_pow_right₀ one_le_two definable_formula_exists_arrays), fun τ hτ s => complex_coordinate_components s τ hτ⟩
  · obtain ⟨P, p0, zero_free_polydisc_iff_ring_bifiltration, complex_coordinate_components⟩ := bracket_quadratic_form_le.2 e c
    have hi : Function.Injective (algebraMap ℤ ℂ) := RingHom.injective_int _
    refine ⟨MvPolynomial.map (algebraMap ℤ ℂ) P, fun h => p0 (MvPolynomial.map_injective _ hi (h.trans (map_zero _).symm)),
      le_trans ?_ ((p1 _ P _ _ zero_free_polydisc_iff_ring_bifiltration).1.trans definable_formula_exists_arrays), fun τ hτ s => ?_⟩
    · exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
    · rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, g_of_lefschetz_and_symmetric_operators, ← det_transpose]
      exact complex_coordinate_components s τ hτ

def prime_power_window_of_arithmetic_family : Prop := ∀ g M, Ari_100 5 g M → PolynomialMatrix_4.Num_100 g M (E 20 M)

theorem arithmetic_family_valuation_bound (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (analytic_extension_condition_73 : holds_for_admissible_forms.lie_commutator_closure_condition) (matrix_submodule_bound_combined : holds_for_admissible_forms.AdjointGeneratingTriple) (conn : holds_for_admissible_forms.cocharacter_continuation_condition) (analytic_condition_of_core_2 : holds_for_admissible_forms.analytic_invariant_coordinates_of_nonconstant)
    (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) {g M : ℕ} (h : Ari_100 4 g M) : PolynomialMatrix_4.Num_100 g M (E 20 M) :=
  arithmetic_bound_of_coefficient_norm l1 exists_square_decomposition_of_quartic deriv_eq_sub_base_value analytic_extension_condition_73 matrix_submodule_bound_combined conn analytic_condition_of_core_2 p1 h.1 (Ari_100.exi_138 g) (Nat.le_add_right _ _) (fun _ => h.dvd_of_eval_norm_le) h.le

theorem polynomial_bound_of_scaled_corrections (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (analytic_extension_condition_73 : holds_for_admissible_forms.lie_commutator_closure_condition) (matrix_submodule_bound_combined : holds_for_admissible_forms.AdjointGeneratingTriple) (conn : holds_for_admissible_forms.cocharacter_continuation_condition) (analytic_condition_of_core_2 : holds_for_admissible_forms.analytic_invariant_coordinates_of_nonconstant)
    (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) : prime_power_window_of_arithmetic_family := fun _ _ h => arithmetic_family_valuation_bound l1 exists_square_decomposition_of_quartic deriv_eq_sub_base_value analytic_extension_condition_73 matrix_submodule_bound_combined conn analytic_condition_of_core_2 p1 (h.mono (by norm_num) le_rfl)

theorem filtered_prime_power_of_ratios {g M : ℕ} (τ : WittCoordinateLift g) (c : FiniteRelationWitnesses g M) (z : Fin g → ℂ) :
    is_admissible_matrix.galois_equivariant_correspondence_growth.tendsto_padic_of_pow_dvd_sub M τ c z = is_admissible_matrix.B.filtered_prime_power_condition τ (fun i => ((c i : ℕ) : ℝ) / M) z := by
  refine tsum_congr fun n => ?_
  have ha : (fun j => -((((c (.inr j) : ℕ) : ℚ) / M : ℚ) : ℂ)) = -is_admissible_matrix.B.is_term_grouped_coefficients fun i => ((c i : ℕ) : ℝ) / M := by
    funext j; simp [is_admissible_matrix.B.is_term_grouped_coefficients]
  have hb : (fun j => ((((c (.inl j) : ℕ) : ℚ) / M : ℚ) : ℂ)) = is_admissible_matrix.B.box_divisibility_of_separation fun i => ((c i : ℕ) : ℝ) / M := by
    funext j; simp [is_admissible_matrix.B.box_divisibility_of_separation]
  have hu : (fun j => (n j : ℂ) + -((((c (.inr j) : ℕ) : ℚ) / M : ℚ) : ℂ)) =
      is_admissible_matrix.B.exists_bounded_integer_scaling n - is_admissible_matrix.B.is_term_grouped_coefficients fun i => ((c i : ℕ) : ℝ) / M := by
    funext j; simp [is_admissible_matrix.B.is_term_grouped_coefficients, is_admissible_matrix.B.exists_bounded_integer_scaling, sub_eq_add_neg]
  simp only []
  rw [hu, ha, hb, is_admissible_matrix.B.theta_series_term_1, neg_dotProduct]
  congr 1; ring

open SiegelGeometry.SchemeSetting_1 w_arith.AbelianHeights_1 MvPolynomial in
theorem exists_nonzero_bounded_integral_polynomial {g M : ℕ} (hM : 0 < M) (hd : polynomial_size_bound_2 g ∣ M) (f : Option (holds_for_admissible_forms.right_index_finset g) → FiniteRelationWitnesses g M) (c : Fin (g + 2) → FiniteRelationWitnesses g M) :
    ∃ P : MvPolynomial (Option (holds_for_admissible_forms.right_index_finset g) ⊕ Fin (g + 2)) ℤ, P ≠ 0 ∧ scalar_extension_condition_1.ClosedProjectiveEmbedding P (rel g M) (2 ^ rel g M) ∧
      ∀ τ ∈ exi_130 g, ∀ (z : Fin g → ℂ) (s s' : ℂ),
        aeval (Sum.elim (fun i => s * number_field_evaluation_estimate M τ (f i)) fun j => s' * is_admissible_matrix.galois_equivariant_correspondence_growth.tendsto_padic_of_pow_dvd_sub M τ (c j) z) P = 0 := by
  haveI : NeZero M := ⟨hM.ne'⟩
  obtain ⟨P, p0, pb, complex_coordinate_components⟩ := (RankOneRootRelations.quadratic_growth_ideal_property affine_ratio_relations hM hd).2.2.2 (fun i => exi_103 (f i))
    fun j => exi_103 (c j)
  obtain ⟨R, tendsto_inv_pow_at_top_zero, norm_leading_coeff_mul_le, is_analytic_over_of_involution_preserving⟩ := exists_projective_relation (n := 8 * M ^ 2) (by positivity) p0 (closed_embedding_of_bounded_equations pb)
    (fun o => (exists_integral_adjoint_separator (Sum.elim f c o))⁻¹) fun o => by rw [inv_pow, ex_reciprocal_pow_eq_one, inv_one]
  refine ⟨R, tendsto_inv_pow_at_top_zero, norm_leading_coeff_mul_le, fun τ hτ z s s' => is_analytic_over_of_involution_preserving _ ?_⟩
  refine Eq.trans (congrArg (fun x => aeval x P) (funext fun o => ?_)) (complex_coordinate_components ((s, s'), τ, z) hτ)
  rcases o with i | j
  · have := first_period_ne_zero_of_im_div_pos (f i)
    simp only [Sum.elim_inl, theta_value_eq_scaled_eval]; field_simp
  · have := first_period_ne_zero_of_im_div_pos (c j)
    simp only [Sum.elim_inr, filtered_prime_power_of_ratios, is_admissible_matrix.B.theta_value_transform]; field_simp

theorem arithmetic_matrix_bounds_le_envelope {R g D : ℕ} (hR : ContainsSpecialLinear_1 R) (hg : g ≤ R) (hD : D ≤ R) : ArithmeticMatrixBounds.matrix_card_bound g D ≤ E 1 R ∧ ArithmeticMatrixBounds.theta_degree_parameter g D ≤ E 1 R := by
  unfold ArithmeticMatrixBounds.matrix_card_bound ArithmeticMatrixBounds.theta_degree_parameter
  refine ⟨valuation_comparison_of_relations hR ?_, valuation_comparison_of_relations hR ?_⟩
  all_goals repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le | apply Le.max | apply Le.fg_adjoin_and_is_transcendence_basis | apply le_predicate_div_of_le) | exact Le.exists_exponential_counting_parameters

theorem polynomial_reduction_of_level_relations (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (analytic_extension_condition_73 : holds_for_admissible_forms.lie_commutator_closure_condition) (matrix_submodule_bound_combined : holds_for_admissible_forms.AdjointGeneratingTriple) (conn : holds_for_admissible_forms.cocharacter_continuation_condition) (analytic_condition_of_core_2 : holds_for_admissible_forms.analytic_invariant_coordinates_of_nonconstant)
    (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) (hq : ∀ g M, 0 < M → ∀ T, T ∈ relation_witness_subsets g M ↔ weighted_degree_sequence_condition.finite_witness_condition T) (pairing_bound_of_geometric_decay : analytic_bounds_of_prime_power_window) (eqn : analytic_number_field_bound) (ht : exponential_parameter_transfer) : square_corner_number_field_polynomial_condition := by
  intro g M h
  obtain ⟨hR, exists_monic_division_degree_bound, h_loc_565⟩ := level_divisibility_of_arithmetic_family h
  have hg : g ≤ g + 65536 := Nat.le_add_right _ _
  have hM := h.1
  generalize g + 65536 = R at hR exists_monic_division_degree_bound h_loc_565 hg
  have g_of_lefschetz_and_symmetric_operators := arithmetic_bound_of_coefficient_norm l1 exists_square_decomposition_of_quartic deriv_eq_sub_base_value analytic_extension_condition_73 matrix_submodule_bound_combined conn analytic_condition_of_core_2 p1 hM hR hg (fun a h0 l => exists_monic_division_degree_bound a h0 (up l)) ((up le_rfl).trans h_loc_565)
  have bM : ContainsSpecialLinear_1 M := (hR.E 6).mono h_loc_565
  have polynomial_size_bound_5 : g ≤ M := (exists_alg_hom_of_relations 6 hg).trans h_loc_565
  obtain ⟨e1, -⟩ := pairing_bound_of_geometric_decay g M _ g_of_lefschetz_and_symmetric_operators
  have lv : weighted_degree_sequence_condition.Ari_100 g M := ⟨dvd_trans ⟨4, rfl⟩ g_of_lefschetz_and_symmetric_operators.dvd, ⟨_, g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion, hq g M hM⟩, g_of_lefschetz_and_symmetric_operators.exists_independent_descent, _, e1⟩
  have e2 := eqn g M _ g_of_lefschetz_and_symmetric_operators lv
  rw [exp_iterate_add] at e1 e2
  have height_one_prime_weight : ∀ k, 50 ≤ k → uniform_level_bound_1 g M (E k M) := fun k hk =>
    ⟨g_of_lefschetz_and_symmetric_operators.mono (exp_bound_mono (by omega) M), e1.mono (exp_bound_mono hk M), e2.mono (exp_bound_mono (by omega) M)⟩
  have h1 := ht g M _ lv (height_one_prime_weight 55 (by norm_num))
  rw [exp_iterate_add] at h1
  have r1 := reduced_period_matrix_mono hR hg
  obtain ⟨tez_100, twm_100⟩ := arithmetic_matrix_bounds_le_envelope (D := dist_le_of_rare_residue_error g) (hR.E 1) (exists_alg_hom_of_relations 1 hg) (by omega)
  rw [exp_iterate_add] at tez_100 twm_100
  have lw := ArithmeticMatrixBounds.exponential_estimate_of_matrix_bounds (C := (E 95 M : ℕ)) (residue_error_bound_pos g) ((up tez_100).trans h_loc_565) (Nat.cast_le.2 (exists_alg_hom_of_relations 95 ((up twm_100).trans h_loc_565)))
  have definable_formula_exists_arrays : rel g M ≤ E 95 M := up (bounded_degree_non_cm_reduction bM polynomial_size_bound_5 le_rfl)
  refine ⟨⟨height_one_prime_weight 95 (by norm_num), h1⟩, ⟨g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion, ⟨one_div_pos.2 (Nat.cast_pos.2 (residue_error_bound_pos g)), fun τ hτ =>
    (g_of_lefschetz_and_symmetric_operators.red.1 τ hτ).imp fun γ h => g_of_lefschetz_and_symmetric_operators.red.2.1 _ h⟩, g_of_lefschetz_and_symmetric_operators.base, ⟨_, Nat.cast_pos.2 (hM.trans_le (le_expansion 95 M)), lw⟩, g_of_lefschetz_and_symmetric_operators.exists_independent_descent⟩,
    lw, fun f c => ?_⟩
  obtain ⟨P, p0, zero_free_polydisc_iff_ring_bifiltration, complex_coordinate_components⟩ := exists_nonzero_bounded_integral_polynomial hM (exists_monic_division_degree_bound _ (degree_relation_condition_polynomial_size_bound g).1 (up (genus_parameter_le hR hg))) f c
  exact ⟨P, p0, zero_free_polydisc_iff_ring_bifiltration.mono definable_formula_exists_arrays (pow_le_pow_right₀ one_le_two definable_formula_exists_arrays), complex_coordinate_components⟩

end differentiable_function_integral_estimate.G
