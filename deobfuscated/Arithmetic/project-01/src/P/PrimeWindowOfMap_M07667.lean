import P.CompatibleLevelOperators_M06135
import P.GaloisActionOnLevel_M35846
import P.PeriodQuadraticLatticeBound_M56065
import P.FgAdjoinAndIsTranscendenceBasis_M10022
import P.BinaryPolynomial_M45247

set_option autoImplicit false

noncomputable section
namespace PolynomialMatrix_4.G
open SiegelGeometry SiegelGeometry.N Matrix

theorem refinement_le_ack_four (k x : ℕ) : exists_ring_maps_with_nilpotent_images k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, refinement_succ_eq_mul, pow_add]
    have h1 : 2 ^ exists_ring_maps_with_nilpotent_images k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ exists_ring_maps_with_nilpotent_images k x = z at h1 ⊢
    omega

theorem iteration_le_ack_five {R x : ℕ} (h : R ≤ ack 5 x) (k : ℕ) : E k R ≤ ack 5 (x + 2 * k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show x + 2 * (k + 1) = x + 2 * k + 1 + 1 by ring, show 5 = 4 + 1 from rfl, ack_succ_succ, ack_succ_succ, growth_succ_1]
    refine (refinement_le_ack_four _ _).trans (ack_le_ack le_rfl (le_trans ?_ (ack_le_ack (show 2 ≤ 4 by norm_num) ih)))
    rw [ack_two]; omega

theorem linear_le_ack_five (g : ℕ) : 65536 + g ≤ ack 5 (g + 14) := by
  refine le_trans ?_ (ack_le_ack (show 3 ≤ 5 by norm_num) le_rfl)
  have h3 := g.lt_two_pow_self
  rw [ack_three, add_assoc, pow_add]
  generalize 2 ^ g = y at h3 ⊢
  omega

theorem prime_window_of_map (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (analytic_extension_condition_73 : holds_for_admissible_forms.lie_commutator_closure_condition) (matrix_submodule_bound_combined : holds_for_admissible_forms.AdjointGeneratingTriple) (conn : holds_for_admissible_forms.cocharacter_continuation_condition) (analytic_condition_of_core_2 : holds_for_admissible_forms.analytic_invariant_coordinates_of_nonconstant)
    (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) : analytic_number_field_condition_1 := by
  intro g M hM hd
  obtain ⟨h_loc_10644, hbase, hconj, log_height_le_of_size_bound, hrel⟩ := ofl_100
  obtain ⟨R, hR, hg, hA⟩ : ∃ R, ContainsSpecialLinear_1 R ∧ g ≤ R ∧ E 4 R ≤ ack 5 (g + 99) := ⟨65536 + g, Nat.le_add_right _ _,
    Nat.le_add_left _ _, (iteration_le_ack_five (linear_le_ack_five g) 4).trans (ack_le_ack le_rfl (by omega))⟩
  have exists_monic_division_degree_bound : ∀ a, 0 < a → a ≤ E 4 R → a ∣ M := fun a h0 h => (Nat.dvd_factorial h0 (h.trans hA)).trans hd
  have h_le_5598 : E 4 R ≤ M := hA.trans ((Nat.self_le_factorial _).trans (Nat.le_of_dvd hM hd))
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

end PolynomialMatrix_4.G
