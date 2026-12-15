import P.ResidueMatrixCondition_M90018
import P.ExistsGaloisExtensionOfSolution_M52018

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P
open SiegelGeometry SiegelGeometry.finite_place_chordal_distance_properties PairedCoreConstructions Matrix Complex IntermediateField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem h_arg_4080.addition_formula_derivatives (continuous_polynomial_of_lie_reduction : coordinate_algebra_intermediate_integrality) {g M R₀ : ℕ} (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (hκ : g ≤ R₀) (pairing_bound_of_geometric_decay : PolynomialMatrix_4.graded_analytic_condition g M R₀) (lt : PolynomialMatrix_4.arithmetic_analytic_bound g M R₀)
    (ht : PolynomialMatrix_4.theta_frame_condition_2 g M R₀) : ∃ b ≤ PolynomialMatrix_4.E 2 R₀, ∀ (τ : WittCoordinateLift g) k, GeneratedFunctionAlgebra M k τ →
      ∃ N, BoundedCoefficientFamily τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
  have key : ∀ r : ℕ, ∃ b : ℕ, b ≤ PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images (99 * r) R₀ ∧ ∀ (τ : WittCoordinateLift g) k, GeneratedFunctionAlgebra M k τ → Module.finrank ℚ (subobject_of_weighted_submodule τ) < r →
      ∃ N, BoundedCoefficientFamily τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, Nat.zero_le _, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, β, ih⟩ := ih
      obtain ⟨a, complex_linear_part_basis⟩ : ∃ a, a = ((1 + R₀ + 1 + 1 + 1) * R₀ +
        (R₀ + (1 + (R₀ + 1 + 1) * R₀ + 1 + 1) * b + 1 + 1 + 1) * R₀) := ⟨_, rfl⟩
      have hb := nat_le_pow_of_real_bound a
      refine ⟨(2 + (2 * (a + 1) + 1) * (a + 1)) * 2, PolynomialMatrix_4.refinement_le_next hR (by
        rw [complex_linear_part_basis]; have := PolynomialMatrix_4.term_le_fibre_bound (99 * r) R₀; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters), fun τ k hk hr => ?_⟩
      clear β
      have e := (continuous_polynomial_of_lie_reduction g τ hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht τ k _ hk hN
      have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨𝔫, X, n0, valuation_eq_uniformizer_pow_2, nm, nn, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := pairing_bound_of_geometric_decay τ k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((pow_le_pow_mul_of_le_pow_1 (by positivity)
          (add_le_pow_add_succ_1 p2 (add_le_pow_add_succ_1 p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨τ₁, k₁, i₁, d₁, r₁, up⟩ := lt τ k 𝔫 X hk ((continuous_polynomial_of_lie_reduction g τ hk.1).2.2.2.2 𝔫 valuation_eq_uniformizer_pow_2 nm nn) nm n0 nd
        obtain ⟨N₁, c1, evr_100⟩ := ih τ₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (Module.finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (R₀ + 1 + 1) * R₀) := by
          refine (show _ ≤ (Module.finrank ℚ k : ℝ) * (X + 2) ^ R₀ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (pow_le_pow_mul_of_le_pow_1 (by positivity) (add_le_pow_add_succ_1 p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (Module.finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast evr_100).trans
          (pow_le_pow_mul_of_le_pow_1 (by positivity) (add_le_pow_add_succ_1 p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ R₀ by exact_mod_cast hN').trans ((pow_le_pow_mul_of_le_pow_1 (by positivity)
          (add_le_pow_add_succ_1 p2 (add_le_pow_add_succ_1 p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, β, key⟩ := key (Module.finrank ℚ (upper_half_plane_relation g ℚ) + 1)
  replace β := β.trans (PolynomialMatrix_4.refinement_le_second_stage (PolynomialMatrix_4.valuation_comparison_of_relations hR (by
    simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters)))
  exact ⟨b, β, fun τ k hk => key τ k hk (Nat.lt_succ_of_le (Submodule.finrank_le (subobject_of_weighted_submodule τ).toSubmodule))⟩

open PolynomialMatrix_4 in
theorem absolute_value_extension_of_valuation_reduction (num : finite_fiber_closure) : absolute_value_extension_condition_4 := by
  intro g R k τ s f o
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := s.2 g le_rfl
  have hM : 0 < norm_kronecker_eq_mul g := Nat.factorial_pos _
  have g_of_lefschetz_and_symmetric_operators := analytic_number_field_condition_holds g _ hM dvd_rfl
  have transfer_of_algebraic_independent_images : E 80 (E 20 (norm_kronecker_eq_mul g)) ≤ R := by
    rw [exp_iterate_add]
    exact ((iterate_le_ackermann_2 (lt_ack_right 5 _).le _).trans (ack_le_ack le_rfl (by norm_num))).trans bracket_quadratic_form_le
  clear bracket_quadratic_form_le
  generalize norm_kronecker_eq_mul g = M at hM g_of_lefschetz_and_symmetric_operators transfer_of_algebraic_independent_images
  generalize E 20 M = b at g_of_lefschetz_and_symmetric_operators transfer_of_algebraic_independent_images
  have definable_vector_combination := g_of_lefschetz_and_symmetric_operators.exi_138
  obtain ⟨e1, e2⟩ := analytic_condition_of_frame J.exists_bounded_generating_system matrix_finiteness_bound g M b g_of_lefschetz_and_symmetric_operators
  have lv : weighted_degree_sequence_condition.Ari_100 g M := ⟨dvd_trans ⟨4, rfl⟩ g_of_lefschetz_and_symmetric_operators.dvd, ⟨_, g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion, J.mem_witness_subsets_iff g M hM⟩, g_of_lefschetz_and_symmetric_operators.exists_independent_descent, _, e1⟩
  have h := J.height_comparison_of_auxiliary_hypotheses g M _ lv ⟨g_of_lefschetz_and_symmetric_operators.mono (le_expansion 30 b), e1, (com_108.eqn (weighted_degree_of_paired_core_1 ⟨⟩) com_108.cut g M b g_of_lefschetz_and_symmetric_operators lv).mono (up le_rfl)⟩
  rw [exp_iterate_add] at h
  obtain ⟨β, hβ, key⟩ := h_arg_4080.addition_formula_derivatives (finite_place_chordal_field_condition ⟨⟩) (definable_vector_combination.E _) (exists_alg_hom_of_relations _ g_of_lefschetz_and_symmetric_operators.standard_growth_le) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [exp_iterate_add] at hβ
  replace hβ : β ≤ R := (up hβ).trans transfer_of_algebraic_independent_images
  obtain ⟨C, hC, integral_base_of_positive_level⟩ := T.modular_condition_of_indicator_product nondegenerate_matrix_conditions_hold (finite_place_integral_extension ⟨⟩) (complex_matrix_reduction_consequences.dimension_eq complex_matrix_reduction_consequences.integral_finset) g M _ _ g_of_lefschetz_and_symmetric_operators.base hM b definable_vector_combination g_of_lefschetz_and_symmetric_operators.le.1 g_of_lefschetz_and_symmetric_operators.le.2
  have polynomial_criterion_of_valuation_bounds : 8 * M ^ 2 * C ≤ R := le_trans (up (con_101 (k := 1) definable_vector_combination
    (Le.mul (Le.mul Le.exists_exponential_counting_parameters (Le.pow (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 1 g_of_lefschetz_and_symmetric_operators.le.1)) Le.exists_exponential_counting_parameters)) (Le.measure_singleton_eq_zero hC)))) transfer_of_algebraic_independent_images
  clear transfer_of_algebraic_independent_images h e1 e2 hC
  have pr := exponential_is_primitive_root hM
  have sum_imaginary_smul_eq : IsIntegral ℚ _ := (pr.isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional sum_imaginary_smul_eq
  have derivation_eq_on_transcendence_basis : Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ ≤ 8 * M ^ 2 := by
    rw [adjoin.finrank sum_imaginary_smul_eq, ← Polynomial.cyclotomic_eq_minpoly_rat pr (by positivity), Polynomial.natDegree_cyclotomic]
    exact Nat.totient_le _
  obtain ⟨k₁, a, d₁⟩ := integral_base_of_positive_level τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance
    (le_sup_left (b := k) (mem_adjoin_simple_self _ _)) fun σ s => by
      obtain ⟨τ', u, γ, x, y⟩ := o.2 σ fun a m => s a (le_sup_right (b := k) m)
      exact ⟨τ', u, γ, x, Finset.mem_singleton.2 y⟩
  have d₂ : Module.finrank ℚ k₁ ≤ exists_uniform_valuation_bound_of_is_algebraic 1 R (Module.finrank ℚ k) := by
    refine le_trans ?_ ((num.2.1 0 R _ s.1).2.2 R le_rfl).1
    rw [Finset.card_singleton, mul_one] at d₁
    refine (d₁.trans (Nat.mul_le_mul_right _ ((finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ derivation_eq_on_transcendence_basis)))).trans ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (polynomial_criterion_of_valuation_bounds.trans ((Nat.le_mul_self R).trans (Nat.lt_pow_self (by norm_num)).le))
  obtain ⟨N, cN, hN⟩ := key τ k₁ a
  replace hN : N ≤ exists_uniform_valuation_bound_of_is_algebraic 2 R (Module.finrank ℚ k) := (hN.trans (Nat.pow_le_pow_right (by omega) hβ)).trans
    (num.1 0 1 2 R _ _ s.1 (by omega) (by omega) d₂)
  obtain ⟨γ, hγ⟩ := g_of_lefschetz_and_symmetric_operators.red.1 τ o.1
  have pow_100 := g_of_lefschetz_and_symmetric_operators.red.2.1 _ hγ
  obtain ⟨𝔥, a1, a2⟩ := (chordal_distance_level_subgroup ⟨⟩ g γ τ).1 N cN
  have exists_finite_level_representatives : (0 : ℝ) < SiegelGeometry.N.dist_le_of_rare_residue_error g := by exact_mod_cast SiegelGeometry.N.residue_error_bound_pos g
  obtain ⟨κ, hκ, determinant_bounds_of_local_subgroups⟩ := matrix_condition_of_trace lie_trace_nondegenerate polynomial_matrix_analytic_property g _ (one_div_pos.2 exists_finite_level_representatives) R s.1 (by omega)
    (by rw [one_div, inv_inv]; exact_mod_cast definable_formula_exists_arrays)
  have l : (N + 2) ^ κ ≤ exists_uniform_valuation_bound_of_is_algebraic 16 R (Module.finrank ℚ k) := (Nat.pow_le_pow_right (by omega) hκ).trans
    (num.1 13 2 16 R _ _ s.1 (by omega) (by omega) hN)
  refine ⟨γ, 𝔥, pow_100, a1, fun x m => Submodule.span_mono ?_
    ((determinant_bounds_of_local_subgroups 𝔥 _ ((polynomial_continuity_holds g _).2.1 𝔥 a1.1).1).1 N pow_100 a2 m)⟩
  rintro y ⟨mixed_anticommutator_eq_scaled_delta, z, y2, h_le_4472⟩
  exact ⟨mixed_anticommutator_eq_scaled_delta, z, y2, fun i j => (h_le_4472 i j).trans (by exact_mod_cast l)⟩

end TorsionPoints_1.P
