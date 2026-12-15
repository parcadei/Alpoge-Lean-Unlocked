import P.ExistsAnalyticLocalLeftInverse_M85912
import P.NormBoundOfEntryBound_M59278
import P.ReductionBounds_M55320

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticLinearRelations
open finite_scale_index NumberFieldPolynomials_5 Matrix Metric indexed_polynomial_row indexed_polynomial_row.GeometricallyPrimeLinearPresentation
local notation "log_growth_profile" => (Polynomial.X : Polynomial ℕ)

theorem hypersurface_norm_estimate {R a k c₁ c₂ : ℕ} (definable_vector_combination : ContainsSpecialLinear_1 R) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} (c : holds_after_finite_extension.HomogeneousConePresentation D) (st : norm_sq_mul_pow_le_sum_of_squares (fun _ : True => exists_uniform_cone_exponent c) k)
    (eventually_one_le_weighted_norm_sq : norm_bound_high_imaginary (fun h : hypersurface_size_condition_1 => exists_bounded_integral_vectors (D := D) h) c₁ c₂) (_ : c₁ ≤ R) (_ : c₂ ≤ R) (pr : prime_matrix_condition_25 D R) (valuation_bound_polynomial_eval : multivariate_polynomial_condition_29.frame_jacobian_det_lower_bound a R C)
    (valuation_det_le_of_span : dependent_automorphy_entries ℂ a c.B) (frame_residual : ‖D.y₀‖ ≤ a) : ∃ k₁ ≤ A 30 R, 1 ≤ k₁ ∧ polynomial_witness_bound C k k₁ R := by
  have : R ≤ R := le_rfl
  have local_pair_relation : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) definable_vector_combination)
  obtain ⟨e, e1, he⟩ := exists_power_dominating_polynomial (((log_growth_profile * (R * (1 + R * (1 + log_growth_profile))) ^ R + 1 + 3) ^ c₁ + 2) ^ c₂ +
    (log_growth_profile * (R * (1 + R * (1 + log_growth_profile))) ^ R + 1 + 3) ^ c₁ + (1 + R * (1 + log_growth_profile)) + R * (log_growth_profile + R))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at he
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at e1
  refine ⟨e + 1, NumberFieldPolynomials_5.ad definable_vector_combination (e1.trans (by repeat' first | exact polynomial_sum_range_bound ‹_› | exact up ‹_› | exact algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply NumberFieldPolynomials_5.ad definable_vector_combination | apply exists_bounded_conjugate_cocharacter definable_vector_combination | apply exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply trace_mul_nilpotent_eq_zero definable_vector_combination)) (algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)), e.succ_pos, fun y V B X mul_vec_eq_zero_of_det_ne_zero o d log_product_ratio_le_matrix_bound is_degree_bound dp => ?_⟩
  replace he := (he X log_product_ratio_le_matrix_bound).trans (pow_le_pow_right₀ (by linarith) (e.le_add_right 1))
  generalize X ^ (e + 1) = Z at he ⊢
  obtain ⟨v, v2⟩ := ((count_le_succ_height_mul_pi D V y o).2.1 B).1 d
  obtain ⟨K, v1, s0⟩ : ∃ K : ℕ, (∀ i j, |(v i j : ℝ)| ≤ K) ∧ K ≤ X * (R * (1 + R * (1 + X))) ^ R + 1 :=
    ⟨_, fun i j => (pr V y B v o v2 i j).trans (Nat.le_ceil _), (Nat.ceil_lt_add_one (mul_nonneg B.cast_nonneg multivariate_polynomial_condition_29.annihilator_bound_pos.le)).le.trans (by
      unfold multivariate_polynomial_condition_29.exi_101; gcongr)⟩
  obtain ⟨n, t, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := eventually_one_le_weighted_norm_sq V y K o (mem_span_of_bounded_multiple o d.1 (fun i j => by exact_mod_cast v1 i j) v2.2)
  generalize X * (R * (1 + R * (1 + X))) ^ R + 1 = P at s0 he
  have s1 : (((K + 3) ^ c₁ : ℕ) : ℝ) ≤ (P + 3) ^ c₁ := by push_cast; gcongr
  have s2 : ((((K + 3) ^ c₁ + 2) ^ c₂ : ℕ) : ℝ) ≤ ((P + 3) ^ c₁ + 2) ^ c₂ := by push_cast; gcongr
  generalize (K + 3) ^ c₁ = B₂ at s1 s2 t2
  generalize (B₂ + 2) ^ c₂ = Y at s2 t2
  have det_102 : 0 ≤ R * (X + R) := mul_nonneg local_pair_relation.le (by linarith)
  have dominates_ackermann_of_graded_generators := norm_nonneg y
  have inv_seven_mem_valuation_subring : (0 : ℝ) ≤ B₂ := B₂.cast_nonneg
  have h_loc_5823 : (0 : ℝ) ≤ Y := Y.cast_nonneg
  have h_loc_2295 := Real.add_one_le_exp Z
  refine ⟨Y, by linarith, st _ _ V y _ Y n t (by linarith) o (by linarith) (by linarith) t1 (fun l => ⟨(t2 l).1, fun i =>
    le_trans (by exact_mod_cast (t2 l).2.1 i) (by linarith : (B₂ : ℝ) ≤ _), (t2 l).2.2⟩) matrix_submodule_bound_combined integral_base_of_positive_level fun g bounded_relation_complexity_of_section_coordinate hg => ?_⟩
  obtain ⟨i₀, I, -, -, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := valuation_bound_polynomial_eval c valuation_det_le_of_span _ ⟨analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients, frame_residual⟩ g _ bounded_relation_complexity_of_section_coordinate rfl
  have r : (Real.exp Z)⁻¹ ≤ (multivariate_polynomial_condition_29.exists_valuation_witnesses C (g *ᵥ D.y₀) / R) ^ R := by
    rw [hg, ← Real.exp_neg]
    refine (Real.exp_le_exp.2 (by linarith : -Z ≤ R * (-X - R))).trans ((Real.exp_nat_mul _ _).trans_le
      (pow_le_pow_left₀ (Real.exp_pos _).le ?_ _))
    rw [Real.exp_sub]
    exact div_le_div₀ ((Real.exp_pos _).le.trans dp) dp local_pair_relation (by linarith [Real.add_one_le_exp (R : ℝ)])
  exact ⟨i₀, I, bracket_quadratic_form_le.mono (ball_subset_ball r), fun v m => (definable_formula_exists_arrays v (ball_subset_ball r m)).2, r.trans eva_104⟩

theorem exists_bounded_polynomial_lift_2 {D : IsHypersurfacePresentation} {R : ℕ} (s : HeightGrowthBounds D R) : NumberFieldPolynomials_5.PolynomialExpressionBound D R :=
  ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩

theorem graded_frame_theta_estimate (weighted_projectors_mul_inverse : SiegelGeometry.F.zilber_pink_height_bound_13) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (fr : number_field_polynomial_bound.continuous_measure_condition) (el : number_field_polynomial_bound.hypersurface_size_condition_1) (ke : number_field_polynomial_bound.field_integral_degree_bound_condition) (pi : number_field_polynomial_bound.finite_matrix_compatibility) (eval_sum_smul_basis : matrix_prime_hypothesis)
    {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (g : GradedFractionGenerators F)
    (nm : ExplicitInequalities_1 F S) (cn : multivariate_polynomial_condition_29.smooth_continuity_condition_2 F) (ch : multivariate_polynomial_condition_29.differential_continuity_condition_36 F) (is_term_sum : multivariate_polynomial_condition_29.normal_level_definability_and_projection F) (p0 : prime_matrix_data F) (scaled_det_eq_of_mem_span : multivariate_polynomial_condition_29.signed_level_action_growth_bounds F S) (valuation_bound_polynomial_eval : multivariate_polynomial_condition_29.chart_jacobian_lower_bound F S) :
    prime_matrix_family S (mem_succ_of_bounded_iteration F) := fun D R b s l => by
  have definable_vector_combination := s.1
  have exi_145 := s.2.1.1
  have s' := multivariate_polynomial_condition_29.height_growth_bounds_iterate g s
  obtain ⟨c, valuation_det_le_of_span, -⟩ := (multivariate_polynomial_condition_29.valuation_derivation_principle.at ch g s 0 1).1
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, st⟩ := norm_bound_of_entry_bound (s' 9).1 c (s' 9).2.1.1 ((extension_test_set c).trans (s' 9).2.1.1) (prime_matrix_bound_of_height (s' 1) c valuation_det_le_of_span (multivariate_polynomial_condition_29.iterate_mono_3 g R))
    (multivariate_polynomial_condition_29.valuation_derivation_principle.at cn g s 0 9).2 fun i j => (K.box_parametrization_principle.arithmetic_valuation_condition_holds _ _ (valuation_det_le_of_span (i, j, ()))).1.trans (by
      exact_mod_cast (NumberFieldPolynomials_5.ad (s' 1).1 (j := 0) le_rfl (algebraic_relation_of_cofinite_specializations (s' 1).1 (by decide))).trans (multivariate_polynomial_condition_29.iterate_mono_3 g R))
  obtain ⟨c₁, a1, h1⟩ := pi ke D _ (s' 2).1 (exists_bounded_polynomial_lift_2 (s' 2)) (multivariate_polynomial_condition_29.valuation_derivation_principle.at p0 g s 0 2)
  obtain ⟨c₂, a2, h2⟩ := el D _ (s' 2).1 (exists_bounded_polynomial_lift_2 (s' 2)) ((eval_sum_smul_basis _ _ (s' 1).1 (le_trans (show _ ≤ A 9 R from by repeat' first | exact polynomial_sum_range_bound ‹_› | exact up ‹_› | exact algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply NumberFieldPolynomials_5.ad definable_vector_combination | apply mu definable_vector_combination | apply exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply trace_mul_nilpotent_eq_zero definable_vector_combination) (g.le R))).imp
    fun _ h => ⟨h.1.trans (multivariate_polynomial_condition_29.iterate_mono_3 g R), h.2⟩)
  obtain ⟨k₁, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, nd⟩ := hypersurface_norm_estimate (s' 9).1 count_le_succ_height_mul_pi c st (hypersurface_norm_bound_of_product h1 h2) (a1.trans (multivariate_polynomial_condition_29.iterate_mono_3 g R)) (a2.trans (multivariate_polynomial_condition_29.iterate_mono_3 g R))
    (multivariate_polynomial_condition_29.valuation_derivation_principle.at (submodule_bound_of_polynomial g is_term_sum) g s 0 9) (multivariate_polynomial_condition_29.valuation_derivation_principle.at valuation_bound_polynomial_eval g s 1 9) valuation_det_le_of_span (multivariate_polynomial_condition_29.valuation_derivation_principle.at is_term_sum g s 0 1).2.1
  exact (theta_hypersurface_degree_bound (s' 13).1 weighted_projectors_mul_inverse (fun e => (fr e).2.1) (shifted_commutator_sandwich_eq_zero.trans (multivariate_polynomial_condition_29.iterate_mono_3 g R)) (mul_106.trans (multivariate_polynomial_condition_29.iterate_mono_3 g R)) ad_mul_vec_eq_inclusion_mul_ad_mul_projection (s' 13).2.1.1
    ((exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination (abs_det_le_of_expression_bound definable_vector_combination (exists_bounded_polynomial_lift_2 s)) (algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide))).trans (multivariate_polynomial_condition_29.iterate_mono_3 g R (i := 0)))
    ((nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) definable_vector_combination⟩).r.trans (J.iterate_le_succ_level g (a := 1) (by decide) R)) (multivariate_polynomial_condition_29.valuation_derivation_principle.at scaled_det_eq_of_mem_span g s 0 9) nd).imp
      fun _ h => ⟨h.1.trans ((multivariate_polynomial_condition_29.iterate_mono_3 g R (k := 18)).trans (multivariate_polynomial_condition_29.iterate_le_of_le_ninety_nine g l)), h.2⟩
end PolynomialMethods.ArithmeticLinearRelations
