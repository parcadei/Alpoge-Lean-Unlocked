import P.AdjointOrbitApproximation_M31386
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.ValuationBoundOfFourTermRelation_M18263
import P.LieSubalgebraPolynomialBound_M43306
import P.ReducedPeriodMatrixHeightBounds_M70019

set_option autoImplicit false
namespace PolynomialMethods.FiniteCoordinates
open SiegelGeometry PolynomialMatrix_4

theorem iterate_two_pow_le_ack {x : ℕ} : ack 5 (x + 999) ≤ A 2 x ∨ x < 999 := (lt_or_ge x 999).symm.imp_left fun h => by
  have : x + 999 ≤ ack 6 x := le_trans (by nlinarith [Nat.pow_le_pow_right (show 0 < x by omega) (show 2 ≤ x by omega)]) (NumberFieldPolynomials_5.optional_place_transition x)
  exact ack_le_ack (by decide) this
theorem lie_preservation_equations {x : ℕ} (B : ContainsSpecialLinear_1 x) {k : ℕ} (h : k ≤ 400 := by decide) : E k x ≤ A 2 x :=
  ((iterate_le_ackermann_2 (lt_ack_right 5 x).le k).trans (ack_le_ack le_rfl (by omega))).trans (iterate_two_pow_le_ack.resolve_right (not_lt.2 (le_trans (by decide) B)))
theorem exists_polynomial_relation_of_periodic (mem_witness_subsets_iff : ∀ g M, 0 < M → ∀ T, T ∈ relation_witness_subsets g M ↔ SiegelGeometry.weighted_degree_sequence_condition.finite_witness_condition T) (good : analytic_number_field_condition_1) (pairing_bound_of_geometric_decay : analytic_bounds_of_prime_power_window) (eqn : analytic_number_field_bound) (height_comparison_of_auxiliary_hypotheses : exponential_parameter_transfer) (arithmetic_relation_of_height_hypotheses : arithmetic_analytic_bound_of_theta_frame)
    (eval_eq_zero_of_mapped_theta_vanishing : lie_subalgebra_polynomial_bound) (n1 : polynomial_relation_hypothesis_1) (eight_mul_sq_le_add_three_cube : reduced_period_matrix_height_bounds) (mixed_sum_le_cube : polynomial_specialization_condition_54) : analytic_differentiability_condition_2 := fun g R B h => by
  have hM : 0 < 3 * PolynomialMatrix_4.norm_kronecker_eq_mul g := mul_pos three_pos (Nat.factorial_pos _)
  have m : 3 * PolynomialMatrix_4.norm_kronecker_eq_mul g ≤ A 4 R := NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)) (NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B ((ack_le_ack le_rfl (by omega)).trans
    (iterate_two_pow_le_ack.resolve_right (not_lt.2 (le_trans (by decide) B)))))
  have d3 : 3 ∣ 3 * PolynomialMatrix_4.norm_kronecker_eq_mul g := dvd_mul_right _ _
  have g_of_lefschetz_and_symmetric_operators := good g _ hM (dvd_mul_left _ _)
  generalize 3 * PolynomialMatrix_4.norm_kronecker_eq_mul g = M at *
  have exi_122 : E 20 M ≤ A 6 R := ((bound_mono_right 20 m).trans (lie_preservation_equations (NumberFieldPolynomials_5.exi_138 B))).trans_eq NumberFieldPolynomials_5.iterate_bound_add
  generalize E 20 M = b at g_of_lefschetz_and_symmetric_operators exi_122
  have definable_vector_combination := g_of_lefschetz_and_symmetric_operators.exi_138
  have u : ∀ {a k}, a ≤ E k b → k ≤ 400 → a ≤ A 9 R := fun p q =>
    NumberFieldPolynomials_5.up ((p.trans ((bound_mono_right _ exi_122).trans (lie_preservation_equations (NumberFieldPolynomials_5.exi_138 B) q))).trans_eq NumberFieldPolynomials_5.iterate_bound_add)
  obtain ⟨e1, e2⟩ := pairing_bound_of_geometric_decay g M b g_of_lefschetz_and_symmetric_operators
  have lv : SiegelGeometry.weighted_degree_sequence_condition.Ari_100 g M := ⟨dvd_trans ⟨4, rfl⟩ g_of_lefschetz_and_symmetric_operators.dvd, ⟨_, g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion, mem_witness_subsets_iff g M hM⟩, g_of_lefschetz_and_symmetric_operators.exists_independent_descent, _, e1⟩
  have t := height_comparison_of_auxiliary_hypotheses g M _ lv ⟨g_of_lefschetz_and_symmetric_operators.mono (le_expansion 30 b), e1, (eqn g M b g_of_lefschetz_and_symmetric_operators lv).mono (up le_rfl)⟩
  rw [exp_iterate_add] at t
  have c := arithmetic_relation_of_height_hypotheses g M _ (definable_vector_combination.E _) (exists_alg_hom_of_relations _ g_of_lefschetz_and_symmetric_operators.standard_growth_le) hM (exists_alg_hom_of_relations _ g_of_lefschetz_and_symmetric_operators.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) t
  rw [exp_iterate_add] at c
  have io : Fintype.card (power_series_order_ideal g) ≤ E 1 b := by
    rw [Fintype.card_sum, Fintype.card_fin]; exact valuation_comparison_of_relations definable_vector_combination (.add (.measure_singleton_eq_zero g_of_lefschetz_and_symmetric_operators.standard_growth_le) (.measure_singleton_eq_zero g_of_lefschetz_and_symmetric_operators.standard_growth_le))
  have exists_finite_level_representatives : (0 : ℝ) < 1 / SiegelGeometry.N.dist_le_of_rare_residue_error g := one_div_pos.2 (by exact_mod_cast SiegelGeometry.N.residue_error_bound_pos g)
  obtain ⟨c₁, p1, determinant_product_equations_of_pos⟩ := eight_mul_sq_le_add_three_cube g _ exists_finite_level_representatives b definable_vector_combination g_of_lefschetz_and_symmetric_operators.standard_growth_le (by rw [one_div, inv_inv]; exact_mod_cast g_of_lefschetz_and_symmetric_operators.red.2.2)
  obtain ⟨c₂, p2, s1⟩ := n1 (power_series_order_ideal g) c₁ determinant_product_equations_of_pos.1 _ (definable_vector_combination.E 2) (up io) p1
  rw [exp_iterate_add] at p2
  have curve_point_vanishing_of_fiber_hypotheses := lt_min determinant_product_equations_of_pos.1 s1.1
  obtain ⟨C, projection_eq_of_bracket_eq_zero, det_102⟩ := mixed_sum_le_cube (power_series_order_ideal g × power_series_order_ideal g) _ (pow_pos curve_point_vanishing_of_fiber_hypotheses 2) _ (definable_vector_combination.E 4) (by
    rw [Fintype.card_prod]; exact con_101 definable_vector_combination (.mul (.measure_singleton_eq_zero (up io)) (.measure_singleton_eq_zero (up io)))) (by
    rw [← inv_pow]
    refine le_succ_iterate_of_abs_le definable_vector_combination (.pow (.measure_singleton_eq_zero (inv_pos.2 curve_point_vanishing_of_fiber_hypotheses).le ?_) .exists_exponential_counting_parameters)
    rcases min_choice c₁ c₂ with e | e <;> rw [e]
    exacts [le_exp_bound_of_le p1, p2])
  rw [exp_iterate_add] at projection_eq_of_bracket_eq_zero
  exact ⟨u io (by decide), ⟨M, NumberFieldPolynomials_5.up m, hM, (Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 3) (n := 4) (by decide) d3
    (dvd_trans ⟨16, rfl⟩ g_of_lefschetz_and_symmetric_operators.dvd) :), ⟨_, _, g_of_lefschetz_and_symmetric_operators.base⟩, g_of_lefschetz_and_symmetric_operators.exists_independent_descent, _, u le_rfl (by decide), _, u le_rfl (by decide), c⟩,
    (eval_eq_zero_of_mapped_theta_vanishing g b definable_vector_combination g_of_lefschetz_and_symmetric_operators.standard_growth_le).imp fun _ p => ⟨u p.1 (by decide), p.2⟩, _, c₁, c₂, C,
    ⟨exists_finite_level_representatives, fun τ m => (g_of_lefschetz_and_symmetric_operators.red.1 τ m).imp fun _ => g_of_lefschetz_and_symmetric_operators.red.2.1 _⟩, determinant_product_equations_of_pos, s1, det_102, projection_eq_of_bracket_eq_zero.trans (Nat.cast_le.2 (u le_rfl (by decide)))⟩
end PolynomialMethods.FiniteCoordinates
