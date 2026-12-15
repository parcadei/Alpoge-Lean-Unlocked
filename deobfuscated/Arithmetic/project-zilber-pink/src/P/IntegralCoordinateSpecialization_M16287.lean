import P.SquareCornerBounds_M00159
import P.ExistsRingMapsWithNilpotentImages_M62718

set_option autoImplicit false
namespace PolynomialMatrix_4.U
open SiegelGeometry

theorem integral_coordinate_specialization (key : arithmetic_family_specialization_condition) (lv : multivariate_polynomial_condition_14) (par : polynomial_identity_condition_1) (down : mv_polynomial_elimination_condition) (trace_sum_mul_of_commute : arithmetic_family_polynomial_lifting) (polynomial_estimate_of_height_data : polynomial_support_condition_6) (cut : polynomial_degree_condition_11) (good : analytic_number_field_condition_1) (arithmetic_analytic_property : number_field_analytic_bound) (scaled_matrix_product_expansion : aeval_congruence_differentiability_condition) :
    PolynomialMethods.B.dedekind_field_condition_19 := fun g M hM hd => by
  obtain ⟨bM, polynomial_size_bound_5⟩ := contains_special_linear_of_level_dvd hM hd
  obtain ⟨analytic_at_of_local_condition, eq, -⟩ := polynomial_estimate_of_height_data.1 g M 0 hM hd
  have evr_100 : E 1 M ≤ exists_integral_lift_of_integer M := (error_le_of_box_approximation 1 M).trans (ack_le_ack le_rfl (by omega))
  have t := trace_sum_mul_of_commute g M _ (fun e => ack 6 (e + M + 40)) analytic_at_of_local_condition eq ((bM.E 1).mono evr_100)
    ((valuation_comparison_of_relations bM (Le.pow (Le.measure_singleton_eq_zero le_rfl) (Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero polynomial_size_bound_5)))).trans evr_100)
    (fun a b h => ack_le_ack le_rfl (by omega)) (fun x => le_trans (by omega) (lt_ack_right 6 _).le)
    (separating_levels_of_arithmetic_bounds key lv par down polynomial_estimate_of_height_data hM hd)
  have g_of_lefschetz_and_symmetric_operators := good g M hM hd
  have t' := scaled_matrix_product_expansion g M _ (exists_alg_hom_of_relations _ (g_of_lefschetz_and_symmetric_operators.low.trans g_of_lefschetz_and_symmetric_operators.le.1)) (arithmetic_analytic_property g M _ g_of_lefschetz_and_symmetric_operators)
  rw [exp_iterate_add, exp_iterate_add] at t'
  refine ⟨analytic_at_of_local_condition, t', fun δ V hc => ?_⟩
  obtain ⟨a, b, c⟩ := t δ V hc
  have n : ((fun e => E 1 (ack 6 (e + M + 40)))^[exists_integral_lift_of_integer M + 2] (δ + exists_integral_lift_of_integer M + 1)) ^ 2 ≤ ack 8 (δ + M) := by
    have mk : M ≤ exists_integral_lift_of_integer M := (le_expansion 1 M).trans evr_100
    have it : ∀ y, ContainsSpecialLinear_1 y → M ≤ y → ∀ n, A 1 y (5 * n) ((fun e => E 1 (ack 6 (e + M + 40)))^[n] y) := fun y h_loc_18709 my n => by
      induction n with
      | zero => exact A.measure_singleton_eq_zero le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact A.decode_assignment h_loc_18709 (A.bounded_aeval_of_common_denominator h_loc_18709 (Le.add (Le.add (Le.measure_singleton_eq_zero ih) (Le.measure_singleton_eq_zero (A.measure_singleton_eq_zero my))) Le.exists_exponential_counting_parameters)).le_succ_of_le_ack
    have my : M ≤ δ + exists_integral_lift_of_integer M + 1 := mk.trans ((Nat.le_add_left _ δ).trans (Nat.le_succ _))
    have h1 := A.bounded_aeval_of_common_denominator (bM.mono my) (Le.pow (Le.measure_singleton_eq_zero (it _ (bM.mono my) my (exists_integral_lift_of_integer M + 2))) (Le.exists_exponential_counting_parameters (a := 2)))
    refine h1.trans ?_
    have uniform_arithmetic_bounds : ContainsSpecialLinear_1 (δ + M) := bM.mono (Nat.le_add_left _ _)
    have h_loc_16343 : A 0 (δ + M) 3 (exists_integral_lift_of_integer M) := (A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.add (Le.measure_singleton_eq_zero (A.measure_singleton_eq_zero (Nat.le_add_left M δ))) Le.exists_exponential_counting_parameters)).le_succ_of_le_ack
    have h2 : A 0 (δ + M) 5 (δ + exists_integral_lift_of_integer M + 1 + (5 * (exists_integral_lift_of_integer M + 2) + 2)) :=
      A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.add (Le.add (Le.add (Le.measure_singleton_eq_zero (A.measure_singleton_eq_zero (Nat.le_add_right δ M))) (Le.measure_singleton_eq_zero h_loc_16343)) Le.exists_exponential_counting_parameters)
        (Le.add (Le.mul Le.exists_exponential_counting_parameters (Le.add (Le.measure_singleton_eq_zero h_loc_16343) Le.exists_exponential_counting_parameters)) Le.exists_exponential_counting_parameters))
    generalize δ + exists_integral_lift_of_integer M + 1 + (5 * (exists_integral_lift_of_integer M + 2) + 2) = z at h2 ⊢
    obtain ⟨w, hw⟩ : ∃ w, δ + M = w + 1 + 1 := ⟨δ + M - 2, by have : 65536 ≤ δ + M := uniform_arithmetic_bounds; omega⟩
    rw [hw] at h2 ⊢
    refine ackermann_step_le 7 (h2.trans ((ack_le_ack (show 0 + 6 ≤ 7 by norm_num) le_rfl).trans (ackermann_step_le 7 ?_)))
    exact le_trans (by omega) (add_lt_ack (7 + 1) w).le
  replace n := (Nat.le_self_pow two_ne_zero _).trans n
  have uniform_arithmetic_bounds : ContainsSpecialLinear_1 (δ + M) := bM.mono (Nat.le_add_left _ _)
  have m1 : A 2 (δ + M) 1 (M ^ (2 * g)) := (valuation_comparison_of_relations bM (Le.pow (Le.measure_singleton_eq_zero le_rfl) (Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero polynomial_size_bound_5)))).trans ((error_le_of_box_approximation 1 M).trans
    ((ack_le_ack (show 5 ≤ 7 by norm_num) le_rfl).trans (ackermann_step_le 7 (le_trans (by omega) (add_lt_ack (7 + 1) (δ + M)).le))))
  refine ⟨a, b.trans (n.trans (ack_le_ack le_rfl (Nat.le_add_right _ 3))), fun W hW => ?_⟩
  obtain ⟨𝒢, g1, g2⟩ := cut g M _ _ W analytic_at_of_local_condition (A.exi_138 uniform_arithmetic_bounds) m1 (n.trans (ack_le_ack le_rfl (Nat.le_add_right _ 1))) hW.1 (c W hW)
  exact ⟨𝒢, fun P p => ⟨(g1 P p).1.imp fun _ h => ⟨h.1.trans (A.map_bilinear_expression uniform_arithmetic_bounds le_rfl), h.2⟩, (g1 P p).2⟩, g2⟩

end PolynomialMatrix_4.U
