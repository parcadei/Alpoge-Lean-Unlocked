import P.AffineRelationSystem_M16502
import P.ExistsPullbackGraphSubgroup_M34613
import P.ThetaHeightComparison_M82103

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.DirectSumDecomposition
open Matrix Complex MvPolynomial finite_scale_index ArithmeticMatrix ArithmeticMatrix.exponential_coordinate_list PeriodDomainRepresentation
open is_admissible_matrix (co)
open is_admissible_matrix.holds_for_admissible_forms (coordinate_locus coe_div_eq_coeff_div)

theorem coefficient_property_of_finite_expansion (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (d : form_zero_locus_characterization) (t : hypersurface_action_compatibility) (lc : analytic_polynomial_condition_11) (cut : polynomial_degree_condition_11) : integer_polynomial_root_and_separation_bounds := by
  classical
  intro g r M B κ _ θ c h_arg_1246 h_arg_1630 𝒯 l x Δ k u M0 lie_word_functional_list g_of_lefschetz_and_symmetric_operators b local_congruence_of_intertwining galois_valuation_estimate sum_mul_map_sub_sum fb com_109 ana_103 hb p m u0
  obtain ⟨G, Φ, π, exists_congruent_lift_of_small_coordinates⟩ := exists_iterate_stable_prime_subset a y d t lc (analytic_action_of_algebraic_data a).deriv_eq_sub_base_value M0 lie_word_functional_list galois_valuation_estimate
  obtain ⟨c₀, 𝒰, c0, chart_linear_comp_eq_transition, un⟩ := eventually_norm_sub_fderiv_le_second_variable a y (analytic_action_of_algebraic_data a) M0 g_of_lefschetz_and_symmetric_operators b local_congruence_of_intertwining (exists_congruent_lift_of_small_coordinates.im.2 m)
  obtain ⟨U, o⟩ := un _ G Φ π exists_congruent_lift_of_small_coordinates sum_mul_map_sub_sum
  have h_analytic_64 : ∀ c, AnalyticOnNhd ℂ (fun v => exists_generators_with_coordinate_ratios (co M) θ (Φ v) c) G.X := fun k v m => ((o.ana_103 v m).1 k.1).mul ((o.ana_103 v m).2 k.2)
  have n0 := local_congruence_of_intertwining.ne p (exists_congruent_lift_of_small_coordinates.im.2 m)
  obtain ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨o.om, o.x, o.analytic_coordinates_of_injective_deriv, o.conn⟩
  clear o un galois_valuation_estimate
  generalize exists_generators_with_coordinate_ratios (co M) θ = Θ at *
  generalize analytic_sequence_of_auxiliary_hypotheses l x = W at *
  have i : ∀ v ∈ G.X, Φ v ∈ W := fun v m => exists_congruent_lift_of_small_coordinates.im.1.le ⟨v, m, rfl⟩
  have key : ∀ k u, AnalyticOnNhd ℂ (fun v => u (Φ v)) G.X → finite_feature_condition W Θ k u → AffineRelationSystem W Θ (∏ c ∈ 𝒰, X c) k u := fun k u ana_103 hb =>
    ⟨hb, theta_height_comparison (exists_pullback_graph_subgroup a) exists_congruent_lift_of_small_coordinates c0 m chart_linear_comp_eq_transition def_101 ist_100 matrix_criterion_of_valuation_reduction parameter_product_le_1 h_analytic_64 ana_103 hb.1 hb.2 coefficient_condition_iff_scaled⟩
  refine cut _ _ _ _ _ _ _ _ _ fb m (by simpa only [map_prod, eval_X] using chart_linear_comp_eq_transition.2) n0 com_109 (fun c => key 1 _ (h_analytic_64 c) ⟨fun _ _ _ _ s e => by simp [e], 1,
    fun x _ => by simpa using norm_le_pi_norm (Θ x) c⟩) (fun L h => key k _ (fun v m => (ana_103 _ Φ v (exists_congruent_lift_of_small_coordinates.ana_103 v m).1
      ((G.op.eventually_mem m).mono i)).add (is_admissible_matrix.holds_for_admissible_forms.P.analytic_at_mv_polynomial_eval_of_coords (analyticAt_pi_iff.2 fun c => h_analytic_64 c v m) L))
        ⟨fun x j x' j' s e => by simp only [hb.1 x j x' j' s e, e, exists_polynomial_of_unit_derivative h, mul_add], ?_⟩) u0
  obtain ⟨⟨C, c⟩, C', c'⟩ := And.intro hb.2 (valuation_eval_le_coeff_sum_mul_pow h)
  exact ⟨C + C', fun x j => (norm_add_le _ _).trans ((add_le_add (c x j) (c' _)).trans_eq (add_mul _ _ _).symm)⟩
end ArithmeticAlgebra.DirectSumDecomposition
