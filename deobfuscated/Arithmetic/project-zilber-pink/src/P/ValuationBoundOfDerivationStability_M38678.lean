import P.RelationFactorialBound_M79855

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.DirectSumDecomposition
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix.S MvPolynomial
open ArithmeticMatrix hiding FiniteRelationWitnesses
open SiegelGeometry (WittCoordinateLift FiniteRelationWitnesses power_series_order_ideal exi_130 number_field_evaluation_estimate Sig_100 relation_witness_subsets)
open is_admissible_matrix (co theta_coordinate_value_pow_four_transform is_semisimple_ad_of_commuting local_component_lifting is_admissible_complex_matrix analytic_index_space)
open PolynomialMatrix_4 (E Le ContainsSpecialLinear_1 con_101 valuation_comparison_of_relations exists_alg_hom_of_relations)
open PolynomialMethods.B
variable {g M R : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}

theorem valuation_bound_of_derivation_stability (lv : F.CanonicalHeights_1) (go : differentiable_function_integral_estimate.square_corner_number_field_polynomial_condition) (commuting_span_involution_bound : bounded_iterate_growth_witness) (sp : algebraic_ratio_approximation) (map_mul_epsilon_eq : corner_polynomial_specialization_condition) (mu : square_corner_polynomial_reduction_condition) : polynomial_atlas_analytic_regularity := by
  intro n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R matrix_transform_bound_mono_1 cs affine_lie_morphism_of_torsion_fixed q0 rational_matrix_to_real_1 bal exists_uniform_length_of_degree_growth
  have G := (go g' M (exists_uniform_length_of_degree_growth.mono (by norm_num) le_add_self)).good
  have l := G.field_tower_polynomial_criterion
  obtain ⟨h_loc_15100, cont_diff_at_smul_fderiv_apply, -⟩ : PolynomialMethods.HeightGrowthBounds B.D R := matrix_transform_bound_mono_1.2.2.1.1
  replace h_loc_15100 : ContainsSpecialLinear_1 R := h_loc_15100
  obtain ⟨R', h⟩ := exists_nat_ge ‖B.D.y₀‖
  have galois_valuation_estimate : SquareCornerBounds B.D (R + R') := ⟨h_loc_15100.mono le_self_add, ⟨cont_diff_at_smul_fderiv_apply.1.trans le_self_add, fun i j k => (cont_diff_at_smul_fderiv_apply.2 i j k).trans (Int.ofNat_le.2 le_self_add)⟩,
    _, mem_connectedComponentIn B.D.mem, fun i => (norm_le_pi_norm _ i).trans (h.trans (Nat.cast_le.2 le_add_self))⟩
  obtain ⟨_, -, hc⟩ := commuting_span_involution_bound B.D g' m c _ galois_valuation_estimate ⟨cs.1.trans le_self_add, cs.2.1.trans le_self_add,
    fun _ _ _ => log_height_monomials_le_1 (cs.2.2.1 _ _ _) le_self_add, fun _ _ _ => log_height_monomials_le_1 (cs.2.2.2 _ _ _) le_self_add⟩ q τ q0 bal affine_lie_morphism_of_torsion_fixed
  obtain ⟨y, u, tr, -⟩ := sp _ _ galois_valuation_estimate
  obtain ⟨𝒥, exists_rational_intertwiner_of_weight_vanishing⟩ := map_mul_epsilon_eq _ _ _ _ _ _ y u hc tr
  have ms := fun y u => (affine_lie_morphism_of_torsion_fixed y u).1.1
  obtain ⟨C, C0, hC⟩ := exists_norm_sq_det_identity exists_rational_intertwiner_of_weight_vanishing ms
  have evr_100 := relation_factorial_bound (cs.1.trans (le_self_add : R ≤ R + M)) le_add_self
  have combine_algebra_blocks := (mu g' M _ l).1
  have M0 := exists_uniform_length_of_degree_growth.1
  have exi_122 : 0 < 8 * M ^ 2 * (Fintype.card (FiniteRelationWitnesses g' M)).factorial := by positivity
  have antilinear_part_eq : Even (8 * M ^ 2 * (Fintype.card (FiniteRelationWitnesses g' M)).factorial) := ((show Even 8 from ⟨4, rfl⟩).mul_right _).mul_right _
  generalize 8 * M ^ 2 * (Fintype.card (FiniteRelationWitnesses g' M)).factorial = b at evr_100 combine_algebra_blocks exi_122 antilinear_part_eq
  replace h_loc_15100 := h_loc_15100.mono (le_self_add : R ≤ R + M)
  have k : ∀ y ∈ B.D.X, ‖𝒥 y ^ b‖ ^ 2 * analytic_on_complex_ball.sum_100 B.D y ^ (2 * q * b) = (C * ((τ y).map im).det) ^ b := fun y u => by
    rw [norm_pow, pow_right_comm, pow_mul, ← mul_pow, (hC y u).2]
  refine ⟨2 * b, valuation_comparison_of_relations h_loc_15100 (.mul .exists_exponential_counting_parameters evr_100.mono), 2 * q * b, valuation_comparison_of_relations h_loc_15100 (.mul (.mul .exists_exponential_counting_parameters (.measure_singleton_eq_zero (rational_matrix_to_real_1.trans le_self_add))) evr_100.mono),
    fun y => 𝒥 y ^ b, ⟨⟨by positivity, by positivity, (RationalBoxApproximation.integral_of_derivation_valuation_bounds _).pow_mem exists_rational_intertwiner_of_weight_vanishing.integral_of_derivation_valuation_bounds.1 b, fun i => differentiable_germ_of_witt_condition exists_rational_intertwiner_of_weight_vanishing ms (u := (number_field_evaluation_estimate M · i)) (G.base.integral_of_derivation_valuation_bounds i)⟩,
      ?_, ?_, fun y₁ u₁ => ?_⟩, ms⟩
  · rintro δ ⟨δ', v, t⟩
    refine ⟨RationalBoxApproximation.algebraic_adjoin_of_dimension_gap lv t.1, fun y u => ?_⟩
    obtain ⟨s, -, hs⟩ := ((SiegelGeometry.binary_map_spec _ M _ l).1 δ').1 v _ (ms y u)
    exact ⟨s, (congrArg (number_field_evaluation_estimate M) (t.2 y u)).trans hs, evaluation_estimate_of_even_weight exists_rational_intertwiner_of_weight_vanishing ms l (exists_uniform_length_of_degree_growth.dvd_of_eval_norm_le (by norm_num) (exists_alg_hom_of_relations 9 (by omega))) antilinear_part_eq combine_algebra_blocks v t u hs⟩
  · obtain ⟨C₁, _, _, _, -, -, -, -, s⟩ := large_degree_power_bounds l
    refine ⟨(C₁ / C) ^ b, fun y u => (one_le_pow₀ (n := b) (s _ (ms y u)).1).trans_eq ?_⟩
    rw [k y u, show 2 * (2 * b) = 4 * b by ring, pow_mul, ← mul_pow, ← mul_pow, mul_left_comm _ C, ← mul_assoc (C₁ / C),
      div_mul_cancel₀ _ C0.ne']
  · obtain ⟨U, hU, u⟩ := G.base.exists_bounded_eliminant_of_invariant_family _ (ms _ u₁)
    refine ⟨_, valuation_comparison_of_relations h_loc_15100 (.pow .exists_exponential_counting_parameters (.measure_singleton_eq_zero (cs.1.trans le_self_add))), _, differential_continuity_condition.matrix_norm_bound_1.homogeneous_theta_variable l hU, by simpa only [map_prod, eval_X] using u,
      fun j => (exists_nilpotent_stabilizer l hU j).elim fun K hK => ⟨(C ^ (4 ^ g' + j) * K) ^ b, fun y u => ?_⟩⟩
    have := (ms y u).2.det_pos
    rw [k y u, ← mul_assoc 2, pow_mul, pow_right_comm (C * _), ← mul_pow, mul_pow C, mul_left_comm]
    simp only [map_prod, eval_X]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hK _ (ms y u)) (by positivity)) b

end ArithmeticAlgebra.DirectSumDecomposition
