import P.PolynomialAndDedekindConditionsOfLifti_M05445
import P.BlockDiagonalAdjoint_M91164

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.subfield_descent
open SiegelGeometry Matrix MvPolynomial differentiable_function_integral_estimate differentiable_function_integral_estimate.subfield_descent
open is_admissible_matrix.period_block_projection (shifted_degree_bounds_of_bot projective_image_with_scalar_integrality ideal_rank_relation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem polynomial_bound_of_height_condition_1 (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (k : AdmissibleMatrixHypotheses) (b : ComplexMatrixHypotheses) (symplectic_comparison_of_auxiliary_bounds : analytic_zero_locus_closedness) (go : square_corner_number_field_polynomial_condition) (sp : special_locus_height_condition) (z : shifted_degree_bounds_of_bot) : witt_orbit_polynomial_growth_filtration := by
  intro g r M hM hd Γ h1 hN V is_adic_complete_span_singleton δ 𝒢 mul_106 polynomial_eval_at_point
  classical
  have H : WeightedAutomorphyFactor := ⟨G.f.matrix_nondegenerate, G.f.binary_map_property_1, l.scalar_field_condition, l.group_field_condition, l.continuous_group_condition, l.analytic_matrix_condition_20⟩
  have lv := valuation_polynomial_estimate_of_field_hypotheses hM hd
  have height_succ_le_pow_two : Ari_100 6 g M := lv.mono (by norm_num) le_rfl
  have g_of_lefschetz_and_symmetric_operators := (go g M height_succ_le_pow_two).good
  have combine_algebra_blocks := b.adm_100 g r M _ _ g_of_lefschetz_and_symmetric_operators
  obtain ⟨⟨h_arg_14064, md'⟩, -⟩ := b.finite_index_condition_24 g r M _ _ g_of_lefschetz_and_symmetric_operators
  obtain ⟨D, -⟩ := etale_matrix_lifting l.module_condition_1 combine_algebra_blocks md'
  obtain ⟨-, bounded_polynomial_projection⟩ := admissibility_of_siegel_coordinates G.f l.scalar_field_condition l.group_field_condition l.continuous_group_condition l.analytic_matrix_condition_20 l.module_condition_1 l.analytic_matrix_condition_3 l.matrix_module_condition_1 k.analytic_differential_condition_74 b.hB1 b.adm_100 b.finite_index_condition_24 b.group_admissibility symplectic_comparison_of_auxiliary_bounds g_of_lefschetz_and_symmetric_operators hM
    dvd_rfl D (sp g M height_succ_le_pow_two r ⊥ D) h1 hN
  obtain ⟨-, bounded_polynomial_projection⟩ := bounded_polynomial_projection V is_adic_complete_span_singleton
  have n : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨ω, power_growth_estimate_of_le_pow, tez_100, twm_100, analytic_tensor_entry⟩ := z g M lv r δ (up (theta_coordinate_value_pow_four_transform g r) (co M) (scaled_from_cols_weight_le (M : ℚ)⁻¹) V)
    ⟨𝒢, fun P x => ⟨mul_106 P x, fun _ => trivial⟩, Set.ext fun T => and_congr_right fun t => by
      rw [polynomial_eval_at_point]
      refine ⟨fun ⟨p, hp, eval_sum_smul_basis⟩ P x => ?_, fun h => ⟨scaled_from_cols_weight_le (M : ℚ) T, ⟨(H.scalar_pullback_properties _ t).1, ?_⟩, ?_⟩⟩
      · obtain ⟨j, -, y⟩ := mul_106 P x
        exact aeval_eq_zero_of_homogeneous_relation y eval_sum_smul_basis (recover_coordinates_by_evaluation M p ▸ hp.2 P x)
      · rwa [recover_coordinates_by_evaluation, scale_inverse_cancel (inv_mul_cancel₀ n)]
      · rw [scale_inverse_cancel (inv_mul_cancel₀ n)]; exact homogeneous_elimination_refl _⟩
  have sub : {W | is_admissible_matrix.domain_pair_condition (theta_coordinate_value_pow_four_transform g r) (mixed_shimura_forms_eq Γ) (witt_orbit_condition_1 Γ) V W} ⊆ (fun W' => exists_bounded_galois_extension (witt_lift_equivalence Γ)
      {p ∈ theta_coordinate_value_pow_four_transform g r | scaled_from_cols_weight_le (M : ℚ)⁻¹ p ∈ W'}) '' {W | ideal_rank_relation M _ W} := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := bounded_polynomial_projection W o; ⟨W', x, y.symm⟩
  refine ⟨(tez_100.image _).subset sub, ((Set.ncard_le_ncard sub (tez_100.image _)).trans (Set.ncard_image_le tez_100)).trans
    (twm_100.trans ((Nat.le_mul_self ω).trans power_growth_estimate_of_le_pow)), fun W o c => ?_⟩
  obtain ⟨-, delta_le_initial_mul_pow_two⟩ := bounded_polynomial_projection W o
  obtain ⟨j, P, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := exists_vanishing_polynomial (x := fun T => co M T ∘ c) (tez_100.subset (Set.sep_subset _ fun W' =>
    F.dim (theta_coordinate_value_pow_four_transform g r) (F.exists_valuation_comparison_family (co M)) W' = is_admissible_matrix.dim (theta_coordinate_value_pow_four_transform g r) (mixed_shimura_forms_eq Γ) W))
    ((Set.ncard_le_ncard (Set.sep_subset _ _) tez_100).trans twm_100) fun W' h => by
      have := analytic_tensor_entry W' h.1
      rw [period_block_projection.mollify_support_and_fderiv, h.2] at this
      exact this c
  refine ⟨j, P, by exact_mod_cast p1.trans power_growth_estimate_of_le_pow, p2, projection_eq_of_bracket_eq_zero, fun T t => ?_⟩
  obtain ⟨W', mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := delta_le_initial_mul_pow_two T t
  rw [recover_coordinates_by_evaluation]; exact transpose_mul_form_eq_form_mul _ ⟨W', ⟨mixed_anticommutator_eq_scaled_delta, h_le_4472⟩, y2⟩

theorem polynomial_condition_of_compatibility (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (k : AdmissibleMatrixHypotheses) (b : ComplexMatrixHypotheses) (symplectic_comparison_of_auxiliary_bounds : analytic_zero_locus_closedness) (go : square_corner_number_field_polynomial_condition) (sp : special_locus_height_condition) (mu' : field_polynomial_compatibility_1) (z : shifted_degree_bounds_of_bot) :
    orbit_weighted_height_condition := by
  intro g n M hM hd Γ hN V is_adic_complete_span_singleton δ 𝒢 mul_106 polynomial_eval_at_point
  have H : WeightedAutomorphyFactor := ⟨G.f.matrix_nondegenerate, G.f.binary_map_property_1, l.scalar_field_condition, l.group_field_condition, l.continuous_group_condition, l.analytic_matrix_condition_20⟩
  have general_position_polynomial_transform := differential_condition_of_nondegenerate G.f.matrix_nondegenerate
  have us := analytic_reduction_of_span_bounds G.f l.scalar_field_condition l.group_field_condition l.continuous_group_condition l.analytic_matrix_condition_20 l.module_condition_1 l.analytic_matrix_condition_3 l.analytic_continuity_19 l.admissible_continuity l.finite_analytic_condition_6 b.hB1 b.adm_100
  have lv := valuation_polynomial_estimate_of_field_hypotheses hM hd
  have height_succ_le_pow_two : Ari_100 6 g M := lv.mono (by norm_num) le_rfl
  have g_of_lefschetz_and_symmetric_operators := (go g M height_succ_le_pow_two).good
  have combine_algebra_blocks := b.adm_100 g (n + 1) M _ _ g_of_lefschetz_and_symmetric_operators
  obtain ⟨⟨h_arg_14064, md'⟩, -⟩ := b.finite_index_condition_24 g (n + 1) M _ _ g_of_lefschetz_and_symmetric_operators
  obtain ⟨D₀, -⟩ := etale_matrix_lifting l.module_condition_1 combine_algebra_blocks md'
  obtain ⟨D⟩ := mu' g M height_succ_le_pow_two (n + 1) (successor_subspace n) is_symm_of_mem_successor
  have s1 := sp g M height_succ_le_pow_two _ _ D
  obtain ⟨P, hP⟩ := (l.group_field_condition g (n + 1)).2.1
  obtain ⟨aeval_tower_eq_eval_map, -⟩ := admissibility_of_siegel_coordinates G.f l.scalar_field_condition l.group_field_condition l.continuous_group_condition l.analytic_matrix_condition_20 l.module_condition_1 l.analytic_matrix_condition_3 l.matrix_module_condition_1 k.analytic_differential_condition_74 b.hB1 b.adm_100 b.finite_index_condition_24 b.group_admissibility symplectic_comparison_of_auxiliary_bounds g_of_lefschetz_and_symmetric_operators hM
    dvd_rfl D₀ (sp g M height_succ_le_pow_two _ _ D₀) (Γ := P) (fun γ => (hP γ).1) fun γ h _ => (hP γ).2 h
  have subgroup_image_eq_orbit := (matrix_differential_condition_transfer aeval_tower_eq_eval_map D₀.is_subalgebra_orbit_image).2.1 (G.f.finite_place_chordal_laws _ _ _ _ _ _ _ _ _ D₀.model (sp g M height_succ_le_pow_two _ _ D₀)).1
  obtain ⟨c1, bounded_polynomial_projection⟩ := weighted_automorphy_polynomial_relation H general_position_polynomial_transform l.module_condition_1 G.f l.analytic_matrix_condition_3 k.analytic_differential_condition_74 b.hB1 b.adm_100 b.group_admissibility symplectic_comparison_of_auxiliary_bounds us
    (polynomial_condition_of_general_position H G.f.siegel_coordinate_condition G.f.siegel_matrix_condition l.module_condition_1 b.hB1 b.adm_100 general_position_polynomial_transform) g_of_lefschetz_and_symmetric_operators hM dvd_rfl D s1 hN V is_adic_complete_span_singleton
  obtain ⟨-, 𝔶, SelfAdjointLieProjection, v1, v2, v3, -⟩ := us g n M _ _ g_of_lefschetz_and_symmetric_operators D
  have sY : D.is_subalgebra_orbit_image (up (theta_coordinate_value_pow_four_transform g (n + 1)) D.θ exists_combined_theta_data (exists_etale_algebra_of_polynomials g n)) := ⟨𝔶, SelfAdjointLieProjection, v1, v2, v3⟩
  have cont_diff_at_smul_fderiv_apply := fun p (h : p ∈ exists_etale_algebra_of_polynomials g n) => (theta_data_roundtrip H general_position_polynomial_transform h).1
  have c2 := closed_lift_of_closed (s1.sub _ sY).1.1 c1
  have st : ∀ W, F.Closed_1 (theta_coordinate_value_pow_four_transform g (n + 1)) D.exists_valuation_comparison_family W → ∀ p ∈ exists_etale_algebra_of_polynomials g n, ∀ t, exists_combined_theta_data p + conjugate_commutation_criterion g n t ∈ W ↔ exists_combined_theta_data p ∈ W :=
    fun W c p hp t => mem_of_closed_of_elimination c (cont_diff_at_smul_fderiv_apply p hp) (mem_transform_add_conjugate H (cont_diff_at_smul_fderiv_apply p hp) t)
      ((exists_arithmetic_translate H l.module_condition_1 D (cont_diff_at_smul_fderiv_apply p hp) (mem_transform_add_conjugate H (cont_diff_at_smul_fderiv_apply p hp) t)).2 ⟨1, one_mem _, t, (one_matrix_action _).symm⟩)
  simp only [weighted_height_condition, theta_matrix_eq_add] at polynomial_eval_at_point ⊢
  have am : ∀ (x : is_admissible_complex_matrix g (n + 1) M → ℂ) β β', eval x (monomial β (1 : ℂ) - monomial β' 1) = 0 ↔ exi_136 x β = exi_136 x β' :=
    fun x β β' => by simp only [map_sub, eval_monomial, one_mul, sub_eq_zero, exi_136]
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ Q ∈ 𝒢 ∪ {Q | ∃ β β', admissible_exponent_relation g n M β β' ∧ Q = monomial β 1 - monomial β' 1},
      ∃ j ≤ δ + n + 1, Q.IsHomogeneous j := by
    rintro Q (h | ⟨β, β', x, rfl⟩)
    · exact (mul_106 Q h).imp fun j y => ⟨by omega, y.2⟩
    · exact ⟨n + 1, by omega, (isHomogeneous_monomial _ x.1).sub (isHomogeneous_monomial _ x.2.1)⟩
  obtain ⟨ω, power_growth_estimate_of_le_pow, tez_100, twm_100, analytic_tensor_entry⟩ := z g M lv (n + 1) (δ + n + 1) (up (theta_coordinate_value_pow_four_transform g (n + 1)) D.θ exists_combined_theta_data V)
   ⟨_, fun Q x => ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection Q x, fun _ => trivial⟩, by
    rw [polarized_period_transport H general_position_polynomial_transform l.module_condition_1 combine_algebra_blocks D (combine_coordinate_families is_adic_complete_span_singleton)]
    refine Set.Subset.antisymm ?_ fun T h => ?_
    · rintro _ ⟨γ, a, _, ⟨p, hp, t, rfl⟩, rfl⟩
      have m := mem_transform_add_conjugate H (cont_diff_at_smul_fderiv_apply p (combine_coordinate_families is_adic_complete_span_singleton hp)) t
      refine ⟨H.aeval_mem_valuation_subring_2 ((combine_algebra_blocks.mem γ).1 a).1 m, fun Q h => ?_⟩
      obtain ⟨j, -, y⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection Q h
      refine aeval_eq_zero_of_homogeneous_relation y (((combine_algebra_blocks.mem γ).1 a).2 _ m) ?_
      rcases h with h | ⟨β, β', x, rfl⟩
      exacts [(polynomial_eval_at_point p (combine_coordinate_families is_adic_complete_span_singleton hp) t).1 hp Q h, (am _ _ _).2 (x.2.2 p (combine_coordinate_families is_adic_complete_span_singleton hp) t)]
    · obtain ⟨p, hp, t, x⟩ := balancing_of_weighted_automorphy H general_position_polynomial_transform b.hB1 h.1 (combine_algebra_blocks.off T h.1).2 fun β β' x => (am _ _ _).1 (h.2 _ (Or.inr ⟨β, β', x, rfl⟩))
      obtain ⟨γ, a, y⟩ := combine_algebra_blocks.sep _ (mem_transform_add_conjugate H (cont_diff_at_smul_fderiv_apply p hp) t) T h.1 (x ▸ homogeneous_elimination_refl _)
      exact ⟨γ, a, _, ⟨p, (polynomial_eval_at_point p hp t).2 fun Q q => x ▸ h.2 Q (Or.inl q), t, rfl⟩, y⟩⟩
  rw [show δ + n + 1 + M + (n + 1) = δ + M + 2 * n + 2 by omega] at power_growth_estimate_of_le_pow
  have of := fun W => valuation_family_of_transform G l k b g_of_lefschetz_and_symmetric_operators s1 subgroup_image_eq_orbit c2 (W := W)
  have sub : {W | is_admissible_matrix.domain_pair_condition (exists_etale_algebra_of_polynomials g n) (bounded_germ_family Γ n) (height_orbit_condition Γ) V W} ⊆ (fun W' => exists_bounded_galois_extension (same_subgroup_orbit Γ)
      {p ∈ exists_etale_algebra_of_polynomials g n | exists_combined_theta_data p ∈ W'}) '' {W | ideal_rank_relation M _ W} := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := bounded_polynomial_projection W o; ⟨W', (of W' x).1, y.symm⟩
  refine ⟨(tez_100.image _).subset sub, ((Set.ncard_le_ncard sub (tez_100.image _)).trans (Set.ncard_image_le tez_100)).trans
    (twm_100.trans ((Nat.le_mul_self ω).trans power_growth_estimate_of_le_pow)), fun W o c => ?_⟩
  obtain ⟨-, delta_le_initial_mul_pow_two⟩ := bounded_polynomial_projection W o
  obtain ⟨j, Q, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := exists_vanishing_polynomial (x := fun T => co M T ∘ c) (tez_100.subset (Set.sep_subset _ fun W' =>
    F.dim (theta_coordinate_value_pow_four_transform g (n + 1)) (F.exists_valuation_comparison_family (co M)) W' = is_admissible_matrix.dim (exists_etale_algebra_of_polynomials g n) (bounded_germ_family Γ n) W + 1))
    ((Set.ncard_le_ncard (Set.sep_subset _ _) tez_100).trans twm_100) fun W' h => by
      have := analytic_tensor_entry W' h.1
      rw [period_block_projection.mollify_support_and_fderiv, h.2] at this
      exact this c
  refine ⟨j, Q, by exact_mod_cast p1.trans power_growth_estimate_of_le_pow, p2, projection_eq_of_bracket_eq_zero, fun p hp t => ?_⟩
  obtain ⟨W', mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := delta_le_initial_mul_pow_two p hp
  exact transpose_mul_form_eq_form_mul _ ⟨W', ⟨(of W' mixed_anticommutator_eq_scaled_delta).1, (dimension_eq_of_matrix_domain G l k b g_of_lefschetz_and_symmetric_operators mixed_anticommutator_eq_scaled_delta.1).2.trans (congrArg (· + 1) h_le_4472)⟩,
    (st W' mixed_anticommutator_eq_scaled_delta.1.1 p (combine_coordinate_families o.1.1 hp) t).2 y2⟩

theorem pass (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (k : AdmissibleMatrixHypotheses) (b : ComplexMatrixHypotheses) : projective_image_with_scalar_integrality := fun symplectic_comparison_of_auxiliary_bounds go al mu' z =>
  have sp : special_locus_height_condition := fun g M h r 𝔲 D => (al g M h r 𝔲 D).1
  ⟨polynomial_bound_of_height_condition_1 G l k b symplectic_comparison_of_auxiliary_bounds go sp z, polynomial_condition_of_compatibility G l k b symplectic_comparison_of_auxiliary_bounds go sp mu' z⟩
end is_admissible_matrix.subfield_descent
