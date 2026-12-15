import P.ExistsExponentialCountingParameters_M24869

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.subfield_descent
open SiegelGeometry Matrix MvPolynomial differentiable_function_integral_estimate differentiable_function_integral_estimate.subfield_descent
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E exists_ring_maps_with_nilpotent_images Le exp_iterate_add bound_mono_right exp_bound_mono le_expansion exists_alg_hom_of_relations valuation_comparison_of_relations)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem polynomial_bound_of_homogeneous_height (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (k : AdmissibleMatrixHypotheses) (b : ComplexMatrixHypotheses) (symplectic_comparison_of_auxiliary_bounds : analytic_zero_locus_closedness) (go : square_corner_number_field_polynomial_condition) (sp : special_locus_height_condition) (z : square_corner_polynomial_hypothesis_1) : subgroup_growth_of_domain_height_bound := by
  intro g r M hM hd Γ h1 hN V is_adic_complete_span_singleton
  classical
  have H : WeightedAutomorphyFactor := ⟨G.f.matrix_nondegenerate, G.f.binary_map_property_1, l.scalar_field_condition, l.group_field_condition, l.continuous_group_condition, l.analytic_matrix_condition_20⟩
  have lv := valuation_polynomial_estimate_of_field_hypotheses hM hd
  have height_succ_le_pow_two : Ari_100 6 g M := lv.mono (by norm_num) le_rfl
  have g_of_lefschetz_and_symmetric_operators := (go g M height_succ_le_pow_two).good
  have combine_algebra_blocks := b.adm_100 g r M _ _ g_of_lefschetz_and_symmetric_operators
  obtain ⟨⟨h_arg_14064, md'⟩, -⟩ := b.finite_index_condition_24 g r M _ _ g_of_lefschetz_and_symmetric_operators
  obtain ⟨D, e, d1, d2⟩ := etale_matrix_lifting l.module_condition_1 combine_algebra_blocks md'
  obtain ⟨aeval_tower_eq_eval_map, bounded_polynomial_projection⟩ := admissibility_of_siegel_coordinates G.f l.scalar_field_condition l.group_field_condition l.continuous_group_condition l.analytic_matrix_condition_20 l.module_condition_1 l.analytic_matrix_condition_3 l.matrix_module_condition_1 k.analytic_differential_condition_74 b.hB1 b.adm_100 b.finite_index_condition_24 b.group_admissibility symplectic_comparison_of_auxiliary_bounds g_of_lefschetz_and_symmetric_operators hM
    dvd_rfl D (sp g M height_succ_le_pow_two r ⊥ D) h1 hN
  obtain ⟨⟨𝒮, s1, s2⟩, bounded_polynomial_projection⟩ := bounded_polynomial_projection V is_adic_complete_span_singleton
  obtain ⟨e1, e2⟩ := domain_pair_congr aeval_tower_eq_eval_map D.is_subalgebra_orbit_image
  have n : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine ⟨⟨{P | (∃ k, P.IsHomogeneous k) ∧ (fun T => eval (differentiable_function_integral_estimate.hermitian_pairing_eq_twice_norm_sq M T) P) ∈ 𝒮}, fun P h => h.1, s2.trans (Set.ext fun T =>
    and_congr_right fun _ => ⟨fun h P x => h _ x.2, fun h f x => ?_⟩)⟩, ?_⟩
  · obtain ⟨j, P, p1, -, rfl⟩ := s1 x
    simpa only [recover_coordinates_by_evaluation] using h P ⟨⟨j, p1⟩, by simpa only [recover_coordinates_by_evaluation] using x⟩
  rintro δ Dg HeightAxioms h0 ⟨K, _, 𝒢, shifted_commutator_sandwich_eq_zero, mul_106, polynomial_eval_at_point⟩
  obtain ⟨ω, ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩, tez_100, twm_100, analytic_tensor_entry⟩ := theta_coordinate_height_estimate z lv D e d1 d2 h0 shifted_commutator_sandwich_eq_zero mul_106
    (Z := up (theta_coordinate_value_pow_four_transform g r) (co M) (scaled_from_cols_weight_le (M : ℚ)⁻¹) V) (Set.ext fun T => and_congr_right fun t => by
      rw [polynomial_eval_at_point]
      refine ⟨fun ⟨p, hp, eval_sum_smul_basis⟩ P x => ?_, fun h => ⟨scaled_from_cols_weight_le (M : ℚ) T, ⟨(H.scalar_pullback_properties _ t).1, ?_⟩, ?_⟩⟩
      · obtain ⟨j, -, y⟩ := (mul_106 P x).1
        exact aeval_eq_zero_of_homogeneous_relation y eval_sum_smul_basis (recover_coordinates_by_evaluation M p ▸ hp.2 P x)
      · rwa [recover_coordinates_by_evaluation, scale_inverse_cancel (inv_mul_cancel₀ n)]
      · rw [scale_inverse_cancel (inv_mul_cancel₀ n)]; exact homogeneous_elimination_refl _)
  rw [e2] at tez_100 twm_100 analytic_tensor_entry
  have sub : {W | is_admissible_matrix.domain_pair_condition (theta_coordinate_value_pow_four_transform g r) (mixed_shimura_forms_eq Γ) (witt_orbit_condition_1 Γ) V W} ⊆ (fun W' => exists_bounded_galois_extension (witt_lift_equivalence Γ)
      {p ∈ theta_coordinate_value_pow_four_transform g r | scaled_from_cols_weight_le (M : ℚ)⁻¹ p ∈ W'}) '' _ := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := bounded_polynomial_projection W o; ⟨W', x, y.symm⟩
  refine ⟨(tez_100.image _).subset sub, le_trans (by
    exact_mod_cast ((Set.ncard_le_ncard sub (tez_100.image _)).trans (Set.ncard_image_le tez_100)).trans twm_100) n1, fun W o => ?_⟩
  obtain ⟨⟨W', x1, -, cubic_parameter_bound⟩, delta_le_initial_mul_pow_two⟩ := bounded_polynomial_projection W o
  refine ⟨fun c => ?_, ?_⟩
  · obtain ⟨j, P, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := exists_vanishing_polynomial (x := fun T => co M T ∘ c) (tez_100.subset (Set.sep_subset _ fun W' =>
      F.dim (theta_coordinate_value_pow_four_transform g r) (F.exists_valuation_comparison_family (co M)) W' = is_admissible_matrix.dim (theta_coordinate_value_pow_four_transform g r) (mixed_shimura_forms_eq Γ) W))
      ((Set.ncard_le_ncard (Set.sep_subset _ _) tez_100).trans twm_100) fun W' h => by
        have := (analytic_tensor_entry W' h.1).1
        rw [e1, h.2] at this
        exact this c
    refine ⟨j, P, le_trans (by exact_mod_cast p1) power_growth_estimate_of_le_pow, p2, projection_eq_of_bracket_eq_zero, fun T t => ?_⟩
    obtain ⟨W', mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := delta_le_initial_mul_pow_two T t
    rw [recover_coordinates_by_evaluation]; exact transpose_mul_form_eq_form_mul _ ⟨W', ⟨mixed_anticommutator_eq_scaled_delta, h_le_4472⟩, y2⟩
  · obtain ⟨_, mixed_anticommutator_eq_scaled_delta, 𝔥, T, y2, h_le_4472, rfl⟩ := (analytic_tensor_entry W' x1).2
    obtain ⟨h_arg_9587, distinguished_value_2, h_loc_9460⟩ := analytic_sequence_scaled_block H l.module_condition_1 l.matrix_module_condition_1 M y2
    refine ⟨_, cubic_parameter_bound _ ⟨h_arg_9587, _, distinguished_value_2, h_loc_9460⟩ ?_, theta_level_transform_bound G l hM Γ y2 h_le_4472 polynomial_bound_by_sixth_power⟩
    rw [coordinate_image_under_embedding H combine_algebra_blocks (by rintro _ ⟨T, t, rfl⟩; rw [scale_inverse_cancel (inv_mul_cancel₀ n)]; exact t.1), Set.image_image]
    simpa only [scale_inverse_cancel (inv_mul_cancel₀ n), Set.image_id'] using mixed_anticommutator_eq_scaled_delta
end is_admissible_matrix.subfield_descent
