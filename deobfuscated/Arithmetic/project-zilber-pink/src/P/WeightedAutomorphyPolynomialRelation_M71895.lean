import P.SiegelDerivativeTransfer_M99140
import P.NoetherianHeightReduction_M36713

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.subfield_descent
open Matrix Complex SiegelGeometry MvPolynomial differentiable_function_integral_estimate.subfield_descent
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem weighted_automorphy_polynomial_relation (H : WeightedAutomorphyFactor) (general_position_polynomial_transform : polynomial_differential_condition_6) (core_condition_22 : analytic_continuity_condition_1) (pair_eq_code_of_equality : SiegelCoordinateHypotheses) (linear_independence_eq : analytic_continuity_condition_11) (tr : analytic_derivative_condition_23) (evr_100 : vector_submodule_of_matrix) (hb : admissible_weight) (period_lattice_transform : valuation_family_scalar_condition) (symplectic_comparison_of_auxiliary_bounds : analytic_zero_locus_closedness)
    (analytic_reduction_of_span_bounds : orbit_image_characterization_and_dimension) (f2 : weighted_automorphy_polynomial_condition H) {g n M N : ℕ} {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (G : Num_100 g M c 𝒯) (is_compatible_lie_extension : 0 < N)
    (exists_monic_division_degree_bound : N ∣ M) (D : dist_le_of_observable_family_close g (n + 1) M (successor_subspace n))
    (sp : F.Spec (theta_coordinate_value_pow_four_transform g (n + 1)) D.θ D.is_subalgebra_orbit_image D.map_aeval_eq_zero_of_ker_le D.BoundedCoefficientFamily (ex (1 / (2 * M ^ 2)))) {Γ : Subgroup (GermExpressionBound g)}
    (hN : ∀ γ : GermExpressionBound g, (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) : coordinate_descent_condition (exists_etale_algebra_of_polynomials g n) (theta_coordinate_value_pow_four_transform g (n + 1)) D.θ exists_combined_theta_data D.is_subalgebra_orbit_image
      (bounded_germ_family Γ n) (height_orbit_condition Γ) (same_subgroup_orbit Γ) {Y | Y ⊆ exists_etale_algebra_of_polynomials g n ∧ D.is_subalgebra_orbit_image (up (theta_coordinate_value_pow_four_transform g (n + 1)) D.θ exists_combined_theta_data Y)} := by
  have combine_algebra_blocks := hb g (n + 1) M c 𝒯 G
  obtain ⟨u1, 𝔥, T, v1, v2, v3, -⟩ := analytic_reduction_of_span_bounds g n M c 𝒯 G D
  have cont_diff_at_smul_fderiv_apply := fun p (h : p ∈ exists_etale_algebra_of_polynomials g n) => (theta_data_roundtrip H general_position_polynomial_transform h).1
  have matrix_transform_bound_mono_1 := fun p (a : p ∈ exists_etale_algebra_of_polynomials g n) q (b : q ∈ exists_etale_algebra_of_polynomials g n) =>
    exists_automorphy_transform (Γ := Γ) H general_position_polynomial_transform core_condition_22 combine_algebra_blocks D evr_100 (fun γ₀ h => hN γ₀ (scaled_corrections_mem_valuation_subring.congruent_of_dvd (exists_monic_division_degree_bound.mul_left 2) h)) a b
  have hl : ∀ Y ⊆ exists_etale_algebra_of_polynomials g n, ∀ Y' ⊆ exists_etale_algebra_of_polynomials g n, up (theta_coordinate_value_pow_four_transform g (n + 1)) D.θ exists_combined_theta_data Y = up (theta_coordinate_value_pow_four_transform g (n + 1)) D.θ exists_combined_theta_data Y' →
      exists_bounded_galois_extension (same_subgroup_orbit Γ) Y ⊆ exists_bounded_galois_extension (same_subgroup_orbit Γ) Y' := by
    rintro Y a Y' b e q ⟨p, hp, k⟩
    obtain ⟨γ, x, rfl⟩ := (orbit_iff_exists_transform H general_position_polynomial_transform (a hp)).1 k
    obtain ⟨-, p', hp', k⟩ := e.subset ⟨cont_diff_at_smul_fderiv_apply p (a hp), p, hp, homogeneous_elimination_refl _⟩
    obtain ⟨δ, y, rfl⟩ := matrix_transform_bound_mono_1 p' (b hp') p (a hp) k
    exact ⟨p', hp', (orbit_iff_exists_transform H general_position_polynomial_transform (b hp')).2 ⟨_, mul_mem x y, (transform_germ_index_mul H general_position_polynomial_transform y x (b hp')).symm⟩⟩
  have dX : ∀ 𝔥 B v₀ L w₀, exists_limit_polynomial_system 𝔥 B v₀ L w₀ ⊆ exists_etale_algebra_of_polynomials g n := fun 𝔥 B v₀ L w₀ p ⟨a, _, w, _, e⟩ =>
    ⟨a.1, fun j => (congrFun e j).trans_ne (exp_ne_zero _)⟩
  refine noetherian_height_reduction pair_eq_code_of_equality.symplectic_shift pair_eq_code_of_equality.level_subgroup_1 tr (R := same_subgroup_orbit Γ) (a := transform_germ_index) (Γ := extended_automorphy_subgroup H Γ n) (σ := exists_combined_theta_data) (θ := D.θ)
    (pair_eq_code_of_equality.siegel_finiteness _ _ _ _ _ D.model).1 (pair_eq_code_of_equality.finite_place_chordal_laws _ _ _ _ _ _ _ _ _ D.model sp).1 D.model.ne
    cont_diff_at_smul_fderiv_apply ⟨𝔥, T, v1, v2, v3⟩
    (fun p a => ⟨by rw [transform_germ_index, scaled_corrections_mem_valuation_subring.one_matrix_action H.exists_square_decomposition_of_quartic, (theta_data_roundtrip H general_position_polynomial_transform a).2], fun γ b => ⟨(complex_transform_relation H general_position_polynomial_transform b a).1,
      fun δ d => transform_germ_index_mul H general_position_polynomial_transform b d a⟩⟩) (fun p a q => orbit_iff_exists_transform H general_position_polynomial_transform a) (fun γ a W cl => ?_) ?_ matrix_transform_bound_mono_1
    (fun f hf => ⟨monodromy_successor_step H pair_eq_code_of_equality.siegel_coordinate_condition core_condition_22 evr_100 symplectic_comparison_of_auxiliary_bounds period_lattice_transform general_position_polynomial_transform G combine_algebra_blocks D is_compatible_lie_extension hN exists_monic_division_degree_bound hf, fun γ a p b => zero_preserved_by_germ_transform H general_position_polynomial_transform hf a b⟩) (f2 g n M c 𝒯 G D Γ)
    {Y | Y ⊆ exists_etale_algebra_of_polynomials g n ∧ D.is_subalgebra_orbit_image (up (theta_coordinate_value_pow_four_transform g (n + 1)) D.θ exists_combined_theta_data Y)} ?_ (fun S => ⟨?_, ?_⟩) fun S' s => ⟨fun h => ?_, ?_⟩
  · have k : F.Closed_1 (theta_coordinate_value_pow_four_transform g (n + 1)) D.exists_valuation_comparison_family {T ∈ theta_coordinate_value_pow_four_transform g (n + 1) | arithmeticAction_1 γ.1 T ∈ W} :=
      closed_of_separating_functions (fun _ h => h.1) fun T t mul_le_small_rpow => by
        obtain ⟨f', x, y, w⟩ := exists_vanishing_ne_zero cl (H.aeval_mem_valuation_subring_2 a.1.1 t) fun c => mul_le_small_rpow ⟨t, c⟩
        obtain ⟨f, x', e⟩ := ((period_lattice_transform g _ M c 𝒯 G _ D).2.2 γ a.1.1).bwd f' x
        exact ⟨f, x', fun q hq => (e q _ ⟨hq.1, rfl⟩).2 (y _ hq.2), fun c => w ((e T _ ⟨t, rfl⟩).1 c)⟩
    convert exists_prime_le_of_derivative_det_not_mem cont_diff_at_smul_fderiv_apply k using 1
    refine Set.ext fun p => and_congr_right fun hp => ?_
    obtain ⟨x, t, e⟩ := complex_transform_relation H general_position_polynomial_transform a hp
    have m := H.aeval_mem_valuation_subring_2 a.1.1 (cont_diff_at_smul_fderiv_apply p hp)
    exact (mem_of_closed_of_elimination cl m (cont_diff_at_smul_fderiv_apply _ x) ((exists_arithmetic_translate H core_condition_22 D m (cont_diff_at_smul_fderiv_apply _ x)).2 ⟨1, one_mem _, t, by
      rw [scaled_corrections_mem_valuation_subring.one_matrix_action H.exists_square_decomposition_of_quartic, e, arithmetic_action_add_translation H a.1.1 (cont_diff_at_smul_fderiv_apply p hp)]⟩)).trans (and_iff_right (cont_diff_at_smul_fderiv_apply p hp)).symm
  · obtain ⟨S, nm⟩ := combine_algebra_blocks.fin
    obtain ⟨S', x, y⟩ := exists_finite_coset_representatives (Γ := extended_automorphy_subgroup H Γ n) (Γ₁ := iterated_ratio_analytic_criterion g (n + 1) M) S.finite_toSet fun γ a =>
      (nm γ a.1.1).2.imp fun _ h => ⟨h.1, h.2.2⟩
    refine ⟨S', x, fun γ a => (y γ a).imp fun γ' h => ⟨h.1, h.2.1, fun p hp => ?_⟩⟩
    obtain ⟨w, e⟩ := complex_transform_relation H general_position_polynomial_transform (mul_mem (inv_mem h.2.1) a) hp
    exact (exists_arithmetic_translate H core_condition_22 D (cont_diff_at_smul_fderiv_apply p hp) (cont_diff_at_smul_fderiv_apply _ w)).2 ⟨_, h.2.2, e⟩
  · rintro Y ⟨hY, 𝔨, T', a, b, e⟩
    refine ⟨hY, fun γ x => ⟨by rintro _ ⟨p, hp, rfl⟩; exact (complex_transform_relation H general_position_polynomial_transform x (hY hp)).1, ?_⟩⟩
    have exists_coordinate_slice_degree_lt_three := ((H.dot_product_singleton_words g _).2.2.1 γ x.1.1).1
    obtain ⟨h_loc_10035, j⟩ := period_coordinate_list.exists_local_matrix_data_1 (period_coordinate_list.is_unit_det_of_group_condition exists_coordinate_slice_degree_lt_three) 𝔨
    obtain ⟨-, shifted_commutator_sandwich_eq_zero, -, mul_106⟩ := linear_independence_eq g _ _ exists_coordinate_slice_degree_lt_three
    obtain ⟨-, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, -⟩ := (mul_106 𝔨 h_loc_10035 j).2.2 T' a.1
    refine ⟨h_loc_10035, _, ad_mul_vec_eq_inclusion_mul_ad_mul_projection a, (period_coordinate_list.lie_inclusion_iff (period_coordinate_list.is_unit_det_of_group_condition exists_coordinate_slice_degree_lt_three) (shifted_commutator_sandwich_eq_zero _) j).1 b, ?_⟩
    rw [upper_image_transform_eq H general_position_polynomial_transform core_condition_22 combine_algebra_blocks D x hY, e, ← closure_arithmetic_image H combine_algebra_blocks x.1.1 fun _ h => h.1, ← scaled_product_le_scaled_sq,
      show arithmeticAction_1 γ.1 = upper_half_plane_action (exists_derivation_over_algebraic_extension γ.1) from funext (arithmetic_action_block_formula _)]
  · rintro ⟨𝔨, B, v₀, L, w₀, a, b, e⟩
    exact ⟨exists_limit_polynomial_system 𝔨 B v₀ L w₀, ⟨dX _ _ _ _ _, ((u1 _).2 ⟨𝔨, B, v₀, L, w₀, a, b, rfl⟩).2⟩, e⟩
  · rintro ⟨Y, ⟨hY, s⟩, rfl⟩
    obtain ⟨𝔨, B, v₀, L, w₀, a, b, e⟩ := (u1 (up (theta_coordinate_value_pow_four_transform g (n + 1)) D.θ exists_combined_theta_data Y)).1
      ⟨fun _ ⟨t, p, hp, k⟩ => ⟨t, p, hY hp, k⟩, s⟩
    exact ⟨𝔨, B, v₀, L, w₀, a, b, (hl _ hY _ (dX _ _ _ _ _) e).antisymm (hl _ (dX _ _ _ _ _) _ hY e.symm)⟩
  · have e := up_preimage_eq cont_diff_at_smul_fderiv_apply (sp.sub S' h).1.1 s
    exact ⟨_, ⟨fun _ h => h.1, e.symm ▸ h⟩, e.symm⟩
  · rintro ⟨Y, h, rfl⟩
    exact h.2

end is_admissible_matrix.subfield_descent
