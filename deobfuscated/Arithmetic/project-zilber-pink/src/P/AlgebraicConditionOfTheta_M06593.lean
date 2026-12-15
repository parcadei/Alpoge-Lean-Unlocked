import P.ArithmeticCompatibility_M13139
import P.WittFiltrationFinsetProd_M05083

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArithmeticMatrix.coordinate_algebra_analytic_independence
open finite_scale_index finite_scale_index.fib_100 finite_scale_index.fib_100.int_102 finite_scale_index.L finite_scale_index.IsHypersurfacePresentation Matrix Module
open SiegelGeometry (HomogeneousEliminationData WittCoordinateLift)
open SiegelGeometry.F (FilteredMatrixExpansion)
variable {D D' E : IsHypersurfacePresentation} {σ : ℂ ≃+* ℂ} {T : CompatibleLevelSystem D} {T' : CompatibleLevelSystem D'} {P : CompatibleLevelSystem E}
variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem _root_.AlgebraicPolynomials.algebraic_condition_of_theta {infinite_place_bounds_1 : ℕ} (lb : AlgebraicPolynomials.ArithmeticCompatibility infinite_place_bounds_1) (a : EmbeddingWeightHypotheses) (y : FiberAnalyticHypotheses) (S : DerivationEmbeddingInvariance) : AlgebraicPolynomials.even_theta_bound infinite_place_bounds_1 S := by
  refine fun g => differentiable_function_integral_estimate.arithmetic_index_condition.mono (lb.good g) fun M M0 ⟨c, 𝒯, hg⟩ r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B => ?_
  obtain ⟨bounded_aeval_int, al⟩ := (S.C B.D).base M M0 ad_cube_apply_eq_ad_apply
  obtain ⟨h_loc_4676, z0, pair_eq_code_of_equality⟩ := exists_primitive_residue_multiple (is_admissible_matrix.mem_algebraic_numbers_iff_1.1 (is_admissible_matrix.exp_inv_twice_square_mem_algebraic_numbers M0)) al
  obtain ⟨ζ, z, f⟩ := exists_primitive_residue_multiple z0 ((S.C B.E).base 3 three_pos dvd_rfl).2
  refine ⟨ζ, z, fun σ s x hx => ?_⟩
  obtain ⟨s1, s2⟩ := pair_eq_code_of_equality σ (f σ s).1
  obtain ⟨T, -, -, c1⟩ := a.b.analytic_polynomial_condition_13 g r M M0 hg.exists_independent_descent σ s1 x.1 hx.1
  obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ M0 ad_cube_apply_eq_ad_apply s2
  obtain ⟨p, u, m, c2⟩ := e1 x.2 hx.2
  replace c2 := e2 _ _ _ m c2
  have c0 := filtered_expansion_of_coordinate_ratios 𝒟 (p := x) (p' := (T, p)) c1 c2
  refine ⟨⟨_, c0⟩, fun x' h => ?_⟩
  obtain ⟨h1, h2⟩ := exists_nonzero_factor_scalars (x := 𝒟.θ T) (x' := (S.C B.D).θ M p) (𝒟.eval_ne_zero_iff_eventually h.2.1.1) (bounded_aeval_int.model.ne _ h.2.1.2)
    (div_eq_of_homogeneous_elimination_1 (polarization_symm c0.2.2) h.2.2)
  obtain ⟨γ, g1, w, g2, e⟩ := (𝒟.sep T c1.2.1 _ h.2.1.1).1 h1
  obtain ⟨δ, lift_compatibility_of_intertwining, e'⟩ := (bounded_aeval_int.sep p c2.2.1 _ h.2.1.2).1 h2
  have padic_value_prime_zpow : ∀ T ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r, SiegelGeometry.number_field_evaluation_estimate M (is_admissible_matrix.local_component_lifting T) = fun k => is_admissible_matrix.co M T (none, k) := fun T h => funext fun k =>
    (((a.b.hB1 g r).1 T h).2.2.2 M (none, k)).2.symm
  have exists_ring_maps_with_nilpotent_images : is_admissible_matrix.local_component_lifting w = is_admissible_matrix.local_component_lifting T := by
    rw [(((a.l.module_condition_1 g r).2.2 T c1.2.1).2.2.2.2.2 𝔲 𝒟.symm).2.2.2] at g2
    obtain ⟨S, -, rfl⟩ := g2
    ext i j
    simp [is_admissible_matrix.local_component_lifting, is_admissible_matrix.idempotent_glue_mul]
  obtain ⟨v, m1, curve_point_vanishing_of_fiber_hypotheses⟩ := exists_cone_evaluation_witness a.G hg ad_cube_apply_eq_ad_apply s1 (τ := is_admissible_matrix.local_component_lifting x.1) (τ' := is_admissible_matrix.local_component_lifting x'.1) ⟨hx.1.2, h.2.1.1.2, by
    refine div_eq_of_homogeneous_elimination_1 (y := SiegelGeometry.number_field_evaluation_estimate M (is_admissible_matrix.local_component_lifting T)) ?_ ?_
    · rw [padic_value_prime_zpow _ hx.1, padic_value_prime_zpow _ c1.2.1]; exact homogeneous_elimination_reindex _ c1.2.2
    · rw [← exists_ring_maps_with_nilpotent_images, padic_value_prime_zpow _ g2.1, padic_value_prime_zpow _ h.2.1.1, e]; exact homogeneous_elimination_reindex _ ((((a.b.adm_100 g r M c 𝒯 hg).mem γ).1 g1).2 w g2.1)⟩
  obtain ⟨DifferentialValuationCut, t1, t2⟩ := y.uniform_points_of_local_bounds_2 g _ _ _ B.real_bound_of_theta_relations
  obtain ⟨u1, dot_product_singleton_words, -⟩ := t2 σ _ _ v m1 curve_point_vanishing_of_fiber_hypotheses
  obtain ⟨z', mem_subfield_of_algebraic_sequence, number_field_polynomial_data_2, -⟩ := ((S.C B.E).ex 3 σ three_pos dvd_rfl (f σ s).2).1 (B.image_kernel_factorizations x) (image_mem_iff_of_transform hx)
  have core_condition_22 := ((y.m0 _ (graded_matrix_ring (S.C B.D)) σ _ _ u m).2.2.1 δ (generated_le_of_subset ad_cube_apply_eq_ad_apply lift_compatibility_of_intertwining)).1
  rw [← e'] at core_condition_22
  exact witt_filtration_finset_prod y B.prod_map_permuted_ratio (P := graded_matrix_ring (S.C B.E)) (y.zero_free_polydisc_iff_ring_bifiltration g _ _ _ B.real_bound_of_theta_relations DifferentialValuationCut t1 _ _) (y.pc _ _ _ (S.C B.D)) dot_product_singleton_words core_condition_22 number_field_polynomial_data_2
end ArithmeticMatrix.coordinate_algebra_analytic_independence
end
