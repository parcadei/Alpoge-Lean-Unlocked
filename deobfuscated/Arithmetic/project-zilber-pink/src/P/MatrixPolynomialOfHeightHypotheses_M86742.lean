import P.ExistsCommonCoordinateIndexing_M86021
import P.StageBoundMono_M44305
import P.ExistsValuationComparisonFamily_M76325
import P.PeriodGrowthBounds_M84981

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.analytic_polynomial_bound_3
attribute [local irreducible] PolynomialMatrix_4.E PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images
open Matrix finite_scale_index finite_scale_index.L ArithmeticMatrix ArithmeticMatrix.S ArithmeticMatrix.ProjectiveVarieties_1
open SiegelGeometry (GermExpressionBound congruent_at_prime HomogeneousEliminationData exists_derivation_over_algebraic_extension trace_span_of_paired_scalars)
open is_admissible_matrix (co iterated_ratio_analytic_criterion laurent_series_compatible)
open PolynomialMatrix_4 (E valuation_comparison_of_relations le_expansion)
open PolynomialMethods (GradedFractionGenerators mem_succ_of_bounded_iteration)
open PolynomialMethods.B (ComplexPeriodPresentation exists_uniform_period_matrix_reduction SquareCornerBounds)

def intermediate_field_matrix_condition_1 : Prop := PolynomialMethods.B.local_section_map_property fun D g _ c R => exists_uniform_period_matrix_reduction g R → ∀ τ, PolynomialMethods.B.AffineLieMorphism c τ → ∃ N, 0 < N ∧ N ≤ E 20 R ∧ ∀ M, 0 < M → 3 ∣ M → ∀ δ : SiegelGeometry.GermExpressionBound g,
  congruent_at_prime (N * M) δ.1 1 → ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = SiegelGeometry.arithmeticAction_1 δ.1 (τ x) → ∃ γ ∈ D.norm_kronecker_eq_mul M, ComplexPeriodPresentation τ γ δ
theorem mono {F G : ℕ → ℕ} (h : continuity_bound_condition F) (l : ∀ R, F R ≤ G R) : continuity_bound_condition G := fun n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s k f p p' b v d =>
  (h n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s k f p p' b v ((Nat.factorial_dvd_factorial (l R)).trans d)).imp fun _ o =>
    ⟨o.1, ⟨o.2.1.1, o.2.1.2.imp fun _ t => ⟨t.1.trans (l _), t.2⟩⟩, o.2.2⟩
theorem matrix_polynomial_of_height_hypotheses (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (pt : Sym_100.etale_solution_specialization_lift) (block_diagonal_adjoint : is_admissible_matrix.period_block_projection.local_basis_condition) (g_of_lefschetz_and_symmetric_operators : differentiable_function_integral_estimate.square_corner_number_field_polynomial_condition) (arithmetic_valuation_condition_holds : PolynomialMethods.K.arithmetic_valuation_condition) (maps_ball_of_dense_sphere : PolynomialMethods.B.bounded_iterate_growth_witness) (eval_eq_zero_of_mapped_theta_vanishing : PolynomialMethods.B.minimal_prime_count_and_generator_bounds)
    (mul : PolynomialMethods.B.square_corner_polynomial_reduction_condition) (sp : intermediate_field_matrix_condition_1) {F : ℕ → ℕ} (pol_113 : GradedFractionGenerators F) (gp : exists_level_subgroup_with_monomial_index F) : continuity_bound_condition (mem_succ_of_bounded_iteration F) := by
  intro n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R matrix_transform_bound_mono_1 cs affine_lie_morphism_of_torsion_fixed q0 bracket_quadratic_form_le bounded_aeval_int ⟨M0, _⟩ exists_monic_division_degree_bound
  have sd := matrix_transform_bound_mono_1.2.2.1.1
  have b : PolynomialMatrix_4.ContainsSpecialLinear_1 R := sd.1
  have b' : PolynomialMatrix_4.ContainsSpecialLinear_1 (R + M) := b.mono (Nat.le_add_right _ _)
  have i0 : ∀ k R, R ≤ F^[k] R := fun k R => iterate_le_iterate_of_le_1 pol_113 (Nat.zero_le k) R
  have bind_map_algebra_map : 65536 ≤ F R := b.trans (i0 1 R)
  obtain ⟨L, hL⟩ : ∃ L, (F R).factorial = L := ⟨_, rfl⟩
  have h_loc_19327 : 0 < L := hL ▸ Nat.factorial_pos _
  have exists_congruent_lift_of_small_coordinates : ∀ G ≤ g + g', ∀ M, 0 < M → L ∣ M → differentiable_function_integral_estimate.PrimeWindowAnalyticBounds G M (E 95 M) := fun G l M o d => g_of_lefschetz_and_symmetric_operators G M ⟨o, .trans (hL ▸
    Nat.factorial_dvd_factorial ((PolynomialMatrix_4.bound_mono_right 6 (valuation_comparison_of_relations b (.add (.hei_100 l (.add (.measure_singleton_eq_zero (le_of_add_le_left matrix_transform_bound_mono_1.2.1)) (.measure_singleton_eq_zero cs.1))) .exists_exponential_counting_parameters))).trans
      ((PolynomialMatrix_4.exp_iterate_add 6 1 R).trans_le (special_linear_of_iterate (m := 0) pol_113 b le_rfl)))) d⟩
  have tendsto_inv_pow_at_top_zero : R + 1 ≤ L := (lt_growth_function pol_113 R).trans_le (hL ▸ Nat.self_le_factorial _)
  have r1 : R + 1 ≤ E 95 L := tendsto_inv_pow_at_top_zero.trans (le_expansion _ _)
  have r2 : E 95 L ≤ F^[3] R := special_linear_of_iterate pol_113 (b.trans (le_of_lt tendsto_inv_pow_at_top_zero)) ((hL ▸ valuation_comparison_of_relations bind_map_algebra_map (.norm_group_error_le (.measure_singleton_eq_zero le_rfl))).trans (special_linear_of_iterate (m := 1) pol_113 bind_map_algebra_map le_rfl))
  have n1 : SquareCornerBounds B.D (E 95 L) := PolynomialMethods.B.SquareCornerBounds.mono ⟨b.mono (Nat.le_succ R), ⟨sd.2.1.1.trans (Nat.le_succ R), fun i j k =>
    (sd.2.1.2 i j k).trans (Nat.cast_le.2 (Nat.le_succ R))⟩, _, analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients, fun i => by
      obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := sd.2.2 (i, ())
      exact ((Complex.norm_real _).ge.trans (arithmetic_valuation_condition_holds R _ ⟨P, p1, p2, projection_eq_of_bracket_eq_zero, (Polynomial.aeval_algHom_apply Complex.ofRealHom.toIntAlgHom _ P).trans
        ((congrArg _ transpose_mul_form_eq_form_mul).trans (map_zero _))⟩).1).trans_eq (Nat.cast_succ R).symm⟩ r1
  have c1 := PolynomialMethods.B.family_radius_monotone cs (le_of_lt r1)
  have symmetric_shear_conjugation := exists_congruent_lift_of_small_coordinates g' (Nat.le_add_left _ _) L h_loc_19327 dvd_rfl
  have pow_100 : ∀ R', E 95 L ≤ R' → exists_uniform_period_matrix_reduction g' R' := fun R' l => ⟨_, symmetric_shear_conjugation.good.red.1, by
    rw [one_div, inv_inv]; exact_mod_cast symmetric_shear_conjugation.pure.1.1.red.2.2.trans l, symmetric_shear_conjugation.good.red.2⟩
  obtain ⟨has_normalized_inverse_data, evr_100, commuting_span_involution_bound⟩ := maps_ball_of_dense_sphere B.D g' m c _ n1 c1 q τ q0 bounded_aeval_int affine_lie_morphism_of_torsion_fixed
  obtain ⟨N, is_compatible_lie_extension, exists_symplectic_action_with_shift, sp⟩ := sp B.D g' m c _ n1 c1 (pow_100 _ le_rfl) τ affine_lie_morphism_of_torsion_fixed
  have par_102 := b.mono (i0 4 R)
  replace exists_monic_division_degree_bound : N * L ∣ M := ((Nat.mul_dvd_mul (Nat.dvd_factorial is_compatible_lie_extension (exists_symplectic_action_with_shift.trans (special_linear_of_iterate pol_113 n1.1 r2))) hL.symm.dvd).trans
    ((Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial ((valuation_comparison_of_relations par_102 (.add (.measure_singleton_eq_zero le_rfl)
      (.measure_singleton_eq_zero (iterate_le_iterate_of_le_1 pol_113 (m := 1) (by norm_num) R)))).trans ((special_linear_of_iterate pol_113 par_102 le_rfl).trans (iterate_le_iterate_of_le_1 pol_113 (by norm_num) R)))))).trans exists_monic_division_degree_bound
  have inst_normalized_inverse_data_linear : L ∣ M := dvd_of_mul_left_dvd exists_monic_division_degree_bound
  have exi_119 : 3 ∣ L := hL ▸ Nat.dvd_factorial three_pos (le_trans (by norm_num) bind_map_algebra_map)
  have G' := (exists_congruent_lift_of_small_coordinates g' (Nat.le_add_left _ _) M M0 inst_normalized_inverse_data_linear).good
  have m0 := a.b.adm_100 g r L _ _ (exists_congruent_lift_of_small_coordinates g (Nat.le_add_right _ _) L h_loc_19327 dvd_rfl).good
  have m1 := a.b.adm_100 g r M _ _ (exists_congruent_lift_of_small_coordinates g (Nat.le_add_right _ _) M M0 inst_normalized_inverse_data_linear).good
  have fx : ∀ v : complex_coordinate_condition B.D.n ℝ, W.bifiltration_and_deriv_compatibility_of_over 1 *ᵥ v = v := fun v => by rw [show W.bifiltration_and_deriv_compatibility_of_over 1 = 1 from finite_scale_index.L.trace_ratio_one, one_mulVec]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (matrix_transformation_group B.D.n), ∀ γ, γ ∈ Λ ↔ ∃ δ ∈ trace_span_of_paired_scalars g' M, ComplexPeriodPresentation τ γ δ :=
    ⟨(polynomial_differentiation_condition_1.R.IntegralFieldRealization commuting_span_involution_bound 1 ⊓ (trace_span_of_paired_scalars g' M).comap (MonoidHom.snd _ _)).map (MonoidHom.fst _ _), fun γ =>
      ⟨by rintro ⟨a, ⟨m, m'⟩, rfl⟩; exact ⟨a.2, m', m.1, fun x hx => m.2.2.2 x ⟨hx, fx x⟩⟩, fun ⟨δ, m', m⟩ =>
        ⟨(γ, δ), ⟨⟨m.1, fun _ _ => one_dvd _, (mul_one _).trans (one_mul _).symm, fun x hx => m.2 x hx.1⟩, m'⟩, rfl⟩⟩⟩
  replace sp : ∀ δ ∈ trace_span_of_paired_scalars g' M, ∀ x ∈ B.D.X, ∀ x' ∈ B.D.X, τ x' = SiegelGeometry.arithmeticAction_1 δ.1 (τ x) → ∃ γ ∈ B.D.norm_kronecker_eq_mul L, ComplexPeriodPresentation τ γ δ :=
    fun δ d x hx x' hx' e => by
      have exists_monic_division_degree_bound : ((N * L : ℕ) : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (exists_monic_division_degree_bound.mul_left 2)
      obtain k | k := G'.base.symplectic_phase_eq δ d
      · exact sp L h_loc_19327 exi_119 δ (fun i j => exists_monic_division_degree_bound.trans (k i j)) x hx x' hx' e
      have polynomial_family_relation_of_det_bound := fun x hx => differential_continuity_condition.Top.arithmetic_action_neg SiegelGeometry.nondegenerate_matrix_conditions_hold δ (affine_lie_morphism_of_torsion_fixed x hx).1.1
      obtain ⟨γ, o, t⟩ := sp L h_loc_19327 exi_119 ⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩ (fun i j => exists_monic_division_degree_bound.trans (by
        rw [← dvd_neg, ← Matrix.neg_apply, neg_sub', neg_neg]; exact k i j)) x hx x' hx' (e.trans (polynomial_family_relation_of_det_bound x hx).symm)
      exact ⟨γ, o, t.1, fun x hx => (t.2 x hx).trans (polynomial_family_relation_of_det_bound x hx)⟩
  have mul_pow_add_sq_le : F^[4] R ≤ F^[4] (R + M) := pol_113.mono.iterate 4 (Nat.le_add_right _ _)
  have polynomial_comparison := (r2.trans (iterate_le_iterate_of_le_1 pol_113 (n := 4) (by norm_num) R)).trans mul_pow_add_sq_le
  have ist_101 := eval_eq_zero_of_mapped_theta_vanishing B.D g' _ τ has_normalized_inverse_data q (2 * M ^ 2) _ Λ (n1.mono polynomial_comparison) commuting_span_involution_bound (pow_100 _ polynomial_comparison) (c1.1.trans polynomial_comparison) ((evr_100.trans (special_linear_of_iterate pol_113 n1.1 r2)).trans mul_pow_add_sq_le)
    (bracket_quadratic_form_le.trans ((le_of_lt r1).trans polynomial_comparison)) (by positivity) ((valuation_comparison_of_relations b' (.mul .exists_exponential_counting_parameters (.pow (.measure_singleton_eq_zero (Nat.le_add_left _ _)) .exists_exponential_counting_parameters))).trans
      (special_linear_of_iterate pol_113 b' (i0 3 _))) (fun γ h => ((hΛ γ).1 h).elim fun _ k => polynomial_differentiation_condition_1.R.algebraic_adjoin_of_dimension_gap k.2.1)
    fun γ δ k t => (hΛ γ).2 ⟨δ, (mul g' M _ G'.field_tower_polynomial_criterion).2 δ k, t⟩
  obtain ⟨Γ₀, g1, -⟩ := gp n D μ₀ h₀ g r B 𝔲 e R matrix_transform_bound_mono_1 L h_loc_19327 hL.dvd
  obtain ⟨Γ₁, g2, ite_101⟩ := gp n D μ₀ h₀ g r B 𝔲 e R matrix_transform_bound_mono_1 M M0 (hL.dvd.trans inst_normalized_inverse_data_linear)
  obtain ⟨ite_102, T, t1, t2⟩ := exists_common_coordinate_indexing e a x.lv m1 g2 ite_101 ist_101
  have auxiliary_height_bound := b'.mono (i0 5 _)
  refine ⟨ConvexEquivariantParametrization e M Λ, ⟨⟨ite_102, T, T.finite_toSet, t2⟩, fun γ ⟨β, s, δ, d, k⟩ => let ⟨δ', d1, d2⟩ := (hΛ δ).1 d; ⟨β, s, δ, δ', d1, d2, k⟩⟩,
    ⟨ite_102, T, (t1.trans (valuation_comparison_of_relations auxiliary_height_bound (.mul (.measure_singleton_eq_zero (iterate_le_iterate_of_le_1 pol_113 (m := 1) (by norm_num) _)) (.measure_singleton_eq_zero (special_linear_of_iterate pol_113 (n1.1.mono polynomial_comparison) le_rfl))))).trans
      ((special_linear_of_iterate pol_113 auxiliary_height_bound le_rfl).trans (iterate_le_iterate_of_le_1 pol_113 (n := 99) (by norm_num) _)), t2⟩,
    exists_map_of_cone_preserving e a affine_lie_morphism_of_torsion_fixed pt (a.b.adm_100 _ _ M _ _ (exists_congruent_lift_of_small_coordinates _ le_rfl M M0 inst_normalized_inverse_data_linear).good) h₀ (fun γ ⟨β, s, δ, d, k⟩ μ h =>
      cast_group_matrix_eq (R := ℂ) γ ▸ (k.eventually_analytic_orbit_relation a ((m1.mem β).1 s).1 (ist_101.1 δ d) h).1) fun μ h μ' h' => ?_⟩
  obtain ⟨⟨x1, deformed_anticommutator⟩, -⟩ := derivation_tower_empty_tail e h
  obtain ⟨⟨mixed_anticommutator_eq_scaled_delta, y2⟩, -⟩ := derivation_tower_empty_tail e h'
  refine (exists_simple_lie_algebra_realization a m1 G'.field_tower_polynomial_criterion x1 mixed_anticommutator_eq_scaled_delta (affine_lie_morphism_of_torsion_fixed _ deformed_anticommutator).1.1 (affine_lie_morphism_of_torsion_fixed _ y2).1.1).trans ⟨fun ⟨p, p'⟩ => ?_, ?_⟩
  · obtain ⟨β, s, w⟩ := m1.sep _ x1 _ mixed_anticommutator_eq_scaled_delta p
    obtain ⟨δ', d1, d2⟩ := G'.base.sep _ (affine_lie_morphism_of_torsion_fixed _ deformed_anticommutator).1.1 _ (affine_lie_morphism_of_torsion_fixed _ y2).1.1 p'
    obtain ⟨δ, d3, analytic_complexity_bound⟩ := sp δ' d1 _ deformed_anticommutator _ y2 d2
    have valuation_bound_of_zero_free_polydisc : (e.σ μ').2 = arithmeticAction_1 δ (e.σ μ).2 := Sym_100.B.mul_vec_injective c ((affine_lie_morphism_of_torsion_fixed _ y2).2.symm.trans ((congrArg _ (d2.trans (analytic_complexity_bound.2 _ deformed_anticommutator).symm)).trans
      (affine_lie_morphism_of_torsion_fixed _ ((polynomial_differentiation_condition_1.R.algebraic_adjoin_of_dimension_gap analytic_complexity_bound.1).2.le ⟨_, deformed_anticommutator, rfl⟩)).2))
    have s0 := iterated_ratio_mono block_diagonal_adjoint M0 inst_normalized_inverse_data_linear s
    obtain ⟨γ, o, k⟩ := equiv_iff_exists_group_element.1 ((g1.2.2 μ h μ' h').1.1 ⟨β, s0, δ, d3, _, rfl, Prod.ext w valuation_bound_of_zero_free_polydisc⟩)
    obtain ⟨β', s', δ₁, derivation_six_eq_zero, R'⟩ := g1.2.1 γ o
    have matrix_family_bilinear_form : ∀ {β}, β ∈ iterated_ratio_analytic_criterion g r L → laurent_series_compatible β := fun h => ((m0.mem _).1 h).1
    obtain ⟨h_loc_23559, h_loc_15802⟩ := ((x.lv _ L).1 _).1 derivation_six_eq_zero
    have v := (Bou_100.eventually_analytic_orbit_relation a (matrix_family_bilinear_form s') h_loc_23559 (γ := inv_height_bound_iff_mul_mem γ) R' h).2
    rw [cast_group_matrix_eq, ← k] at v
    have mm := mul_mem (inv_mem s0) s'
    have e1 := theta_congruence_of_odd_level a (matrix_family_bilinear_form mm) (algebraic_descent_at_one e a m0 (hL ▸ Nat.dvd_factorial two_pos (le_trans (by norm_num) bind_map_algebra_map)) mm) x1 (by
      rw [(eq_zero_of_recursive_divisibility a).siegel_arithmetic_action_mul (matrix_family_bilinear_form s') (matrix_family_bilinear_form (inv_mem s0)) x1, show SiegelGeometry.arithmeticAction_1 β'.1 _ = _ from (congrArg Prod.fst v).trans w,
        ← (eq_zero_of_recursive_divisibility a).siegel_arithmetic_action_mul (matrix_family_bilinear_form s0) (matrix_family_bilinear_form (inv_mem s0)) x1, inv_mul_cancel, is_admissible_matrix.one_matrix_action])
    have e2 := analytic_matrix_data.PolynomialMatrixReduction.exists_embedding_transcendental_image x.c2 (mul_mem (inv_mem analytic_complexity_bound.1) (((x.lv _ 3).1 _).2 ⟨h_loc_23559, fun i j =>
      (Int.natCast_dvd_natCast.2 exi_119).trans (h_loc_15802 i j)⟩)) deformed_anticommutator (by
        rw [arithmeticAction_1, show Matrix.map _ _ = _ from lift_mul_eq_lift_add _ _, ← mulVec_mulVec,
          show finite_scale_index.L.exists_congruent_lift_of_small_coordinates ℝ δ₁ *ᵥ _ = finite_scale_index.L.exists_congruent_lift_of_small_coordinates ℝ δ *ᵥ _ from (congrArg Prod.snd v).trans valuation_bound_of_zero_free_polydisc, mulVec_mulVec, (lift_mul_inv_and_inv_mul δ).2, one_mulVec])
    rw [← inv_mul_eq_one.1 e1, ← inv_mul_eq_one.1 e2] at R'
    exact ⟨γ, ⟨β, s, δ, (hΛ δ).2 ⟨δ', d1, analytic_complexity_bound⟩, R'⟩, k⟩
  · rintro ⟨γ, ⟨β, s, δ, d, R'⟩, k⟩
    obtain ⟨δ', d1, d2⟩ := (hΛ δ).1 d
    have v := (R'.eventually_analytic_orbit_relation a ((m1.mem β).1 s).1 (ist_101.1 δ d) h).2
    rw [cast_group_matrix_eq, ← k] at v
    rw [← v]
    exact ⟨((m1.mem β).1 s).2 _ x1, d2.2 _ deformed_anticommutator ▸ ((a.G.f.binary_map_property_1 g' M _ G'.field_tower_polynomial_criterion).1 δ').1 d1 _ (affine_lie_morphism_of_torsion_fixed _ deformed_anticommutator).1.1⟩
end ArithmeticAlgebra.analytic_polynomial_bound_3
