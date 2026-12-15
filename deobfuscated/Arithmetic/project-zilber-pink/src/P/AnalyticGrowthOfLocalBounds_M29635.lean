import P.LieWordBoundOfInjectiveSumElim_M96937
import P.DefinableFormulaBlockMatrixData_M45150

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.ContinuousPolynomialMaps
open finite_scale_index PolynomialMethods.K
theorem automorphism_fixes (σ : ℂ ≃+* ℂ) {S : Set ℂ} (h : ∀ z ∈ S, σ z = z) {z} (m : z ∈ IntermediateField.adjoin ℚ S) : σ z = z := by
  induction m using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact map_ratCast σ x
  | add x y _ _ a b => rw [map_add, a, b]
  | inv x _ a => rw [map_inv₀, a]
  | mul x y _ _ a b => rw [map_mul, a, b]
theorem exists_algebraic_theta_stabilizer {b : ℕ} (h : ContainsSpecialLinear_1 b) : ∃ ζ, is_dependent_over_set (A 1 b) ζ ∧ IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ ↔ ThetaLevelHypotheses b σ := by
  obtain ⟨-, -, ζ, a, i, e, -⟩ := box_parametrization_principle.exists_bounded_conjugate_fields b {z | is_dependent_over_set b z} h fun _ => id
  exact ⟨ζ, a, (i.tower_top (A := ℚ)).isAlgebraic, fun σ => ⟨fun s z m => automorphism_fixes σ (S := {ζ}) (fun x (q : x = ζ) => q ▸ s)
    (e.ge (IntermediateField.subset_adjoin _ _ m)), fun s => automorphism_fixes σ s (e.le (IntermediateField.mem_adjoin_simple_self _ _))⟩⟩
theorem analytic_growth_of_local_bounds (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (complex_of_rooted_direction_system : analytic_matrix_data.theta_relations_field_condition) (jacobian_matrix_identity : analytic_matrix_data.analytic_continuity_condition_9) (it : analytic_matrix_data.analytic_differentiability_condition_5) (uniform_bound_self_adjoint_integral_matrix : analytic_on_complex_ball.analytic_matrix_hypothesis) (c2 : finite_scale_index.F.card_common_zeros_le_of_not_dvd) (un : analytic_matrix_data.siegel_family_polynomial_condition) (reindex_sigma_of_admissible : RationalBoxApproximation.paired_indices_of_signed_level_realization)
    (count_le_succ_height_mul_pi : finite_scale_index.F.lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : finite_scale_index.F.lie_normalizer_reduction_2) (polynomial_continuity_condition_holds_1 : finite_scale_index.F.polynomial_continuity_condition_4) (norm_sq_mul_pow_le_sum_of_squares : analytic_matrix_data.MatrixNorms_1.compact_domain_coordinate_bound) (f670928 : analytic_matrix_data.idempotent_component_hom) (real_matrix_estimate_1 : analytic_matrix_data.analytic_continuity_condition_6) (el : analytic_matrix_data.orthogonal_splitting_polynomial_estimate) (fx : analytic_matrix_data.valuation_extension_hypothesis_5)
    (exists_ring_maps_with_nilpotent_images : analytic_matrix_data.fixed_point_of_field_action_compatibility) (affine_lie_morphism_of_torsion_fixed : analytic_matrix_data.compatible_etale_solutions_in_towers) (bounded_aeval_int : analytic_matrix_data.adjoint_dilate_cover) (admissible_polynomial_family_estimate : analytic_matrix_data.local_valuation_hypothesis_2) (hk : analytic_matrix_data.valuation_condition_1) {F : ℕ → ℕ} (g : GradedFractionGenerators F) : small_integral_dedekind_field_condition F := fun D R q K Y T => by
  obtain ⟨e, he, -⟩ := f670928 D
  obtain ⟨N₀, n0, n1, mk⟩ := polynomial_estimate_of_height_growth count_le_succ_height_mul_pi norm_sq_mul_pow_le_sum_of_squares f670928 real_matrix_estimate_1 el fx exists_ring_maps_with_nilpotent_images lie_normalizer_reduction_1 polynomial_continuity_condition_holds_1 (height_growth_bounds_mono q.sd (indicator_transform_le_smul g R))
    (q.gen R le_rfl 3 ⟨three_pos, dvd_rfl, le_trans (by norm_num) q.sd.1⟩) he
  have fr : ∀ M, F R ≤ F (max R (N₀ * M)) := fun M => g.mono (le_max_left _ _)
  choose ζ map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le using fun M => exists_algebraic_theta_stabilizer (b := F (max R (N₀ * M))) (q.sd.1.trans ((indicator_transform_le_smul g R).trans (fr M)))
  obtain ⟨C, c1, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds⟩ := analytic_matrix_data.PolynomialMatrixReduction.ModularMatrixActions_1.admissible_transform_valuation_estimate (K := K) (Y := Y) cn complex_of_rooted_direction_system jacobian_matrix_identity it uniform_bound_self_adjoint_integral_matrix c2 un reindex_sigma_of_admissible count_le_succ_height_mul_pi norm_sq_mul_pow_le_sum_of_squares f670928 real_matrix_estimate_1 el affine_lie_morphism_of_torsion_fixed bounded_aeval_int admissible_polynomial_family_estimate hk he n0 mk ζ
    fun M a b => ⟨determinant_product_equations_of_fintype M, fun σ s => have f := (unit_equation_ratio_height_le M σ).1 s
      ⟨(unit_equation_ratio_height_le 3 σ).2 fun z m => f z (is_dependent_over_set_mono m (g.mono (max_le_max_left _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd a b))))),
        fun i j => f _ (is_dependent_over_set_mono (P.dependent_map Complex.ofRealHom (entry_bound_of_system q.sd Complex.ofRealHom (analytic_matrix_data.MatrixIdeal_1.conjugate_commutation_criterion real_matrix_estimate_1 he) i j))
          (((stage_bound_mono_1 (by omega) R).trans (g.le R)).trans (fr M))),
        T _ (le_max_left _ _) _ ⟨mul_pos n0 a, b.mul_left _, le_max_right _ _⟩ σ f⟩⟩
  refine ⟨C, c1, curve_point_vanishing_of_fiber_hypotheses, fun B l M m => ⟨integer_ring_criterion_of_saturation ▸ is_dependent_over_set_mono (map_zeta_ratio_inv_action M) ?_, curve_point_bound_of_auxiliary_bounds M m.1 m.2.1⟩⟩
  have a1 : ∀ x, A 1 x ≤ F x := fun x => (stage_bound_mono_1 (by omega) x).trans (g.le x)
  have a2 : N₀ ≤ F (F B) := n1.trans (((stage_bound_mono_1 (by omega) _).trans (g.le _)).trans (g.mono (g.mono l)))
  have a3 : B ≤ F (F B) := (indicator_transform_le_smul g _).trans (indicator_transform_le_smul g _)
  have le_one_sub_inv_mul : F (F B) * F (F B) ≤ F (F (F B)) := le_trans (by
    rw [← sq]; exact (Nat.pow_le_pow_left (Nat.le_add_right _ 3) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))) ((specializes_of_normalized_monomials _).trans (a1 _))
  exact (a1 _).trans ((g.mono (g.mono (max_le (l.trans (a3.trans (indicator_transform_le_smul g _))) ((Nat.mul_le_mul a2 (m.2.2.trans a3)).trans le_one_sub_inv_mul)))).trans
    (map_mul_eq_trace_mul g (j := 5) (k := 99) (by omega) B))

end PolynomialMethods.AdjointGeneratingTriple.ContinuousPolynomialMaps
