import P.ExistsGluedResidueData_M19028
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M36881
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.J
open Matrix Complex Filter Topology Metric Sym_100.B finite_scale_index.analytic_on_complex_ball finite_scale_index.analytic_on_complex_ball.P finite_scale_index.fib_100.Ab finite_scale_index.weight_submonoid.P
open finite_scale_index.W (deriv_eval_eq_sum_linear_coeff_mul_deriv differential_anticommutes_with_action Int compatible_level_coordinates valuative_differential_condition bounded_presentation_embedding matrix_sequence_congruence AnalyticParametrization TaggedMatrixPreservation isi_100 WronskianValuationBounds SubspaceDivisorData ThetaLevelHypotheses theta_relation_ideal_1 polynomial_witness_bound aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over rational_matrix_bound_2)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.fib_100.ContinuousAnalyticMaps_1 (tendsto_diagonal_of_uniform eval_mem_weight_filtration)
open finite_scale_index.N.AnalyticDerivatives (analytic_at_subalgebra)
open MvPolynomial (eval aeval IsHomogeneous)
section
variable {N m : ℕ} (l : Fin m → (Fin N → ℂ) → ℂ)
end
variable {D : IsHypersurfacePresentation} {M w : ℕ} {y : complex_coordinate_condition D.n ℝ} (c : HomogeneousConePresentation D)
omit c in
theorem differential_polynomial_of_analytic_data (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (fr : Lie.dehomogenization_coeff_spec_1) (lv : F.CanonicalHeights_1) (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (local_congruence_of_intertwining : holds_after_finite_extension.uniform_valuative_condition)
    (matrix_lattice_of_coprime_level : finite_family_type) (commuting_span_involution_bound : complex_intermediate_field_bound.filter_topology_condition) (auxiliary_polynomial_substitution_1 : valuative_matrix_condition_2) (wz : fib_100.analytic_mv_polynomial_condition) (he : coordinate_decomposition_on_convex_domain) (bounded_aeval_int : absolute_value_hypothesis) (dg : graded_generator_separating_origin) (matrix_transform_bound_mono_1 : derivation_rank_condition_2) : polynomial_reduction_condition_2 := fun n => by
  obtain ⟨c₁, -, H⟩ := matrix_transform_bound_mono_1 n
  refine ⟨c₁ * (2 * ((n + 1) * (4 * n + 1)) + 1), fun D _ hn _ _ M w s p d wei_121 fs h k hk y hy g mem_of_compatible_ring_lift => ?_⟩
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  obtain ⟨i₀, n0⟩ := Function.ne_iff.1 (section_ne_zero_of_interpolation bounded_aeval_int p d h hy)
  obtain ⟨μ, hμ⟩ := tuple_scale_growth c hc ce local_congruence_of_intertwining bounded_aeval_int wz he p d wei_121 (fun i => (fs i).1.1) h hy n0
  obtain ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1⟩ := open_convex_bounded_neighborhood c hy
  obtain ⟨G, g1, g2, lift_compatibility_of_intertwining⟩ := dg _ _ ((4 * n + 1) * w) _ μ _ def_101 ist_100 matrix_criterion_of_valuation_reduction parameter_product_le_1 (by positivity) (fun i => by
    have f : D.OrthogonalTripotentDecomposition M w fun x => s y i₀ * s x i - s y i * s x i₀ := ⟨(intertwining_condition D).sub_mem ((intertwining_condition D).smul_mem (fs i).1 _)
      ((intertwining_condition D).smul_mem (fs i₀).1 _), fun γ a x b => by simp only [(fs _).2 γ a x b]; ring⟩
    obtain ⟨C, q⟩ := scaled_span_pow_mul_mem ch weighted_projectors_mul_inverse cn matrix_lattice_of_coprime_level commuting_span_involution_bound auxiliary_polynomial_substitution_1 p d f
    exact polynomial_lift_preserves_relations c hc ce hy f.1.1 (C := |C|) fun x m => (q x m).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_right₀ (one_le_log_norm_discr_sum x) (Nat.mul_le_mul_right _ (by omega))) (by positivity) (abs_nonneg C))) hμ
  obtain ⟨C, hC⟩ := exists_polynomial_growth_bound c hy (holds_after_finite_extension.AnalyticMap_3.inv_product_pos_and_le_inv_mul_pow c hc ce fr) g1
  have mG : admissible_polynomial_family_estimate y c G ∈ intertwining_condition D := ⟨differentiable_polynomial_family c g1.1, C, _, hC⟩
  have bounded_relation_complexity_comp := (integrality_iff_valuation_le c local_congruence_of_intertwining hy g1.1).differentiableAt
  have h_loc_16586 := ((integrality_iff_valuation_le c local_congruence_of_intertwining hy (differentiable_on_of_germ c mem_of_compatible_ring_lift)).differentiableAt.fun_mul ((bounded_relation_complexity_comp.fun_pow 2).fun_inv (pow_ne_zero 2 g2))).hasFDerivAt
  generalize fderiv ℂ (fun z => affine_lie_morphism_of_torsion_fixed y c g z * (G z ^ 2)⁻¹) 0 = a at h_loc_16586
  have dA : Differentiable ℂ fun z => affine_lie_morphism_of_torsion_fixed y c g 0 * (G 0 ^ 2)⁻¹ + a z := by fun_prop
  obtain ⟨C', hC'⟩ := matrix_criterion_of_valuation_reduction.isCompact_closure.exists_bound_of_continuousOn dA.continuous.continuousOn
  replace hC' := fun x m => hC' _ (subset_closure (exists_local_polynomial_expansion c (x := x) (f := 0) m).1)
  have image_mem_of_dual_frames : admissible_polynomial_family_estimate y c (fun z => affine_lie_morphism_of_torsion_fixed y c g 0 * (G 0 ^ 2)⁻¹ + a z) ∈ intertwining_condition D :=
    ⟨differentiable_polynomial_family c dA.differentiableOn, C', 0, fun x m => (hC' x m).trans_eq (by simp)⟩
  have hA := fun z m => polynomial_lift_apply c (y := y) (G := fun z => affine_lie_morphism_of_torsion_fixed y c g 0 * (G 0 ^ 2)⁻¹ + a z) (z := z) m
  change ∀ x ∈ D.X, ‖admissible_polynomial_family_estimate y c (fun z => affine_lie_morphism_of_torsion_fixed y c g 0 * (G 0 ^ 2)⁻¹ + a z) x‖ ≤ C' at hC'
  generalize admissible_polynomial_family_estimate y c (fun z => affine_lie_morphism_of_torsion_fixed y c g 0 * (G 0 ^ 2)⁻¹ + a z) = A at image_mem_of_dual_frames hA hC'
  have mul_height_le_exp_of_log_height := mul_mem (_root_.pow_mem mG 2) image_mem_of_dual_frames
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := H D hn M ((differential_anticommutes_with_action D + 1) * ((4 * n + 1) * w) * 2) k _ (C ^ 2 * C') p d mul_height_le_exp_of_log_height.1 (fun x m => by
    rw [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, pow_mul, mul_right_comm, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC x m) 2) (hC' x m) (norm_nonneg _) (sq_nonneg _)) (le_trans (by
      have : differential_anticommutes_with_action D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
      rw [mul_assoc c₁]
      exact Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_right ((4 * n + 1) * w) this])) hk)
  have z0 : ∀ x ∈ D.X, SiegelGeometry.HomogeneousEliminationData (s x) (s y) → ∀ γ ∈ D.norm_kronecker_eq_mul M, arithmeticAction_1 γ x ≠ y → admissible_polynomial_family_estimate y c G (arithmeticAction_1 γ x) = 0 := fun x m ⟨t, _, e⟩ γ i q => by
    have m' := matrix_action_mem_of_maps_le (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level i) m
    refine lift_compatibility_of_intertwining _ (exists_local_polynomial_expansion c (f := 0) m').1 (fun z => q ?_) fun j => ?_
    · rw [← (c.bij.2 _ m').2.1, sub_eq_zero.1 z, (c.bij.2 y hy).2.1]
    · rw [(exists_local_polynomial_expansion c m').2, show s (arithmeticAction_1 γ x) j = _ from (fs j).2 γ i x m, show s (arithmeticAction_1 γ x) i₀ = _ from (fs i₀).2 γ i x m, e]
      simp only [Pi.smul_apply, smul_eq_mul]; ring
  have map_zeta_ratio_inv_action : ∀ γ : D.norm_kronecker_eq_mul M, γ ≠ 1 → admissible_polynomial_family_estimate y c G (arithmeticAction_1 γ y) = 0 := fun γ q =>
    z0 y hy ⟨1, one_ne_zero, (one_smul _ _).symm⟩ γ γ.2 fun e => q (exists_embedding_transcendental_image lv d hy γ e)
  have s1 : ∀ f, ∀ x ∈ D.X, analytic_on_complex_ball.height_estimate_of_quartic_duplication D 1 k f x = f x := fun f x m => by
    rw [analytic_on_complex_ball.height_estimate_of_quartic_duplication, one_matrix_action, show local_parameter D 1 = 1 from matrix_lift_one, automorphy_factor_one cn m, one_pow, div_one]
  have analytic_at_of_local_condition : ∀ f, affine_lie_morphism_of_torsion_fixed y c f 0 = f y := fun f => sub_self (c.cd y) ▸ (exists_local_polynomial_expansion c hy).2
  refine ⟨_, f1, f2, ?_, fun v e => ?_, fun x m q => or_iff_not_imp_right.2 fun r => ?_⟩
  · refine ((tsum_eq_single 1 fun γ q => by simp [map_zeta_ratio_inv_action γ q]).trans (s1 _ y hy)).trans ?_
    rw [Pi.mul_apply, Pi.pow_apply, ← analytic_at_of_local_condition A, hA _ parameter_product_le_1, admissible_polynomial_family_estimate, sub_self, map_zero, add_zero, analytic_at_of_local_condition]
    field_simp
  · obtain ⟨u, rfl⟩ : ∃ u, c.B *ᵥ u = v := e ▸ holds_after_finite_extension.AnalyticContinuation_1.is_unit_of_specialized_block_matrix c hc ce v
    have cont_diff_at_smul_fderiv_apply := fun γ : D.norm_kronecker_eq_mul M => fun f m => ((analytic_matrix_of_canonical_heights cn matrix_reduction_of_auxiliary_bounds lv D).2.2 γ k f (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level γ.2)).1 m
    have fd : ∀ f, D.DifferentiablePointGerm f → deriv_eval_eq_sum_linear_coeff_mul_deriv D (c.B *ᵥ u) f y = fderiv ℂ (affine_lie_morphism_of_torsion_fixed y c f) 0 u := fun f o => by rw [derivative_chart_column c o hy, fderiv_lift_at_zero]
    have transfer_definable_iff_from_distinguished_model := fun f (o : D.DifferentiablePointGerm f) => (integrality_iff_valuation_le c local_congruence_of_intertwining hy (differentiable_on_of_germ c o)).differentiableAt.hasFDerivAt
    refine ((map_ring_bifiltration_exp_mul_exp y hy _ e).unique (hasSum_single 1 fun γ q => ?_)).trans ?_
    · rw [fd _ (cont_diff_at_smul_fderiv_apply γ _ mul_height_le_exp_of_log_height).1, (((transfer_definable_iff_from_distinguished_model _ (arithmetic_pullback_mem c (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level γ.2) mG).1).pow 2).fun_mul (transfer_definable_iff_from_distinguished_model _ (cont_diff_at_smul_fderiv_apply γ _ image_mem_of_dual_frames).1)
        |>.congr_of_eventuallyEq (.of_forall fun z => mul_div_assoc _ _ _) : HasFDerivAt (affine_lie_morphism_of_torsion_fixed y c (analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k (admissible_polynomial_family_estimate y c G ^ 2 * A))) _ 0).fderiv,
        analytic_at_of_local_condition, map_zeta_ratio_inv_action γ q]
      simp
    rw [fd _ (cont_diff_at_smul_fderiv_apply 1 _ mul_height_le_exp_of_log_height).1, fd _ mem_of_compatible_ring_lift, ((bounded_relation_complexity_comp.hasFDerivAt.pow 2).fun_mul h_loc_16586 |>.congr_of_eventuallyEq
      ((bounded_relation_complexity_comp.continuousAt.eventually_ne g2).mono fun z q => by field_simp) : HasFDerivAt (affine_lie_morphism_of_torsion_fixed y c g) _ 0).fderiv,
      ((bounded_relation_complexity_comp.hasFDerivAt.pow 2).fun_mul (a.hasFDerivAt.const_add (affine_lie_morphism_of_torsion_fixed y c g 0 * (G 0 ^ 2)⁻¹)) |>.congr_of_eventuallyEq
        ((def_101.eventually_mem parameter_product_le_1).mono fun z m => (s1 _ _ (c.bij.1 _ m).1).trans (congrArg₂ (· ^ 2 * ·) (polynomial_lift_apply c m) (hA z m))) :
          HasFDerivAt (affine_lie_morphism_of_torsion_fixed y c (analytic_on_complex_ball.height_estimate_of_quartic_duplication D (1 : D.norm_kronecker_eq_mul M) k (admissible_polynomial_family_estimate y c G ^ 2 * A))) _ 0).fderiv, map_zero, add_zero]
  · refine (tsum_congr fun γ => ?_).trans tsum_zero
    simp [z0 x m q γ γ.2 fun e => r ⟨γ⁻¹, inv_mem γ.2, by rw [← e, ← matrix_mul_action_eq_comp_apply, inv_mul_cancel, one_matrix_action]⟩]
end finite_scale_index.polynomial_differentiation_condition_1.J
