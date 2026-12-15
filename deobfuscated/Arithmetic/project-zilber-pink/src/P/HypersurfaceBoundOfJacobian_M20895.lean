import P.Eval2SmulOfIsHomogeneous_M89575
import P.TrdegOfIndependentCoordinatePolynomial_M99357
import P.DifferentialHeightData_M91580

set_option autoImplicit false
noncomputable section
namespace finite_scale_index
open Matrix Complex MvPolynomial
open SiegelGeometry (HomogeneousEliminationData ThresholdIndexedPath complex_family_growth exists_uniform_residue_bound ex)
namespace local_approximation_bound
open SiegelGeometry.F

theorem local_injectivity_of_derivative_1 {m : ℕ} {κ : Type} [Fintype κ] {g : (Fin m → ℂ) → κ → ℂ} {r : ℝ} (tendsto_inv_pow_at_top_zero : 0 < r) {c₀ : κ}
    (d : DifferentiableOn ℂ g (Metric.ball 0 r)) (h0 : g 0 c₀ ≠ 0)
    (i : Function.Injective (fderiv ℂ (fun w : Fin (m + 1) → ℂ => (1 + w 0) • g (Fin.tail w)) 0)) :
    ∃ r' ≤ r, 0 < r' ∧ (∀ w ∈ Metric.ball 0 r', g w c₀ ≠ 0) ∧
      DifferentiableOn ℂ (fun w c => g w c / g w c₀) (Metric.ball 0 r') ∧
      Function.Injective (fderiv ℂ (fun w c => g w c / g w c₀) 0) := by
  have d0 := d.differentiableAt (Metric.ball_mem_nhds 0 tendsto_inv_pow_at_top_zero)
  have bounded_polynomial_projection := differentiableAt_pi.1 d0 c₀
  obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff_ball.1 (bounded_polynomial_projection.continuousAt.eventually_ne h0)
  have nz : ∀ w ∈ Metric.ball (0 : Fin m → ℂ) (min r ε), g w c₀ ≠ 0 := fun w h =>
    he w (Metric.ball_subset_ball (min_le_right _ _) h)
  have d1 := differentiableOn_pi.1 (d.mono (Metric.ball_subset_ball (min_le_left r ε)))
  have d2 : DifferentiableOn ℂ (fun w c => g w c / g w c₀) (Metric.ball 0 (min r ε)) :=
    differentiableOn_pi.2 fun c => ((d1 c).mul ((d1 c₀).inv nz)).congr fun _ _ => div_eq_mul_inv _ _
  have nb := Metric.ball_mem_nhds (0 : Fin m → ℂ) (lt_min tendsto_inv_pow_at_top_zero e0)
  refine ⟨_, min_le_left _ _, lt_min tendsto_inv_pow_at_top_zero e0, nz, d2, (injective_iff_map_eq_zero _).2 fun v wed_100 => ?_⟩
  have e1 := ((bounded_polynomial_projection.hasFDerivAt.smul (d2.differentiableAt nb).hasFDerivAt).congr_of_eventuallyEq (f₁ := g)
    (Filter.mem_of_superset nb fun w h => funext fun c => (mul_div_cancel₀ _ (nz w h)).symm)).fderiv
  let τ : (Fin (m + 1) → ℂ) →L[ℂ] Fin m → ℂ := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.succ
  have e2 : HasFDerivAt (fun w : Fin (m + 1) → ℂ => (1 + w 0) • g (Fin.tail w)) _ 0 :=
    ((hasFDerivAt_apply (𝕜 := ℂ) (0 : Fin (m + 1)) (0 : Fin (m + 1) → ℂ)).const_add (1 : ℂ)).smul
      (HasFDerivAt.comp (g := g) 0 d0.hasFDerivAt τ.hasFDerivAt)
  rw [e2.fderiv] at i
  have z := (injective_iff_map_eq_zero _).1 i (Fin.cons (-(fderiv ℂ (fun w => g w c₀) 0 v / g 0 c₀)) v) (by
    have t : ∀ a : ℂ, τ (Fin.cons a v) = v := fun a => rfl
    funext c
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, t, e1]
    simp [wed_100, show Fin.tail (0 : Fin (m + 1) → ℂ) = 0 from rfl]
    field_simp
    ring)
  exact funext fun j => congrFun z j.succ

theorem hypersurface_bound_of_jacobian (fill : SiegelGeometry.zilber_pink_height_bound_1) (hierarchy_le_of_domain_vector : SiegelGeometry.object_condition) (shifted_commutator_sandwich_eq_zero : coordinate_field) (mul_106 : projective_image_homogenization_principle) (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36)
    (coordinate_bound_of_growth : F.mv_polynomial_elimination_property) (ch : RationalBoxApproximation.differential_continuity_condition_36) (ho : RationalBoxApproximation.analytic_differential_condition_7) (eventually_one_le_weighted_norm_sq : RationalBoxApproximation.exists_local_differentiable_parametrization) (lo : RationalBoxApproximation.signed_level_compact_cover_criterion) (rk : F.differential_continuity_condition_14) : alg_of_size_of_invariant_siegel_quot := by
  intro D M κ _ θ 𝒯 m0 ad_cube_apply_eq_ad_apply b U y o
  have weighted_projectors_mul_inverse : ∀ γ ∈ D.norm_kronecker_eq_mul M, real_matrix_condition D.L D.y₀ γ := fun γ h => (((lv D M).1 γ).1 h).1
  have sub : mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y) ⊆ D.X := by rintro _ ⟨γ, h, x, hx, rfl⟩; exact aeval_mem_valuation_subring_2 (weighted_projectors_mul_inverse γ h) hx.1
  have pa : ∀ γ ∈ D.norm_kronecker_eq_mul M, ∀ x ∈ D.X, HomogeneousEliminationData (θ x) (θ (arithmeticAction_1 γ x)) := fun γ h x hx =>
    (b.sep x hx _ (aeval_mem_valuation_subring_2 (weighted_projectors_mul_inverse γ h) hx)).2 ⟨γ, h, rfl⟩
  have st : ∀ γ ∈ D.norm_kronecker_eq_mul M, ∀ x ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y), arithmeticAction_1 γ x ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y) := by
    rintro γ h _ ⟨δ, h', x, hx, rfl⟩
    exact ⟨γ * δ, mul_mem h h', x, hx, (matrix_mul_action_eq_comp_apply _ _ _).symm⟩
  have exi_145 : ∀ c₀, ∀ z ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y), θ z c₀ ≠ 0 → ∃ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, θ x c₀ ≠ 0 ∧ exists_intermediate_field_with_indep_generators θ c₀ z = exists_intermediate_field_with_indep_generators θ c₀ x := by
    rintro c₀ _ ⟨γ, h, x, hx, rfl⟩ z0
    obtain ⟨s, s0, e⟩ := pa γ h x hx.1
    exact ⟨x, hx, fun h => z0 (by rw [e, Pi.smul_apply, h, smul_zero]), funext fun c => by
      rw [exists_intermediate_field_with_indep_generators, e]; exact mul_div_mul_left _ _ s0⟩
  obtain ⟨k, -, transform_polynomial_pair⟩ := b.full
  have nonpos_of_binary_coordinates : ∀ f ∈ exists_valuation_comparison_family θ, D.DifferentiablePointGerm f ∧ ((∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, f x = 0) → ∀ x ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y), f x = 0) := by
    rintro _ ⟨j, P, hP, -, rfl⟩
    refine ⟨((transform_polynomial_pair j _).2 ⟨P, hP, fun _ _ => rfl⟩).1.1, ?_⟩
    rintro h _ ⟨γ, a, x, hx, rfl⟩
    obtain ⟨s, -, e⟩ := pa γ a x hx.1
    change eval _ P = 0
    rw [e, eval2_smul_of_is_homogeneous hP]; exact mul_eq_zero_of_right _ (h x hx)
  refine uniform_matrix_estimate_of_arithmetic fill hierarchy_le_of_domain_vector shifted_commutator_sandwich_eq_zero mul_106 exists_bounded_integer_kernel_generators b.model sub ⟨y, subset_group_saturation _ _ (mem_analytic_sequence_of_transform o.1)⟩
    (fun f a f' a' h => ((count_le_succ_height_mul_pi D U y o).2.2.2.2.2.2.2.1 f f' (nonpos_of_binary_coordinates f a).1 (nonpos_of_binary_coordinates f' a').1 fun x hx =>
      h x (subset_group_saturation _ _ hx)).imp (nonpos_of_binary_coordinates f a).2 (nonpos_of_binary_coordinates f' a').2) (fun z hz x hx p => ?_) (fun c₀ q => ?_)
    (fun c₀ T hT x hx h => ?_) ?_
  · obtain ⟨δ, h, rfl⟩ := (b.sep z (sub hz) x hx).1 p
    exact st δ h z hz
  · obtain ⟨R, a, h⟩ := rk D M κ θ 𝒯 m0 ad_cube_apply_eq_ad_apply b U y c₀ o q
    refine ⟨R, a, mem_vanishing_ideal_of_homogeneous.2 fun z hz z0 => ?_⟩
    obtain ⟨x, hx, x0, e⟩ := exi_145 c₀ z hz z0
    rw [e]; exact h x hx x0
  · have p0 := norm_pos_iff.2 h
    obtain ⟨K, kX, dot_product_ad_eq, hK⟩ := lo D M κ θ 𝒯 m0 ad_cube_apply_eq_ad_apply b (‖∏ i ∈ T, x i‖ / (‖x‖ ^ T.card + 1)) (by positivity)
    have joint_or_coordinate_function : ‖∏ i ∈ T, x i‖ / (‖x‖ ^ T.card + 1) * ‖x‖ ^ T.card < ‖∏ i ∈ T, x i‖ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      exact mul_lt_mul_of_pos_left (lt_add_one _) p0
    generalize ‖∏ i ∈ T, x i‖ / (‖x‖ ^ T.card + 1) = ε at hK joint_or_coordinate_function
    have sc : IsCompact (K ∩ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y)) := by
      have := dot_product_ad_eq.inter_right ((((coordinate_bound_of_growth D U y o).1 K kX dot_product_ad_eq).subset
        (Set.sep_subset _ fun Z => ∃ γ ∈ D.norm_kronecker_eq_mul M, Z = arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U y)).isClosed_sUnion (by
          rintro _ ⟨-, γ, a, rfl⟩
          rw [(trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action (weighted_projectors_mul_inverse γ a) o).2.1]; exact is_closed_auxiliary_locus (ch D).2.2.1))
      convert this using 1
      refine Set.ext fun v => and_congr_right fun wed_100 => ⟨?_, ?_⟩
      · rintro ⟨γ, a, w, hw, rfl⟩
        exact ⟨_, ⟨⟨⟨γ, weighted_projectors_mul_inverse γ a, rfl⟩, _, ⟨w, hw, rfl⟩, wed_100⟩, γ, a, rfl⟩, w, hw, rfl⟩
      · rintro ⟨_, ⟨-, γ, a, rfl⟩, w, hw, rfl⟩
        exact ⟨γ, a, w, hw, rfl⟩
    have := isCompact_iff_compactSpace.1 sc
    have matrix_reduction_of_auxiliary_bounds : ∀ c, Continuous fun p : ↥(K ∩ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y)) × (κ → ℂ) => θ p.1 c := fun c =>
      (((ho D).2.1 _ (b.integral_of_derivation_valuation_bounds c).1).1.mono fun v wed_100 => kX wed_100.1).restrict.comp continuous_fst
    have valuation_det_le_of_span := isClosedMap_snd_of_compactSpace _
      (isClosed_eq (continuous_pi matrix_reduction_of_auxiliary_bounds) ((matrix_reduction_of_auxiliary_bounds c₀).smul continuous_snd))
    have op : IsOpen {z : κ → ℂ | ε * ‖z‖ ^ T.card < ‖∏ i ∈ T, z i‖} := isOpen_lt (by fun_prop) (by fun_prop)
    obtain ⟨⟨v, _⟩, e, rfl⟩ := closure_minimal (by
      rintro _ ⟨h1, z, ⟨hz, z0⟩, rfl⟩
      have specialize_integer_variables : θ z = θ z c₀ • exists_intermediate_field_with_indep_generators θ c₀ z := funext fun c => (mul_div_cancel₀ _ z0).symm
      obtain ⟨δ, a, v, wed_100, rfl⟩ := hK T hT z (sub hz) (by
        have pr : ∏ i ∈ T, θ z i = θ z c₀ ^ T.card * ∏ i ∈ T, exists_intermediate_field_with_indep_generators θ c₀ z i := by
          rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => congrFun specialize_integer_variables i
        rw [pr, congrArg norm specialize_integer_variables, norm_smul, mul_pow, norm_mul, norm_pow, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (le_of_lt h1) (by positivity))
      obtain ⟨s, s0, e⟩ := pa δ a v (kX wed_100)
      have := st _ (inv_mem a) _ hz
      rw [← matrix_mul_action_eq_comp_apply, inv_mul_cancel, one_matrix_action] at this
      refine ⟨(⟨v, wed_100, this⟩, exists_intermediate_field_with_indep_generators θ c₀ (arithmeticAction_1 δ v)), smul_right_injective _ s0 ?_, rfl⟩
      change s • θ v = s • θ v c₀ • exists_intermediate_field_with_indep_generators θ c₀ (arithmeticAction_1 δ v)
      rw [smul_smul, ← e]
      exact specialize_integer_variables.trans (congrArg (· • exists_intermediate_field_with_indep_generators θ c₀ (arithmeticAction_1 δ v)) (congrFun e c₀))) valuation_det_le_of_span (op.inter_closure ⟨joint_or_coordinate_function, hx⟩)
    have e' : θ v = θ v c₀ • _ := e
    have v0 : θ v c₀ ≠ 0 := fun z => b.model.ne v (kX v.2.1) (by rw [e', z, zero_smul])
    exact ⟨v, ⟨v.2.2, v0⟩, funext fun c => by rw [exists_intermediate_field_with_indep_generators, congrFun e' c]; exact mul_div_cancel_left₀ _ v0⟩
  · rintro c₀ _ ⟨z, ⟨hz, z0⟩, rfl⟩
    obtain ⟨x, hx, x0, e⟩ := exi_145 c₀ z hz z0
    obtain ⟨o', em⟩ := (polynomial_continuity_2 D U y o).1 x hx
    obtain ⟨r, Φ, tendsto_inv_pow_at_top_zero, p0, mem, transfer_definable_iff_from_distinguished_model, inj⟩ := eventually_one_le_weighted_norm_sq D M κ θ 𝒯 m0 ad_cube_apply_eq_ad_apply b U x o'
    rw [chart_fiber_eq hx.2] at mem
    rw [← p0] at e x0
    rw [← em]
    obtain ⟨r', le, p, nz, d, i⟩ := local_injectivity_of_derivative_1 (g := fun w => θ (Φ w)) tendsto_inv_pow_at_top_zero
      (differentiableOn_pi.2 fun c => transfer_definable_iff_from_distinguished_model _ (b.integral_of_derivation_valuation_bounds c).1) x0 (inj 1 one_ne_zero)
    exact ⟨_, r', p, e.symm, d, i, fun w h =>
      ⟨Φ w, ⟨subset_group_saturation _ _ (mem w (Metric.ball_subset_ball le h)), nz w h⟩, rfl⟩⟩
end local_approximation_bound

end finite_scale_index
