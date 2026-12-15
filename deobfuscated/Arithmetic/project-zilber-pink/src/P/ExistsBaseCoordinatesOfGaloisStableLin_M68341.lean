import P.CompatibleLevelOperators_M12611
import P.TransferDefinableIffFromDistinguishedM_M04895
import P.MemAlgebraicNumbersIff_M58772

set_option autoImplicit false
noncomputable section
open PolynomialMethods.F
namespace finite_scale_index.local_approximation_bound.M
open Matrix Complex MvPolynomial
open SiegelGeometry (HomogeneousEliminationData ThresholdIndexedPath complex_family_growth exists_uniform_residue_bound ex)
open finite_scale_index.L
theorem field_matrix_of_valuation_condition (lv : finite_scale_index.F.CanonicalHeights_1) (count_le_succ_height_mul_pi : finite_scale_index.F.lie_trace_nondegeneracy) (polynomial_continuity_2 : finite_scale_index.F.polynomial_continuity_condition_17) (lie_compatible_arithmetic_action : finite_scale_index.F.continuous_polynomial_condition_36) (alg : alg_of_size_of_invariant_siegel_quot) : matrix_descent_condition_1 := by
  rintro D M κ _ θ 𝒯 m0 ad_cube_apply_eq_ad_apply b
  have iterated_directional_deriv : ∀ U y, D.SmallRangeSequence U y → exists_uniform_specialization_bounds D.L D.y₀ U = D.analytic_sequence_of_auxiliary_hypotheses U y := fun U y a => Set.ext fun v => and_congr_right fun _ =>
    ⟨fun h => sub_mem h a.2.2, fun h => by have := add_mem h a.2.2; rwa [sub_add_cancel] at this⟩
  have sp : ∀ S, field_matrix_data D M S ↔ ∃ U y, D.SmallRangeSequence U y ∧ S = mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y) := fun S =>
    ⟨fun ⟨U, s, ⟨y, hy⟩, e⟩ => ⟨U, y, ⟨hy.1, s, hy.2⟩, by rw [← iterated_directional_deriv U y ⟨hy.1, s, hy.2⟩]; exact e⟩,
      fun ⟨U, y, a, e⟩ => ⟨U, a.2.1, ⟨y, a.1, a.2.2⟩, by rw [iterated_directional_deriv U y a]; exact e⟩⟩
  refine ⟨sp, fun p hp => ?_⟩
  have am := (count_le_succ_height_mul_pi D ⊥ p (bot_lie_subspace_properties hp)).2.2.2.2.1
  have le : ∀ U, D.SmallRangeSequence U p → D.analytic_sequence_of_auxiliary_hypotheses (D.subobject_of_weighted_submodule p) p ⊆ D.analytic_sequence_of_auxiliary_hypotheses U p := fun U a v h => ⟨h.1, derivation_residue_set_mono_1 (V := D.subobject_of_weighted_submodule p) (sInf_le a.2) h.2⟩
  have mv : ∀ U y, D.SmallRangeSequence U y → p ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y) → ∃ γ ∈ D.norm_kronecker_eq_mul M, D.SmallRangeSequence (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) p ∧
      arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U y = D.analytic_sequence_of_auxiliary_hypotheses (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) p ∧ D.dyadic_quadratic_valuation_bound (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) p = D.dyadic_quadratic_valuation_bound U y := by
    rintro U y a ⟨γ, hγ, v, wed_100, rfl⟩
    obtain ⟨o, e⟩ := (polynomial_continuity_2 D U y (lie_compatible_of_small_range a)).1 v wed_100
    obtain ⟨c, d, f⟩ := trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action (((lv D M).1 γ).1 hγ).1 o
    exact ⟨γ, hγ, ⟨hp, c.2.1, mem_residue_set_map (by simpa using add_mem wed_100.2 a.2.2)⟩, by rw [← d, chart_fiber_eq wed_100.2], f.trans e⟩
  have mollify_support_and_fderiv := fun U y (a : D.SmallRangeSequence U y) => (alg D M κ θ 𝒯 m0 ad_cube_apply_eq_ad_apply b U y (lie_compatible_of_small_range a)).2
  have mul_idempotent_both : p ∈ coordinate_neighborhood_1 D M p := subset_group_saturation _ _ (mem_analytic_sequence_of_transform hp)
  refine ⟨⟨⟨(sp _).2 ⟨_, _, am, rfl⟩, mul_idempotent_both⟩, fun S h => ?_⟩, mollify_support_and_fderiv _ _ am, fun N => ⟨?_, ?_⟩⟩
  · obtain ⟨U, y, a, rfl⟩ := (sp S).1 h.1
    obtain ⟨γ, hγ, c, d, -⟩ := mv U y a h.2
    rintro _ ⟨δ, hδ, v, wed_100, rfl⟩
    obtain ⟨w, hw, rfl⟩ := d.symm.subset (le _ c wed_100)
    exact ⟨δ * γ, mul_mem hδ hγ, w, hw, (matrix_mul_action_eq_comp_apply _ _ _).symm⟩
  · rintro ⟨U, y, a, d, e⟩
    obtain ⟨γ, hγ, c, -, f⟩ := mv U y a (e ▸ mul_idempotent_both)
    exact ⟨_, c, f.trans ((mollify_support_and_fderiv U y a).symm.trans ((congrArg _ e.symm).trans (mollify_support_and_fderiv _ _ am))),
      matrix_condition_map (((lv D M).1 γ).1 hγ).1 d⟩
  · rintro ⟨U, a, e, d⟩
    exact ⟨U, p, a, d, congrArg (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M)) (((polynomial_continuity_2 D _ p (lie_compatible_of_small_range am)).2.1 U (lie_compatible_of_small_range a) (le U a)).2 e.le)⟩
end finite_scale_index.local_approximation_bound.M
namespace finite_scale_index.finite_family_element.M
open Matrix Complex finite_scale_index.IsHypersurfacePresentation Metric Filter
open MvPolynomial (eval)
open SiegelGeometry (complex_family_growth exists_uniform_residue_bound HomogeneousEliminationData)
variable {D : IsHypersurfacePresentation} {M : ℕ} {κ : Type} {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {y : ℂ → complex_coordinate_condition D.n ℝ} [Fintype κ] {𝒯 : Finset (Finset κ)} {W : Set (complex_coordinate_condition D.n ℝ)}
theorem transfer_definable_iff_from_distinguished_model (B : D.Base M θ 𝒯) (hy : D.PowerSeriesIntegralModel y) (P : MvPolynomial κ ℂ) :
    DifferentiableOn ℂ (fun t => eval (θ (y t)) P) (ball 0 1) := by
  simp only [MvPolynomial.eval_eq]
  refine .fun_sum fun m _ => .const_mul (.fun_finsetProd fun i _ => .fun_pow ?_ _) _
  obtain ⟨φ, a, b⟩ := (B.integral_of_derivation_valuation_bounds i).1
  exact (a.comp (differentiableOn_pi.2 hy.1) fun t ht => ⟨_, hy.2.1 t ht, rfl⟩).congr fun t ht => b _ (hy.2.1 t ht)

theorem exi_100 (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (B : D.Base M θ 𝒯) (hy : D.PowerSeriesIntegralModel y) : ∃ (c₀ : κ) (r : ℂ),
    (∀ t ∈ ball (0 : ℂ) 1, r * t ∈ ball (0 : ℂ) 1 ∧ θ (y (r * t)) c₀ ≠ 0) ∧ D.PowerSeriesIntegralModel fun t => y (r * t) := by
  have exi_122 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨c₀, c1⟩ := Function.ne_iff.1 (B.model.ne _ (hy.2.1 0 exi_122))
  obtain ⟨r, tendsto_inv_pow_at_top_zero, r1, r2⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ t ∈ ball (0 : ℂ) r, θ (y t) c₀ ≠ 0 := by
    have := transfer_definable_iff_from_distinguished_model B hy (.X c₀)
    simp only [MvPolynomial.eval_X] at this
    obtain ⟨ε, a, b⟩ := Metric.eventually_nhds_iff_ball.1
      ((this.differentiableAt (isOpen_ball.mem_nhds exi_122)).continuousAt.eventually_ne c1)
    exact ⟨min ε 1, lt_min a one_pos, min_le_right _ _, fun t ht => b t (ball_subset_ball (min_le_left _ _) ht)⟩
  have im : (fun t : ℂ => r * t) '' ball 0 1 = ball 0 r := (smul_unitBall (ofReal_ne_zero.2 tendsto_inv_pow_at_top_zero.ne')).trans (by
    rw [norm_real, Real.norm_of_nonneg tendsto_inv_pow_at_top_zero.le])
  have m0 : ∀ t ∈ ball (0 : ℂ) 1, r * t ∈ ball (0 : ℂ) r := fun t ht => im.le ⟨t, ht, rfl⟩
  have m1 := fun t ht => ball_subset_ball r1 (m0 t ht)
  have not_countable_image_ball := not_countable_image_ball ch weighted_projectors_mul_inverse hy tendsto_inv_pow_at_top_zero r1
  rw [← im, Set.image_image] at not_countable_image_ball
  exact ⟨c₀, r, fun t ht => ⟨m1 t ht, r2 _ (m0 t ht)⟩, fun i => (hy.1 i).comp (differentiable_id.const_mul _).differentiableOn m1,
    fun t ht => hy.2.1 _ (m1 t ht), by_contra fun u =>
      not_countable_image_ball ((Set.countable_singleton _).mono (Set.forall_mem_image.2 fun t ht => by_contra fun z => u ⟨t, ht, z⟩))⟩

theorem exists_bounded_galois_extension (mul_106 : SiegelGeometry.F.projective_image_homogenization_principle) (B : D.Base M θ 𝒯) (hy : D.PowerSeriesIntegralModel y) : ∃ W, SiegelGeometry.F.matrix_domain_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) W ∧
    (∀ t ∈ ball (0 : ℂ) 1, y t ∈ W) ∧ ∀ Z, SiegelGeometry.F.Closed_1 D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) Z → (∀ t ∈ ball (0 : ℂ) 1, y t ∈ Z) → W ⊆ Z := by
  have d1 := transfer_definable_iff_from_distinguished_model B hy
  have distinguished_field_element_1 : ∀ x ∈ y '' ball 0 1, x ∈ D.X := Set.forall_mem_image.2 hy.2.1
  have singleton_height_bound_iff := (mul_106 _ _ _ _ _ B.model).1 _ distinguished_field_element_1 ⟨_, 0, mem_ball_self one_pos, rfl⟩ (by
    rintro _ ⟨_, P, -, -, rfl⟩ _ ⟨_, Q, -, -, rfl⟩ e
    exact (((d1 P).analyticOnNhd isOpen_ball).eq_zero_or_eq_zero_of_mul_eq_zero ((d1 Q).analyticOnNhd isOpen_ball)
      (fun t ht => e _ ⟨t, ht, rfl⟩) (convex_ball 0 1).isPreconnected).imp Set.forall_mem_image.2 Set.forall_mem_image.2)
  refine ⟨_, singleton_height_bound_iff, fun t a => ⟨hy.2.1 t a, fun f _ b => b _ ⟨t, a, rfl⟩⟩, ?_⟩
  rintro _ ⟨T, a, rfl⟩ b x c
  exact ⟨c.1, fun f e => c.2 f (a e) (Set.forall_mem_image.2 fun t ht => (b t ht).2 f e)⟩

theorem analytic_curve_coordinate_relation (shifted_commutator_sandwich_eq_zero : SiegelGeometry.F.coordinate_field) (mul_106 : SiegelGeometry.F.projective_image_homogenization_principle) (exists_bounded_integer_kernel_generators : SiegelGeometry.F.zilber_pink_height_conjecture) (B : D.Base M θ 𝒯) (singleton_height_bound_iff : SiegelGeometry.F.matrix_domain_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) W)
    {c₀ : κ} (h : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ W ∧ θ (y t) c₀ ≠ 0) :
    complex_family_growth (SiegelGeometry.F.dim D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) W) fun t => SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ (y t) := fun j => by
  have h0 : ∃ τ ∈ W, θ τ c₀ ≠ 0 := ⟨_, h 0 (mem_ball_self one_pos)⟩
  have mollify_support_and_fderiv := (exists_bounded_integer_kernel_generators _ _ _ _ _ B.model).2 W c₀ singleton_height_bound_iff h0
  have pr := (((mul_106 _ _ _ _ _ B.model).2 c₀).1 W singleton_height_bound_iff h0).1
  generalize SiegelGeometry.F.dim D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) W = d at j mollify_support_and_fderiv
  by_contra e
  have : d + 1 ≤ SiegelGeometry.F.exists_primitive_element_over_basis (SiegelGeometry.F.vanishing_of_homogeneous_saturation θ c₀ W) := by
    refine ((shifted_commutator_sandwich_eq_zero _ _ pr).1 _).2 ⟨j, fun R a => by_contra fun b => e ⟨R, b, fun t ht => ?_⟩⟩
    have c := MvPolynomial.mem_vanishingIdeal_iff.1 a _ ⟨_, h t ht, rfl⟩
    rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_eq_eval] at c
    exact c
  omega

theorem valuation_family_differentiation (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (al : alg_of_size_of_invariant_siegel_quot) (exists_bounded_integer_kernel_generators : SiegelGeometry.F.zilber_pink_height_conjecture) (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) (B : D.Base M θ 𝒯) (hy : D.PowerSeriesIntegralModel y)
    (singleton_height_bound_iff : SiegelGeometry.F.matrix_domain_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) W) (polynomial_differentiation_condition_1 : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ W) : 0 < SiegelGeometry.F.dim D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) W := by
  have exi_122 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have x0 := hy.2.1 0 exi_122
  obtain ⟨no, -⟩ := exists_bounded_integer_kernel_generators _ _ _ _ _ B.model
  have nb : D.lie_subspace_compatible ⊥ (y 0) := by
    refine ⟨x0, fun _ _ _ e => ?_, fun x e => ?_⟩
    · rw [(Submodule.mem_bot ℚ).1 e, mulVec_zero]; exact zero_mem _
    · rw [eq_zero_of_mem_bot_residue (rational_cast_mem_real_span e), mulVec_zero]; exact zero_mem _
  obtain ⟨o, -⟩ := al D M κ θ 𝒯 M0 lie_word_functional_list B ⊥ (y 0) nb
  have def_101 : ∀ x ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses ⊥ (y 0)), ∃ γ ∈ D.norm_kronecker_eq_mul M, x = arithmeticAction_1 γ (y 0) := by
    rintro x ⟨γ, a, z, b, c⟩
    exact ⟨γ, a, c.trans (congrArg (arithmeticAction_1 γ) (sub_eq_zero.1 (eq_zero_of_mem_bot_residue b.2)))⟩
  refine Nat.zero_lt_of_lt (((n1 _ _ _ no).2.2.2.2 _ o).2 W singleton_height_bound_iff
    ⟨fun x a => mem_of_closed_of_elimination singleton_height_bound_iff.1 (polynomial_differentiation_condition_1 0 exi_122) (closed_subset_domain_1 o.1 a) ((B.sep _ x0 _ (closed_subset_domain_1 o.1 a)).2 (def_101 x a)),
      fun a => not_countable_image_ball ch weighted_projectors_mul_inverse hy one_pos le_rfl ?_⟩)
  have : Countable (transform_compatible D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  refine (Set.countable_range fun γ : transform_compatible D.n ℤ => γ.map (Int.cast : ℤ → ℝ) *ᵥ y 0).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨γ, -, c⟩ := def_101 _ (a (polynomial_differentiation_condition_1 t ht))
  exact ⟨γ.1, c.symm⟩

theorem field_differential_of_height (count_le_succ_height_mul_pi : finite_scale_index.F.lie_trace_nondegeneracy) (polynomial_matrix_data_5 : finite_scale_index.F.small_range_lie_subspace_laws) (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (al : alg_of_size_of_invariant_siegel_quot) (as : holds_for_admissible_forms) (shifted_commutator_sandwich_eq_zero : SiegelGeometry.F.coordinate_field) (mul_106 : SiegelGeometry.F.projective_image_homogenization_principle)
    (exists_bounded_integer_kernel_generators : SiegelGeometry.F.zilber_pink_height_conjecture) (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) (t0 : matrix_descent_condition_1) (t1 : finite_scale_index.F.adjoint_mem_and_neg_eigenvalue) : field_tower_condition_1 := by
  rintro D M κ _ θ 𝒯 M0 lie_word_functional_list B V U N v y w hV hy hw rk wei_121 wed_100 hU hm h
  replace t0 := t0 D M κ θ 𝒯 M0 lie_word_functional_list B
  obtain ⟨c₀, y', w', e0, a1, c1, hw, rk, wei_121, h⟩ : ∃ (c₀ : κ) (y' : ℂ → complex_coordinate_condition D.n ℝ) (w' : ℂ → transform_compatible D.n ℂ), y 0 = y' 0 ∧
      D.PowerSeriesIntegralModel y' ∧ (∀ t ∈ ball (0 : ℂ) 1, θ (y' t) c₀ ≠ 0) ∧ SiegelGeometry.DifferentiablePointGerm (exists_uniform_residue_bound w') ∧ complex_family_growth 1 (exists_uniform_residue_bound w') ∧
      w' 0 = v.map (Int.cast : ℤ → ℂ) ∧ ∀ t ∈ ball (0 : ℂ) 1, y' t ∈ V ∧ D.weighted_witt_matrix_condition (w' t) (y' t) := by
    obtain ⟨c₀, r, m, a1⟩ := exi_100 ch weighted_projectors_mul_inverse B hy
    refine ⟨c₀, fun t => y (r * t), fun t => w (r * t), congrArg y (mul_zero r).symm, a1, fun t ht => (m t ht).2, fun i =>
      (hw i).comp (differentiable_id.const_mul r).differentiableOn fun t ht => (m t ht).1, fun j => ?_,
      (congrArg w (mul_zero r)).trans wei_121, fun t ht => h _ (m t ht).1⟩
    exact (rk j).imp fun P a => ⟨a.1, fun t ht => a.2 _ (m t ht).1⟩
  rw [e0] at hU hm ⊢
  clear e0 hy
  obtain ⟨U', u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := as D M κ θ 𝒯 M0 lie_word_functional_list B _ c₀ a1 c1
  have add_le_mul_add_div := t1 D U U' N v y' w' a1 hw rk wei_121 wed_100 hU u1 fun t ht => ⟨mem_subfield_of_algebraic_sequence t ht, (h t ht).2⟩
  obtain ⟨W, singleton_height_bound_iff, polynomial_differentiation_condition_1, is_adjoint_weight_basis⟩ := exists_bounded_galois_extension mul_106 B a1
  have mul_pow_add_sq_le := triple_sub_one_mul_eq_zero _ _ add_le_mul_add_div (analytic_curve_coordinate_relation shifted_commutator_sandwich_eq_zero mul_106 exists_bounded_integer_kernel_generators B singleton_height_bound_iff fun t ht => ⟨polynomial_differentiation_condition_1 t ht, c1 t ht⟩)
  obtain ⟨s1, s2⟩ := (polynomial_matrix_data_5 D U' _).2 u1
  rw [slice_eq_of_attains_bound count_le_succ_height_mul_pi hU hm] at s2
  obtain ⟨mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := al D M κ θ 𝒯 M0 lie_word_functional_list B _ _ (small_range_sequence_spec s1)
  obtain ⟨no, -⟩ := exists_bounded_integer_kernel_generators _ _ _ _ _ B.model
  refine ⟨W, singleton_height_bound_iff, polynomial_differentiation_condition_1 0 (mem_ball_self one_pos), is_adjoint_weight_basis V hV fun t ht => (h t ht).1, valuation_family_differentiation M0 lie_word_functional_list ch weighted_projectors_mul_inverse al exists_bounded_integer_kernel_generators n1 B a1 singleton_height_bound_iff polynomial_differentiation_condition_1,
    fun x hx => ?_⟩
  have invariant_period_coefficient := is_adjoint_weight_basis _ mul_vec_eq_zero_of_det_ne_zero.1 (fun t ht =>
    ⟨1, one_mem _, _, ⟨(mem_subfield_of_algebraic_sequence t ht).1, derivation_residue_set_mono_1 le_sup_left (mem_subfield_of_algebraic_sequence t ht).2⟩, (one_matrix_action _).symm⟩) hx
  have h_le_6298 := (t0.2 x (closed_subset_domain_1 singleton_height_bound_iff.1 hx)).1.2 ⟨(t0.1 _).2 ⟨_, _, s1, rfl⟩, invariant_period_coefficient⟩
  have exponent_table := (n1 _ _ _ no).2.2.2.1 _ _ h_le_6298
  have valuation_seven_and_six_sevenths := (t0.2 _ hU.1).2.1
  rw [determinant_product_equations_of_pos] at exponent_table
  rw [valuation_seven_and_six_sevenths]
  omega

end finite_scale_index.finite_family_element.M
theorem PolynomialMethods.F.exists_base_coordinates_of_galois_stable_line {σ : ℂ ≃+* ℂ} {ζ x : ℂ} (h : σ ζ = ζ) (m : x ∈ IntermediateField.adjoin ℚ {ζ}) : σ x = x :=
  (IntermediateField.adjoin_le_iff (T := (RingHom.eqLocusField σ.toRingHom (.id ℂ)).toIntermediateField fun q => map_ratCast σ q)).2
    (Set.singleton_subset_iff.2 h) m
namespace finite_scale_index.fib_100.descends_to_subfield
open Matrix Module finite_scale_index.L finite_scale_index.IsHypersurfacePresentation
open SiegelGeometry (HomogeneousEliminationData)
theorem field_differential_of_projectors (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : SiegelGeometry.F.prime_level_subgroup_1) (lv : finite_scale_index.F.CanonicalHeights_1) (polynomial_matrix_data_5 : finite_scale_index.F.small_range_lie_subspace_laws) (lie_compatible_arithmetic_action : finite_scale_index.F.continuous_polynomial_condition_36) (polynomial_continuity_condition_holds_1 : finite_scale_index.F.polynomial_continuity_condition_4) (fd : finite_scale_index.F.multivariate_polynomial_hypothesis_2)
    (t0 : matrix_descent_condition_1) (ho : RationalBoxApproximation.analytic_differential_condition_7) (re : intermediate_field_matrix_condition_19) (al : alg_of_size_of_invariant_siegel_quot) (exists_alg_equiv_of_fixed_values : unlikely_intersection_height_bound_3) : field_matrix_condition := by
  intro S D M M0 lie_word_functional_list ζ hz
  replace exists_alg_equiv_of_fixed_values := exists_alg_equiv_of_fixed_values S D
  generalize S.C D = C at exists_alg_equiv_of_fixed_values hz ⊢
  obtain ⟨B, hζ⟩ := C.base M M0 lie_word_functional_list
  replace t0 := t0 D M _ _ _ M0 lie_word_functional_list B
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have h_loc_13500 : ∀ U y, mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y) ⊆ D.X := by
    rintro U y _ ⟨γ, a, x, b, rfl⟩
    exact local_approximation_bound.aeval_mem_valuation_subring_2 (((lv D M).1 γ).1 a).1 b.1
  have exists_independent_descent : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ M) = C.ζ M → ∀ p ∈ D.X, ∃ p', SiegelGeometry.F.FilteredMatrixExpansion D.X (C.θ M) σ p p' ∧ D.sd p' = D.sd p :=
    fun σ h p hp => by
      obtain ⟨p', u, m, c⟩ := (C.ex M σ M0 lie_word_functional_list h).1 p hp
      exact ⟨p', (C.ex M σ M0 lie_word_functional_list h).2 p p' u m c, (exists_alg_equiv_of_fixed_values σ p p' u m).1⟩
  refine ⟨(t0.1 _).2 ⟨⊤, D.y₀, ⟨x0, fun _ _ _ _ => trivial, mem_derivation_residue_set_top⟩, Set.Subset.antisymm
    (fun x h => local_approximation_bound.subset_group_saturation _ _ ⟨h, mem_derivation_residue_set_top⟩) (h_loc_13500 _ _)⟩, fun W h => ?_, fun p h => (t0.2 p h).1,
    fun σ h p hp => (exists_independent_descent σ (exists_base_coordinates_of_galois_stable_line h hz) p hp).imp fun p' e => ⟨e.1, by rw [(t0.2 p' e.1.2.1).2.1, (t0.2 p hp).2.1, e.2]⟩, fun N => ?_⟩
  · obtain ⟨U, y, a, rfl⟩ := (t0.1 W).1 h
    refine ⟨(al D M _ _ _ M0 lie_word_functional_list B U y (lie_compatible_of_small_range a)).1, (ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ _ D.X (C.θ M)).2 SiegelGeometry.F.Alg_100 _ {x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y | D.complex_matrix_function_condition x}
      (fun x h => local_approximation_bound.subset_group_saturation _ _ h.1) (fun x h => ⟨B.model.ne x h.1.1, fun i j => algebraic_number_map_is_algebraic ((weighted_projectors_mul_inverse _ algebraic_numbers_countable_3).2.1 _
        (((polynomial_continuity_condition_holds_1 D).1.image fun z => C.θ M z j / C.θ M z i).mono ?_))⟩) fun f hf z => ?_⟩
    · rintro _ ⟨σ, s, rfl⟩
      obtain ⟨x', c, e⟩ := exists_independent_descent σ (s _ (mem_algebraic_numbers_iff_1.2 hζ)) x h.1.1
      exact ⟨x', ((polynomial_continuity_condition_holds_1 D).2.1 x' c.2.1).2 (e.trans (((polynomial_continuity_condition_holds_1 D).2.1 x h.1.1).1 h.2)),
        (ratio_eq_of_homogeneous_elimination_1 c.2.2 j i).trans (map_div₀ σ _ _).symm⟩
    · have c : ContinuousOn f (D.analytic_sequence_of_auxiliary_hypotheses U y) := by
        obtain ⟨_, P, -, -, rfl⟩ := hf
        exact (MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 fun i =>
          ((ho D).2.1 _ (B.integral_of_derivation_valuation_bounds i).1).1.mono fun x h => h.1)
      have z' : Set.EqOn f (fun _ => 0) (D.analytic_sequence_of_auxiliary_hypotheses U y) := Set.EqOn.of_subset_closure z c continuousOn_const (fun x h => h.1)
        fun x h => local_approximation_bound.chart_fiber_eq h.2 ▸ (polynomial_continuity_condition_holds_1 D).2.2 U x (((polynomial_matrix_data_5 D U y).1 a).1 x h)
      intro p hp
      have hX := h_loc_13500 U y hp
      obtain ⟨γ, g, x, b, e⟩ := hp
      exact (finite_family_element.mem_of_closed_of_elimination (D := D) ⟨{f}, Set.singleton_subset_iff.2 hf, rfl⟩ ⟨b.1, fun _ e => e ▸ z' b⟩ hX
        ((B.sep x b.1 p hX).2 ⟨γ, g, e⟩)).2 f rfl
  · obtain ⟨c, PP, c0, re⟩ := re D M M0
    refine ((PP.finite_toSet.biUnion fun P _ => fd D P c N c0).image fun U => mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U 0)).subset ?_
    rintro _ ⟨-, U, y, a, d, rfl⟩
    obtain ⟨γ, g, P, hP, r⟩ := re y a.1
    have u := (((lv D M).1 γ).1 g).1
    obtain ⟨n, e, -⟩ := local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action u (lie_compatible_of_small_range a)
    refine ⟨_, Set.mem_biUnion hP ⟨local_approximation_bound.matrix_condition_map u d, _, r, n⟩, ?_⟩
    rw [local_approximation_bound.chart_fiber_eq (x := arithmeticAction_1 γ y) (y := 0) (by rw [sub_zero]; exact local_approximation_bound.mem_residue_set_map a.2.2)] at e
    simp only [← e]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨δ, h, _, ⟨x, b, rfl⟩, rfl⟩
      exact ⟨δ * γ, mul_mem h g, x, b, (local_approximation_bound.matrix_mul_action_eq_comp_apply _ _ _).symm⟩
    · rintro _ ⟨δ, h, x, b, rfl⟩
      exact ⟨δ * γ⁻¹, mul_mem h (inv_mem g), _, ⟨x, b, rfl⟩, by rw [← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel_right]⟩
end finite_scale_index.fib_100.descends_to_subfield
