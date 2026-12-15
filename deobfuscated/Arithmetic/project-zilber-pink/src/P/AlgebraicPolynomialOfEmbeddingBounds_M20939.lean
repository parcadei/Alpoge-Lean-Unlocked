import P.ArithmeticCompatibility_M13139
import P.ExistsFractionOfAdjoinEq_M78560
import P.DifferentialBoundAtInfinitePlaces_M04547

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticMatrix.A
open Matrix Complex finite_scale_index finite_scale_index.L Filter Topology Metric PeriodDomainRepresentation Module
open SiegelGeometry (power_series_order_ideal WittCoordinateLift)
open SiegelGeometry.holds_for_admissible_forms (right_index_finset sym scalar_tower_polynomial_comparison matrix_analytic_on matrix_directional_derivative exists_integral_adjoint_separator ConvexAnalyticDomain residue_weighted_subobject complex_family_condition_1 is_matrix_lie_algebra directional_derivative_comp_1 directional_derivative_congr_2 directional_derivative_const card_le_of_local_family_growth)
open is_admissible_matrix.holds_for_admissible_forms (LieGeneratingWeights)
variable {g r L M : ℕ} {B : PeriodDomainRepresentation g} {G : SignedConeAction B r L M}
theorem _root_.AlgebraicPolynomials.algebraic_polynomial_of_embedding_bounds {infinite_place_bounds_1 : ℕ} (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (j : SiegelAnalyticHypotheses) (atlas : is_admissible_matrix.holds_for_admissible_forms.analytic_place_condition infinite_place_bounds_1) (en : is_admissible_matrix.holds_for_admissible_forms.number_field_polynomial_height_condition_6) (l1 : analytic_regularity_hypothesis_3) (exi_119 : relation_witness_polynomial_condition) (exists_affine_fourth_power_repr : dyadic_bound_prod_subadditivity) (finite_index_of_siegel_hypotheses : block_diagonal_representation_extension) : AlgebraicPolynomials.indexed_infinite_place_condition_1 infinite_place_bounds_1 := by
  classical
  intro g
  refine fun M ⟨hM, hd⟩ h3 r B κ _ θ 𝒯 hB z c₀ ⟨⟨h_arg_13952, m₁⟩, h_arg_724, m₂, t₁, ht₁, ne⟩ h0 => ?_
  obtain ⟨L, -, -, 𝒞, -, local_orbit_comparison⟩ := atlas g M ⟨hM, hd⟩ r c₀.1
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have auxiliary_polynomial_substitution_1 : ∀ t ∈ ball (0 : ℂ) 1, sym (scalar_tower_polynomial_comparison (z t).1) = (z t).1 := fun t ht => SiegelGeometry.holds_for_admissible_forms.sym_of_symmetric (m₁ t ht).1
  obtain ⟨Y, -, hY⟩ := local_orbit_comparison (scalar_tower_polynomial_comparison (z 0).1) ((congrArg (· ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r) (auxiliary_polynomial_substitution_1 0 hz)).mpr (m₁ 0 hz))
    ((auxiliary_polynomial_substitution_1 0 hz).symm ▸ left_ne_zero_of_mul (h0 0 hz))
  obtain ⟨G, U, v₁, C, e₁, -, -, -, hU, f₂, f₁, hG⟩ := finite_index_of_siegel_hypotheses g r L M M B _ Y κ θ 𝒯 c₀.2 hM h3 hB _ ⟨m₁ 0 hz, m₂ 0 hz⟩ hY
    (right_ne_zero_of_mul (h0 0 hz))
  have exists_uniform_bound_of_bounded_displacement := fun t ht => G.c.bij.2 _ (m₂ t ht)
  let α : ℂ → holds_after_finite_extension.invariant_forms_submodule G.exists_iterate_stable_prime_subset := fun t => Sum.elim (scalar_tower_polynomial_comparison (z t).1) (G.c.cd (z t).2)
  have pa : ∀ t ∈ ball (0 : ℂ) 1, G.field_range_le_of_ratios_generate (α t) = z t := fun t ht => Prod.ext (auxiliary_polynomial_substitution_1 t ht) (exists_uniform_bound_of_bounded_displacement t ht).2.1
  obtain rfl : v₁ = α 0 := (Sum.elim_comp_inl_inr v₁).symm.trans (congrArg₂ Sum.elim
    ((SiegelGeometry.holds_for_admissible_forms.comparison_sym _).symm.trans (congrArg (scalar_tower_polynomial_comparison ·.1) e₁))
    ((G.c.bij.1 _ (U.valuation_compatibility_holds_2 1 (one_mem _) _ (C.sub C.mem)).2).2.symm.trans (congrArg (G.c.cd ·.2) e₁)))
  obtain ⟨A, hA⟩ := G.c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 G.c.op.2.2.2.1)
  have lin : ∀ p, ∃ P : MvPolynomial _ ℂ, ∀ t ∈ ball (0 : ℂ) 1, α t p = MvPolynomial.eval (smooth_transition_chain_rule (z t)) P := by
    rintro (p | p)
    · exact ⟨.X (.inl p.1), fun t _ => (MvPolynomial.eval_X (f := smooth_transition_chain_rule (z t)) (Sum.inl p.1)).symm⟩
    · refine ⟨∑ i, .C (LinearMap.toMatrix' A p i) * .X (.inr i), fun t ht => (congrFun (LinearMap.congr_fun hA _) p).symm.trans ?_⟩
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, smooth_transition_chain_rule, Sum.elim_inr, ← (exists_uniform_bound_of_bounded_displacement t ht).2.2]
      exact congrFun (LinearMap.toMatrix'_mulVec A _).symm p
  have integral_of_derivation_valuation_bounds : SiegelGeometry.DifferentiablePointGerm fun t => smooth_transition_chain_rule (z t) := fun p => p.rec h_arg_13952 h_arg_724
  have ana_103 := fun p => (integral_of_derivation_valuation_bounds p).analyticOnNhd isOpen_ball
  have han : AnalyticOnNhd ℂ α (ball 0 1) := fun t ht => analyticAt_pi_iff.2 fun p => (lin p).elim fun P e =>
    AnalyticOnNhd.congr isOpen_ball (fun t ht => AnalyticAt.aeval_mvPolynomial (ana_103 · t ht) P) (fun t ht => (e t ht).symm) t ht
  obtain ⟨s, t, ρ, β, hP, ind⟩ := holds_after_finite_extension.analytic_continuity_condition_holds_4 _ _ U α C (han 0 hz) fun h => ne ((pa _ ht₁).symm.trans ((congrArg G.field_range_le_of_ratios_generate
    (han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h ht₁)).trans e₁))
  have exists_subst_hom_preserving_constant : ball (0 : ℂ) (min ρ 1) ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  have p0 := lt_min hP.pos one_pos
  obtain ⟨u, hu, l, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := top a x j en exists_affine_fourth_power_repr Y (ρ := min ρ 1) ⟨p0, hP.analytic_on_ball.mono exists_subst_hom_preserving_constant, hP.mem.mono_left exists_subst_hom_preserving_constant, hP.analytic_comp_along_curve.mono exists_subst_hom_preserving_constant, fun Q h =>
    (holds_after_finite_extension.exists_shifted_symplectic_action _).2 _ β (convex_ball _ _).isPreconnected hP.analytic_comp_along_curve hP.ind 0 (mem_ball_self hP.pos) Q
      (mem_of_superset (ball_mem_nhds 0 p0) h), hP.ne, fun p => (hP.coordinate_relation_on_ball p).imp fun _ x => ⟨x.1, fun w h => x.2 w (exists_subst_hom_preserving_constant h)⟩,
    fun p => (hP.exists_polynomial_relation_of_etale p).imp fun _ x => ⟨x.1, fun w h => x.2 w (exists_subst_hom_preserving_constant h)⟩,
    fun i j => (hP.matrix_entry_relation_on_ball i j).imp fun _ x => ⟨x.1, fun w h => x.2 w (exists_subst_hom_preserving_constant h)⟩⟩ (fun v h => ⟨(hU v h).1, (hU v h).2.1⟩) hG
  replace hu := ball_subset_ball (min_le_right _ _) hu
  let ev : (Unit → ℂ) →L[ℂ] ℂ := .proj ()
  obtain ⟨_, rfl, eight_mul_sq_le_add_three_cube⟩ := exi_119 g r B Unit (ev ⁻¹' ball 0 1) (fun w => z (ev w)) {analytic_sequence_of_auxiliary_hypotheses l (G.field_range_le_of_ratios_generate (α u))} (isOpen_ball.preimage ev.continuous)
    (((convex_ball _ _).linear_preimage (ev.restrictScalars ℝ).toLinearMap).isConnected ⟨0, hz⟩)
    (fun w hw => (AnalyticAt.pi (ana_103 · _ hw)).comp (ev.analyticAt w)) (Set.image_subset_iff.2 fun w hw => ⟨m₁ _ hw, m₂ _ hw⟩)
    (Set.countable_singleton _) (fun _ e => ⟨l, _, n1, e⟩) ⟨fun _ => u, hu, ((ev.continuous.tendsto fun _ => u).eventually
      (power_growth_estimate_of_le_pow.and (isOpen_ball.mem_nhds hu))).mono fun t ht => ⟨_, rfl, pa _ ht.2 ▸ ht.1⟩⟩
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, -⟩ := (((l1 g r B).2 l _).2 n1).2.2.1 (z 0) (eight_mul_sq_le_add_three_cube ⟨0, hz, rfl⟩)
  refine ⟨l, shifted_commutator_sandwich_eq_zero, fun t ht => mul_106.ge (eight_mul_sq_le_add_three_cube ⟨fun _ => t, ht, rfl⟩), fun a' b ha hb => ?_⟩
  have : ∀ p, ∃ k, ∀ v ∈ U.Ω, U.x v (C.f p) = SiegelGeometry.F.exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) c₀ (G.field_range_le_of_ratios_generate v) k := by
    rintro (p | p)
    · obtain ⟨k, e⟩ := Y.cf p
      refine ⟨(k, c₀.2), fun v h => ?_⟩
      rw [f₁, e]
      exact (congrFun (hU v h).2.1 _).trans (((Y.rat _ (hU v h).1).2 k).trans (mul_div_mul_right _ _ (hU v h).2.2.1).symm)
    · obtain ⟨k, e⟩ := f₂ p
      refine ⟨(c₀.1, k), fun v h => ?_⟩
      rw [e]
      exact ((hU v h).2.2.2 k).trans (mul_div_mul_left _ _ (Y.rat _ (hU v h).1).1).symm
  choose f hf using this
  have bounded_decomposition_of_component_bounds : complex_family_condition_1 0 fun u (i : s) => Sum.elim (α u) (fun p => SiegelGeometry.F.exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) c₀ (z u) (f p)) i.1 := fun P hP' => by
    refine ind P ?_
    filter_upwards [hP', ball_mem_nhds _ hP.pos, ball_mem_nhds (0 : ℂ) one_pos] with u h1 h2 h3
    simpa only [hf _ _ (C.sub (hP.mem h2)), pa u h3] using h1
  have h1 := card_le_of_local_family_growth s _ bounded_decomposition_of_component_bounds (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _
    ((a.G.f.siegel_polynomial_condition_4 _ _ a' _ α integral_of_derivation_valuation_bounds (fun p t ht => (analyticAt_pi_iff.1 (han t ht) p).differentiableAt.differentiableWithinAt) ha).2
      fun p => (lin p).elim fun P e => ⟨Polynomial.X - Polynomial.C P, ⟨0, hz, ((Polynomial.monic_X_sub_C _).map _).ne_zero⟩,
        fun t ht => by simp [e t ht]⟩) (by
    rintro (p | p) hp
    · exact ⟨p, fun u _ => rfl⟩
    · simp at hp)
  have h2 := card_le_of_local_family_growth s _ bounded_decomposition_of_component_bounds (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u _ => rfl⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  rw [Fintype.card_coe] at polynomial_bound_by_sixth_power
  omega
end ArithmeticMatrix.A
end
