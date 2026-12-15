import P.PairingConditionOfAbsDetLe_M80810
import P.CardLeOfLocalFamilyGrowth_M82588

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.A
open Matrix Complex finite_scale_index finite_scale_index.L Filter Topology Metric PeriodDomainRepresentation Module
open SiegelGeometry (power_series_order_ideal WittCoordinateLift)
open SiegelGeometry.holds_for_admissible_forms (right_index_finset sym scalar_tower_polynomial_comparison matrix_analytic_on matrix_directional_derivative exists_integral_adjoint_separator ConvexAnalyticDomain residue_weighted_subobject complex_family_condition_1 is_matrix_lie_algebra directional_derivative_comp_1 directional_derivative_congr_2 directional_derivative_const card_le_of_local_family_growth)
open is_admissible_matrix.holds_for_admissible_forms (LieGeneratingWeights)

theorem matrix_condition_of_eq_one {d n : Type} [Fintype d] [DecidableEq n] {c : (d → ℂ) → Matrix n n ℂ} {a Δ D} (analytic_at_orbit_coordinates : ConvexAnalyticDomain a Δ D) (ana_103 : matrix_analytic_on ℂ c D)
    (one : ∀ u ∈ Δ, c (a u) = 1) {finite_index_system_data} (hu₂ : finite_index_system_data ∈ Δ) : LieGeneratingWeights c (a finite_index_system_data) := by
  rintro ψ hψ ⟨D', hD', P, hP0, hP1⟩ exists_det_difference_representation
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hψ.eventually_analyticAt.and hD')
  have global_bound_of_local_estimates := (analytic_at_orbit_coordinates.ana_103 finite_index_system_data hu₂).continuousAt.tendsto
  have h1 : ∀ᶠ u in 𝓝 finite_index_system_data, DifferentiableAt ℂ (fun u => ψ (a u)) u ∧ fderiv ℂ (fun u => ψ (a u)) u = 0 := by
    filter_upwards [analytic_at_orbit_coordinates.isOpen.mem_nhds hu₂, global_bound_of_local_estimates.eventually exists_det_difference_representation, global_bound_of_local_estimates.eventually hψ.eventually_analyticAt] with u hu hk h_integrable_36
    have hau := (analytic_at_orbit_coordinates.ana_103 u hu).differentiableAt
    refine ⟨h_integrable_36.differentiableAt.comp u hau, ?_⟩
    rw [fderiv_fun_comp u h_integrable_36.differentiableAt hau]
    ext1
    refine hk (fderiv ℂ a u 1) ?_
    rw [← directional_derivative_comp_1 (fun i j => (ana_103 i j _ (analytic_at_orbit_coordinates.maps hu)).differentiableAt) hau,
      directional_derivative_congr_2 (Filter.mem_of_superset (analytic_at_orbit_coordinates.isOpen.mem_nhds hu) one), directional_derivative_const]
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h3 : ∀ᶠ u in 𝓝 finite_index_system_data, ψ (a u) - ψ (a finite_index_system_data) = 0 := Filter.mem_of_superset (ball_mem_nhds _ hη) fun u hu =>
    sub_eq_zero.2 (isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (convex_ball _ _).isPreconnected
      (fun y hy => (h2 y hy).1.differentiableWithinAt) (fun y hy => (h2 y hy).2) hu (mem_ball_self hη))
  have h4 := (holds_after_finite_extension.exists_shifted_symplectic_action _).1 (ball (a finite_index_system_data) ε) (fun w => ψ w - ψ (a finite_index_system_data)) a finite_index_system_data isOpen_ball (convex_ball _ _).isPreconnected
    (fun w hw => (hb w hw).1.sub analyticAt_const)
    ⟨P.comp (Polynomial.X + Polynomial.C (MvPolynomial.C (ψ (a finite_index_system_data)))), Polynomial.comp_X_add_C_ne_zero_iff.2 hP0, fun w hw => by
      simpa [residue_weighted_subobject, Polynomial.map_comp, Polynomial.eval_comp] using hP1 w (hb w hw).2⟩
    (analytic_at_orbit_coordinates.ind finite_index_system_data hu₂) ((global_bound_of_local_estimates.eventually (ball_mem_nhds _ hε)).and h3)
  exact Filter.mem_of_superset (ball_mem_nhds _ hε) fun w hw => sub_eq_zero.1 (h4 w hw)

theorem exists_fraction_of_adjoin_eq {V V₁ V₂ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂]
    [Module ℂ V₂] (p : V →ₗ[ℂ] V₁) (i : V₂ →ₗ[ℂ] V) (h : Function.Injective i) (z : ∀ x, p (i x) = 0) (E : Submodule ℂ V) :
    finrank ℂ (E.map p) + finrank ℂ (E.comap i) ≤ finrank ℂ E := by
  rw [← (p.domRestrict E).finrank_range_add_finrank_ker, LinearMap.range_domRestrict]
  exact Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective (f := (i.submoduleComap E).codRestrict _ fun x => z x)
    fun x y e => Subtype.ext (h (congrArg (·.1.1) e))) _
section
variable {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
def block_diagonal_linear_map_1 : (Matrix p p ℂ × Matrix q q ℂ) →ₗ[ℂ] Matrix (p ⊕ q) (p ⊕ q) ℂ := ⟨⟨fun b => fromBlocks b.1 0 0 b.2,
  fun _ _ => by simp [fromBlocks_add]⟩, fun _ _ => by simp [fromBlocks_smul]⟩
end

variable {g r L M : ℕ} {B : PeriodDomainRepresentation g} {G : SignedConeAction B r L M}
theorem block_action_expansion (v : holds_after_finite_extension.invariant_forms_submodule G.exists_iterate_stable_prime_subset) (b₁ b₂) : holds_after_finite_extension.ev v (fromBlocks b₁ 0 0 b₂) = fromBlocks (fromBlocks 0 (SiegelGeometry.holds_for_admissible_forms.ev (sym (v ∘ .inl)) b₁) 0 0) 0 0
    ((1 - B.D.exi_101 B.D.y₀) * B.D.e2 (-(G.c.B *ᵥ v ∘ .inr)) * b₂ * (B.D.e2 (G.c.B *ᵥ v ∘ .inr) * B.D.exi_101 B.D.y₀)) := by
  change (1 - fromBlocks _ 0 0 _) * G.IsTerm.map _ * _ * G.LocalConjugateCompatibility.map _ * fromBlocks _ 0 0 _ = _
  rw [(G.hT v).1, (G.hT v).2, one_sub_block_diagonal, one_sub_block_diagonal, block_diagonal_mul_2, block_diagonal_mul_2, block_diagonal_mul_2, block_diagonal_mul_2, mul_assoc _ (B.D.e2 _) (B.D.exi_101 _), SiegelGeometry.holds_for_admissible_forms.ev,
    ← fromBlocks_toBlocks b₁]
  simp [fromBlocks_multiply, fromCols_mul_fromBlocks, fromCols_mul_fromRows]

theorem top (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (j : SiegelAnalyticHypotheses) (en : is_admissible_matrix.holds_for_admissible_forms.number_field_polynomial_height_condition_6) (exists_affine_fourth_power_repr : dyadic_bound_prod_subadditivity) {M' c₀} (Y : is_admissible_matrix.holds_for_admissible_forms.HomogeneousConePresentation g r M' L c₀) {m d1 d2 : Type} [Fintype m]
    [Fintype d1] [Fintype d2] {U : holds_after_finite_extension.siegel_uniformization_1 G.exists_iterate_stable_prime_subset (Fin Y.n ⊕ m)} {v₁} {C : holds_after_finite_extension.LocalSiegelChart U v₁} {α ρ} {β : ℂ → d1 ⊕ d2 → ℂ} (hP : holds_after_finite_extension.FermionicVacuumRelations C α ρ β)
    (hU : ∀ v ∈ U.Ω, v ∘ .inl ∈ Y.U.Ω ∧ U.x v ∘ .inl = Y.U.x (v ∘ .inl))
    (hG : ∀ v ∈ C.W, ∃ Z, C.G v = fromBlocks (Y.C.extended_automorphy_subgroup (v ∘ .inl)) 0 0 Z) : ∃ u ∈ ball 0 ρ, ∃ l, lie_subspace_compatible l (G.field_range_le_of_ratios_generate (α u)) ∧
      (∀ᶠ t in 𝓝 u, G.field_range_le_of_ratios_generate (α t) ∈ analytic_sequence_of_auxiliary_hypotheses l (G.field_range_le_of_ratios_generate (α u))) ∧ dyadic_quadratic_valuation_bound l (G.field_range_le_of_ratios_generate (α u)) + 1 ≤ Fintype.card d1 := by
  classical
  obtain ⟨R⟩ := holds_after_finite_extension.analytic_continuation_condition_holds_1 _ _ _ _ U _ C _ _ β hP
  obtain ⟨X⟩ := holds_after_finite_extension.analytic_continuity_condition_holds_2 _ _ _ _ U _ C _ _ β hP R
  obtain ⟨u, hu, S, Γ, 𝔥, E, -, local_orbit_comparison, cn, -, sec, h_arg_1719, lie, eventually_analytic_orbit_relation, hE, exi_115⟩ := holds_after_finite_extension.bounded_hypersurface_1 _ _ _ _ U _ C _ _ β hP X
  obtain ⟨can, det, one, -⟩ := holds_after_finite_extension.analytic_continuity_condition_holds_5 _ _ _ _ U _ C _ _ β X
  have wei_121 := X.analytic_at_orbit_coordinates.maps hu
  choose! Z int_109 using hG
  have off : ∀ i k, (∀ A A', fromBlocks A 0 0 A' i k = (0 : ℂ)) → ∀ w ∈ X.D, X.exists_congruent_lift_of_small_coordinates w i k = 0 := fun i k e =>
    (holds_after_finite_extension.exists_shifted_symplectic_action _).1 _ _ β u X.analytic_at_orbit_coordinates.is_open_1 X.analytic_at_orbit_coordinates.conv.isPreconnected (X.cyclic_subspace_estimate i k) ⟨X.Q.P (.inr (i, k)), fun z => X.Q.ne
      (zero_dvd_iff.1 (by simpa [z] using X.Q.lc (.inr (i, k)))), fun w hw => (X.exists_polynomial_relations_of_integral w hw).2 (.inr (i, k))⟩ (X.analytic_at_orbit_coordinates.ind u hu)
      (mem_of_superset (X.analytic_at_orbit_coordinates.isOpen.mem_nhds hu) fun t ht => ⟨X.analytic_at_orbit_coordinates.maps ht, by
        rw [(X.val t ht).2.2, int_109 _ (hP.mem (X.sub ht)), e]⟩)
  have gb : ∀ w ∈ X.D, X.exists_congruent_lift_of_small_coordinates w = fromBlocks (X.exists_congruent_lift_of_small_coordinates w).toBlocks₁₁ 0 0 (X.exists_congruent_lift_of_small_coordinates w).toBlocks₂₂ := fun w hw => by
    ext (i | i) (k | k)
    exacts [rfl, off _ _ (fun _ _ => rfl) w hw, off _ _ (fun _ _ => rfl) w hw, rfl]
  set c₁ := fun w => 1 * (X.exists_congruent_lift_of_small_coordinates w).toBlocks₁₁ * (Y.C.extended_automorphy_subgroup (X.s w ∘ .inl))⁻¹
  set c₂ := fun w => (X.exists_congruent_lift_of_small_coordinates w).toBlocks₂₂ * (Z (X.s w))⁻¹
  have valuation_det_le_of_span : ∀ w ∈ X.D, X.c w = fromBlocks (c₁ w) 0 0 (c₂ w) := fun w hw => by
    have m := (X.eventually_forall_mem_valuation_ring w hw).1
    rw [holds_after_finite_extension.AnalyticLocalSection.c, int_109 _ m, inverse_block_diagonal (int_109 _ m ▸ (det_smul _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (C.ne _ m).1))
      (C.ne _ m).2)), gb w hw, block_diagonal_mul_2, ← one_mul (toBlocks₁₁ _)]
  have permuted_coordinate_valuation_gap : ∀ w ∈ X.D, ∀ i, exists_integral_adjoint_separator X.c i w = block_diagonal_linear_map_1 (exists_integral_adjoint_separator c₁ i w, exists_integral_adjoint_separator c₂ i w) := fun w hw i => by
    rw [exists_integral_adjoint_separator, directional_derivative_congr_2 (mem_of_superset (X.analytic_at_orbit_coordinates.is_open_1.mem_nhds hw) valuation_det_le_of_span), directional_derivative_block_diagonal, valuation_det_le_of_span w hw, inverse_block_diagonal (valuation_det_le_of_span w hw ▸ det w hw), block_diagonal_mul_2]
    rfl
  obtain ⟨𝔨, rfl, mul_106⟩ : ∃ 𝔨, 𝔥 = Submodule.map block_diagonal_linear_map_1 𝔨 ∧ Submodule.span ℂ (Set.range fun i => exists_integral_adjoint_separator c₁ i (β u)) = 𝔨.map (.fst ℂ _ _) :=
    ⟨Submodule.span ℂ (Set.range fun i => (exists_integral_adjoint_separator c₁ i (β u), exists_integral_adjoint_separator c₂ i (β u))), by
      simp only [h_arg_1719, permuted_coordinate_valuation_gap _ wei_121, Submodule.map_span, ← Set.range_comp]; exact ⟨rfl, rfl⟩⟩
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ b, block_diagonal_linear_map_1 b ∈ 𝔨.map block_diagonal_linear_map_1 → b.1 ∈ 𝔨.map (.fst ℂ _ _) := fun b ⟨b', h1, h2⟩ => ⟨b', h1, (fromBlocks_inj.1 h2).1⟩
  obtain ⟨S₁, Γ₁, 𝔩, 𝔫, -, mon, h_arg_8753, md₁⟩ := en g r _ _ Y.U _ Y.C ⟨fun i => X.Q.P (Sum.map .inl (Prod.map .inl .inl) i), X.Q.h, X.Q.ne,
    fun _ => X.Q.lc _, fun _ => X.Q.sep _⟩ X.D (β u) (fun w => X.s w ∘ .inl) (fun w => (X.exists_congruent_lift_of_small_coordinates w).toBlocks₁₁) 1 Y.mu Y.full
    ⟨⟨X.analytic_at_orbit_coordinates.is_open_1, X.analytic_at_orbit_coordinates.conv, wei_121⟩, ⟨fun w hw => (analytic_at_precomposition _ _).comp (X.effective_nullstellensatz_int w hw), fun i k => X.cyclic_subspace_estimate _ _⟩, fun w hw =>
      ⟨⟨(X.exists_polynomial_relations_of_integral w hw).1, (hU _ (C.sub (X.eventually_forall_mem_valuation_ring w hw).1)).1, fun i => by
        have := (X.exists_polynomial_relations_of_integral w hw).2 (Sum.map .inl (Prod.map .inl .inl) i)
        rw [← (holds_after_finite_extension.finite_type_property_3 _ _ _ _ U _ C _ _ β hP X w hw).1] at this
        rw [← (hU _ (C.sub (X.eventually_forall_mem_valuation_ring w hw).1)).2]
        cases i <;> exact this⟩, left_ne_zero_of_mul ((det_fromBlocks_zero₂₁ _ _ _).symm.trans_ne (gb w hw ▸ (X.eventually_forall_mem_valuation_ring w hw).2.1))⟩, by
      rw [one_mul, (X.val u hu).2.2, int_109 _ (hP.mem (X.sub hu)), X.derivation_bound_of_polynomial_system u hu]; rfl⟩
    (matrix_condition_of_eq_one X.analytic_at_orbit_coordinates (fun i k => (can (.inl i) (.inl k)).congr X.analytic_at_orbit_coordinates.is_open_1 fun w hw => congrFun (congrFun (valuation_det_le_of_span w hw) (.inl i)) (.inl k))
      (fun t ht => (fromBlocks_inj.1 ((valuation_det_le_of_span _ (X.analytic_at_orbit_coordinates.maps ht)).symm.trans ((one t ht).trans fromBlocks_one.symm))).1) hu)
    (mul_106 ▸ by
      rintro _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩
      refine ad_mul_vec_eq_inclusion_mul_ad_mul_projection (b * b' - b' * b) ?_
      rw [map_sub, show block_diagonal_linear_map_1 (b * b') = block_diagonal_linear_map_1 b * block_diagonal_linear_map_1 b' from (block_diagonal_mul_2 _ _ _ _).symm,
        show block_diagonal_linear_map_1 (b' * b) = block_diagonal_linear_map_1 b' * block_diagonal_linear_map_1 b from (block_diagonal_mul_2 _ _ _ _).symm]
      exact lie _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩) fun w hw i => mul_106.ge (ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ (permuted_coordinate_valuation_gap w hw i ▸ (sec w hw).2 i))
  obtain ⟨V, v1, v2⟩ := signed_cone_action_compatibility a x j G local_orbit_comparison cn lie eventually_analytic_orbit_relation fun _ ⟨b, _, e⟩ => ⟨_, _, e.symm⟩
  have s1 : ∀ t ∈ X.Δ, (G.field_range_le_of_ratios_generate (α t)).1 ∈ (fun p => sym p.2.1) '' S₁ := fun t ht =>
    ⟨_, h_arg_8753 _ (X.analytic_at_orbit_coordinates.maps ht), congrArg (fun v => sym (v ∘ Sum.inl)) (X.derivation_bound_of_polynomial_system t ht)⟩
  obtain ⟨n1, power_growth_estimate_of_le_pow, -⟩ := mon.exists_spanning_field_generators _ (s1 u hu)
  obtain ⟨polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := v1 _ (sec _ wei_121).1
  simp only [X.derivation_bound_of_polynomial_system u hu] at polynomial_bound_by_sixth_power eight_mul_sq_le_add_three_cube md₁
  let ι : complex_coordinate_condition B.D.n ℚ →ₗ[ℚ] complex_coordinate_condition B.E.n ℚ := LinearMap.funLeft ℚ ℚ B.e.symm ∘ₗ (LinearEquiv.sumArrowLequivProdArrow _ _ ℚ ℚ).symm.toLinearMap ∘ₗ .inr _ _ _
  obtain ⟨p1, p2⟩ := exists_affine_fourth_power_repr g r B (𝔩, V) _ (V.comap ι) ⟨n1, polynomial_bound_by_sixth_power⟩ fun _ => Iff.rfl
  obtain ⟨k, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := (x.lie_normalizer_reduction_1 _ _ _).1 p1
  have mul_vec_mem := ((x.polynomial_continuity_2 _ _ _ p1).2.1 k transpose_mul_form_eq_form_mul.1 closed_pair_orbit_bound.ge).1
  refine ⟨u, X.sub hu, (𝔩, V), ⟨n1, polynomial_bound_by_sixth_power⟩, mem_of_superset (X.analytic_at_orbit_coordinates.isOpen.mem_nhds hu) fun t ht =>
    ⟨power_growth_estimate_of_le_pow (s1 t ht), X.derivation_bound_of_polynomial_system t ht ▸ eight_mul_sq_le_add_three_cube _ (sec _ (X.analytic_at_orbit_coordinates.maps ht)).1⟩, ?_⟩
  let π : holds_after_finite_extension.upper_half_plane_relation G.exists_iterate_stable_prime_subset ℂ →ₗ[ℂ] WittCoordinateLift (g + r) := ⟨⟨fun b => b.toBlocks₁₁.toBlocks₁₂, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have q0 := exists_fraction_of_adjoin_eq π (block_diagonal_linear_map_1 ∘ₗ .inr ℂ _ _) (fun _ _ e => (fromBlocks_inj.1 e).2.2.2) (fun _ => rfl) E
  have bracket_quadratic_form_le := md₁ (E.map π) fun _ h => (mul_106.le h).elim fun b hb => ⟨_, exi_115 _ ⟨b, hb.1, rfl⟩, hb.2 ▸ congrArg π (block_action_expansion _ b.1 b.2)⟩
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ := G.c.bij.1 _ (U.valuation_compatibility_holds_2 1 (one_mem _) _ (C.sub (hP.mem (X.sub hu)))).2
  obtain ⟨a1, -, -, -, -, -, a2⟩ := x.hc _ B.D.L _ B.D.mem
  obtain ⟨b, evr_100, blm_100⟩ := a1.surjOn mixed_anticommutator_eq_scaled_delta
  obtain ⟨def_100, par_102⟩ := (x.coe B.D _ (mem_connectedComponentIn B.D.mem)).2.2 b evr_100
  have auxiliary_height_bound := (G.c.bij.2 _ mixed_anticommutator_eq_scaled_delta).2.2
  rw [blm_100] at def_100 par_102
  rw [y2, def_100] at auxiliary_height_bound
  have definable_formula_exists_arrays := holds_after_finite_extension.rational_subspace_weight_condition.sandwiched_adjoint_mem B.D k (G.field_range_le_of_ratios_generate (α u)).2 _ _ (E.comap (block_diagonal_linear_map_1 ∘ₗ .inr ℂ _ _)) (fun z hz => by
    have := exi_115 _ (v2 k ((x.lie_normalizer_reduction_1 _ _ _).2 transpose_mul_form_eq_form_mul).2.1 projection_eq_of_bracket_eq_zero z hz)
    rwa [block_action_expansion, SiegelGeometry.holds_for_admissible_forms.ev, Matrix.mul_zero, Matrix.zero_mul, fromBlocks_zero] at this) fun z hz h0 =>
      holds_after_finite_extension.rational_subspace_weight_condition.hypersurface_adjoint_relation B.D (auxiliary_height_bound ▸ (a2 b evr_100).1.2) (auxiliary_height_bound ▸ par_102) (holds_after_finite_extension.NaturalScalarFamilyCondition.e_neg_mul_of_eigenvector B.D.mem (by
        rw [← G.c.op.2.2.2.2, ← mulVec_mulVec]; exact holds_after_finite_extension.NaturalScalarFamilyCondition.complex_structure_negative_projection B.D.mem _)) hz ((mul_assoc _ _ _).trans h0)
  exact (Nat.succ_le_succ (p2.trans ((add_le_add bracket_quadratic_form_le (mul_vec_mem.trans definable_formula_exists_arrays)).trans q0))).trans hE

theorem algebraic_polynomial_of_embedding_bounds (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (j : SiegelAnalyticHypotheses) (atlas : is_admissible_matrix.holds_for_admissible_forms.analytic_derivative_condition_12) (en : is_admissible_matrix.holds_for_admissible_forms.number_field_polynomial_height_condition_6) (l1 : analytic_regularity_hypothesis_3) (exi_119 : relation_witness_polynomial_condition) (exists_affine_fourth_power_repr : dyadic_bound_prod_subadditivity) (finite_index_of_siegel_hypotheses : block_diagonal_representation_extension) : indexed_infinite_place_condition_1 := by
  classical
  intro g
  obtain ⟨M₀, first_period_eq, norm_kronecker_eq_mul⟩ := atlas g
  refine ⟨M₀, first_period_eq, fun M hM hd h3 r B κ _ θ 𝒯 hB z c₀ ⟨⟨h_arg_13952, m₁⟩, h_arg_724, m₂, t₁, ht₁, ne⟩ h0 => ?_⟩
  obtain ⟨L, -, -, 𝒞, -, local_orbit_comparison⟩ := norm_kronecker_eq_mul M hM hd r c₀.1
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

theorem analytic_continuity_of_lie_and_siegel (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (j : SiegelAnalyticHypotheses) : admissible_forms_of_analytic_hypotheses := fun atlas en _ _ _ _ l1 exi_119 exists_affine_fourth_power_repr finite_index_of_siegel_hypotheses _ => algebraic_polynomial_of_embedding_bounds a x j atlas en l1 exi_119 exists_affine_fourth_power_repr finite_index_of_siegel_hypotheses
end ArithmeticMatrix.A
