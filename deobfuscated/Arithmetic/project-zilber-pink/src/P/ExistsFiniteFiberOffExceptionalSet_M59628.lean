import P.PowMulMemOfSpanMulLe_M19495

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.J
open finite_scale_index ArithmeticMatrix.L PeriodDomainRepresentation SiegelGeometry.F Matrix Metric MvPolynomial
open SiegelGeometry (HomogeneousEliminationData complex_family_growth)
open is_admissible_matrix (bounded_doubled_coordinates laurent_series_compatible ThresholdIndexedPath.mono ThresholdIndexedPath.eve_100 homogeneous_ideal_vanishes_smul)
open is_admissible_matrix.N (closed_subset mem_of_closed_of_elimination polarization_symm monomial_formula_reindex)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} {κ κ' S : Type} (a : EmbeddingWeightHypotheses) (x₀ : LieHeightHypotheses) (height_bound_of_valuation_bounds : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3) (h3 : 3 ∣ M)
include a x₀ height_bound_of_valuation_bounds l1 h3

theorem exi_113 (exists_square_decomposition_of_quartic : analytic_hypothesis_2) (exi_119 : relation_witness_polynomial_condition) (auxiliary_polynomial_substitution_1 : is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting 𝔲) {l : B.L r} {z : B.P r} (n : lie_subspace_compatible l z) (s : analytic_sequence_of_auxiliary_hypotheses l z ⊆ map_aeval_eq_zero_of_ker_le M 𝔲 z) :
    analytic_sequence_of_auxiliary_hypotheses l z ⊆ analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 z) z := by
  obtain ⟨⟨Ω, Φ, c1, c2, curve_point_vanishing_of_fiber_hypotheses, -, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds, -⟩, -⟩ := exists_square_decomposition_of_quartic g r B l z n
  obtain ⟨n1, power_growth_estimate_of_le_pow, -⟩ := ((l1 g r B).2 _ _).2 n
  have := finite_polynomial_value_bound (B := B) (r := r)
  have t := fun (γ : SiegelGeometry.GermExpressionBound (g + r) × matrix_transformation_group B.D.n) (h : laurent_series_compatible γ.1 ∧ γ.2 ∈ B.D.norm_kronecker_eq_mul 3) => congruence_preserves_membership height_bound_of_valuation_bounds l1 auxiliary_polynomial_substitution_1 h.1 h.2 (power_growth_estimate_of_le_pow n1)
  obtain ⟨_, ⟨γ, u, rfl⟩, v⟩ := exi_119 g r B _ Ω Φ ((fun γ : SiegelGeometry.GermExpressionBound (g + r) × matrix_transformation_group B.D.n => aeval_preserves_congruence γ.1 γ.2 '' analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 z) z) ''
    {γ | laurent_series_compatible γ.1 ∧ γ.2 ∈ B.D.norm_kronecker_eq_mul 3}) c1 (c2.isConnected ⟨0, curve_point_vanishing_of_fiber_hypotheses⟩) curve_point_bound_of_auxiliary_bounds (integer_ring_criterion_of_saturation.le.trans power_growth_estimate_of_le_pow) ((Set.to_countable _).image _)
    (Set.forall_mem_image.2 fun γ u => ⟨_, _, (((l1 g r B).2 _ _).1 ((l1 g r B).1 𝔲 auxiliary_polynomial_substitution_1 _ (t γ u).1).1).1, (t γ u).2.1⟩)
    ⟨0, curve_point_vanishing_of_fiber_hypotheses, Filter.eventually_of_mem (c1.mem_nhds curve_point_vanishing_of_fiber_hypotheses) fun w m => let ⟨γ, u, δ, v, p, o, e⟩ := s (integer_ring_criterion_of_saturation.le ⟨w, m, rfl⟩)
      ⟨_, ⟨(γ, δ), ⟨is_admissible_matrix.germ_computable_of_mem a.l u, generated_le_of_subset x₀.lv _ h3 v⟩, rfl⟩, p, o, e.symm⟩⟩
  replace v := (integer_ring_criterion_of_saturation.ge.trans v).trans (t γ u).2.1.le
  exact v.trans (sta_101 a l1 auxiliary_polynomial_substitution_1 (t γ u).1 (v n1) (t γ u).2.2.le).le

theorem top [Fintype κ] {c₀ 𝒯} (hg : is_admissible_matrix.Num_100 g M c₀ 𝒯) (D : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲) {θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ} (n0 : ∀ y ∈ B.D.X, θ y ≠ 0)
    (M0 : 0 < M) {Θ : B.P r → κ' → ℂ} (local_congruence_of_intertwining : ∀ x ∈ B.X r, ∀ z ∈ B.X r, HomogeneousEliminationData (Θ x) (Θ z) ↔ z ∈ mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲, ⊥) x))
    (derivative_transformed_section : ∀ p ∈ B.X r, dim (B.X r) (exists_valuation_comparison_family Θ) (map_aeval_eq_zero_of_ker_le M 𝔲 p) + Module.finrank ℚ 𝔲 = dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 p) p)
    (cl : ∀ W, Closed_1 (B.X r) (exists_valuation_comparison_family Θ) W → Closed_1 (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) W)
    (co : ∀ γ, laurent_series_compatible γ → ∀ δ ∈ B.D.norm_kronecker_eq_mul 3, SubspaceCorrespondence (B.X r) (exists_valuation_comparison_family Θ) fun x z => x ∈ B.X r ∧ z = aeval_preserves_congruence γ δ x)
    (ju : ∀ V (Z : is_admissible_matrix.FilteredRationalSection g r M 𝔲) (x : ℂ → B.P r), Closed_1 (B.X r) (exists_valuation_comparison_family Θ) V → PowerSeriesIntegralModel x → (x 0).1 ∈ Z.Pol_101 →
      (∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ (x t).1 ∈ Z.Z) → (∀ l, lie_subspace_compatible l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ analytic_sequence_of_auxiliary_hypotheses l (x 0)) →
        complex_family_growth (1 + dyadic_quadratic_valuation_bound (l ⊓ witt_lie_lift 𝔲 (x 0)) (x 0)) fun t => smooth_transition_chain_rule (x t)) → theta_locus_at (B.X r) Θ (map_aeval_eq_zero_of_ker_le M 𝔲) V (x 0))
    {PP c} (red : ∀ z ∈ B.X r, ∃ γ, laurent_series_compatible γ ∧ ∃ δ ∈ B.D.norm_kronecker_eq_mul 3, ReductionCompatible PP c (aeval_preserves_congruence γ δ z)) {Q : S → ℕ → B.P r → Prop}
    (hC : CartierOperator (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) 𝔲 PP c Q) (e : ℕ) {V} (hV : Closed_1 (B.X r) (exists_valuation_comparison_family Θ) V) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ s (k N : ℕ) (Y : ℝ) (F : Finset (B.P r)), 1 ≤ Y → N ≤ Y → (∀ p ∈ F, p ∈ V ∧ dim (B.X r) (exists_valuation_comparison_family Θ) (map_aeval_eq_zero_of_ker_le M 𝔲 p) = k ∧
      ∀ z ∈ analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲, ⊥) p, ∀ γ, laurent_series_compatible γ → ∀ δ ∈ B.D.norm_kronecker_eq_mul 3, Q s ((N + 2) ^ (e + 1)) (aeval_preserves_congruence γ δ z)) →
      (∀ p ∈ F, ∀ q ∈ F, HomogeneousEliminationData (Θ p) (Θ q) → p = q) → C * Y ^ ε < F.card → ∃ p ∈ F, theta_locus_at (B.X r) Θ (map_aeval_eq_zero_of_ker_le M 𝔲) V p := by
  classical
  have combine_algebra_blocks := a.b.adm_100 g r M c₀ 𝒯 hg
  have tr : ∀ γ, laurent_series_compatible γ → ∀ δ ∈ B.D.norm_kronecker_eq_mul 3, ∀ W, Closed_1 (B.X r) (exists_valuation_comparison_family Θ) W → Closed_1 (B.X r) (exists_valuation_comparison_family Θ) (aeval_preserves_congruence γ δ '' W) ∧
      (matrix_domain_condition (B.X r) (exists_valuation_comparison_family Θ) W → matrix_domain_condition (B.X r) (exists_valuation_comparison_family Θ) (aeval_preserves_congruence γ δ '' W)) ∧
        dim (B.X r) (exists_valuation_comparison_family Θ) (aeval_preserves_congruence γ δ '' W) = dim (B.X r) (exists_valuation_comparison_family Θ) W := fun γ i δ d W hW => by
    obtain ⟨a1, -, -, a2, a3⟩ := (a.G.f.finite_count_bound_1 _ _ _ _ (co γ i δ d)).2 W hW
    rw [show prime_degree_bounds_map_cast_int_matrix (fun x z => x ∈ B.X r ∧ z = aeval_preserves_congruence γ δ x) W = aeval_preserves_congruence γ δ '' W from Set.ext fun T' => exists_congr
      fun T => and_congr_right fun h => (and_iff_right (closed_subset hW h)).trans eq_comm] at a1 a2 a3
    exact ⟨a1, a2, congrArg sSup a3⟩
  have mm := fun γ i δ d x h => congruence_preserves_membership (γ := γ) (δ := δ) (x := x) (B := B) height_bound_of_valuation_bounds l1 D.symm i d h
  obtain ⟨Γ, hΓ⟩ := combine_algebra_blocks.fin
  obtain ⟨T, t1, t2⟩ := exists_theta_addition_numerator (generated_le_of_subset x₀.lv B.D (one_dvd 3)) ((x₀.idx B.D).1 M M0).2
  obtain ⟨⟨𝒮, s0, s1⟩, s2⟩ := a.b.matrix_admissibility g r M c₀ 𝒯 hg 𝔲 D
  let J := {i : (SiegelGeometry.GermExpressionBound (g + r) × matrix_transformation_group B.D.n) × is_admissible_matrix.FilteredRationalSection g r M 𝔲 | i ∈ ((Γ : Set _) ×ˢ T) ×ˢ 𝒮 ∧ laurent_series_compatible i.1.1 ∧ i.1.2 ∈ B.D.norm_kronecker_eq_mul 3}
  have : Fintype J := (((Γ.finite_toSet.prod t1).prod s0).subset fun _ h => h.1).fintype
  choose Z int_109 using fun i : J => is_admissible_matrix.N.exists_filtered_rational_section a.G a.l combine_algebra_blocks i.1.2 i.2.2.1
  choose f f1 f2 using fun i : J => is_admissible_matrix.N.exists_finite_homogeneous_equations (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) {z ∈ aeval_preserves_congruence i.1.1.1 i.1.1.2 '' V | z.1 ∈ (Z i).Z}
  choose C hC using fun i : J => hC (f i) (ε / (e + 1 : ℕ)) (fun P m => (f1 i P m).1) (by positivity)
  refine ⟨|∑ i, C i| * 3 ^ ε, fun s k N Y F AnalyticPolynomials_1 h_loc_9198 h1 h2 h4 => ?_⟩
  obtain ⟨i, F', u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := is_admissible_matrix.N.exists_fiber_sum_ge_div (y := (((N + 2) ^ (e + 1) : ℕ) : ℝ) ^ (ε / (e + 1 : ℕ))) C (fun i p => ∃ q ∈ B.X r,
      HomogeneousEliminationData (Θ p) (Θ q) ∧ dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 q) q = dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 p) p ∧ (aeval_preserves_congruence i.1.1.1 i.1.1.2 q).1 ∈ (Z i).Pol_101 ∩ (Z i).Z ∧
        ReductionCompatible PP c (aeval_preserves_congruence i.1.1.1 i.1.1.2 q) ∧ Q s ((N + 2) ^ (e + 1)) (aeval_preserves_congruence i.1.1.1 i.1.1.2 q)) (fun p hp => by
    obtain ⟨a1, -, a3⟩ := h1 p hp
    have m := closed_subset hV a1
    obtain ⟨W, evr_100, blm_100⟩ := s1 _ m.1
    obtain ⟨def_100, -, -, _, -, par_102⟩ := s2 W _ blm_100
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ : ∃ z ∈ analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲, ⊥) p, z.1 ∈ W.Z := ⟨(_, p.2), ⟨(((a.l.module_condition_1 g r).2.2 _ m.1).2.2.2.2.2 𝔲 D.symm).2.2.2.ge
      ⟨_, (par_102.self_of_nhdsWithin m.1).1, rfl⟩, Set.mem_of_eq_of_mem (congrArg (fun τ => fib_100.thi_100 B.e (B.π τ) p.2)
        (by ext i j; simp [is_admissible_matrix.local_component_lifting, is_admissible_matrix.idempotent_glue_mul])) (local_approximation_bound.mem_analytic_sequence_of_transform (image_mem_iff_of_transform m))⟩, (par_102.self_of_nhdsWithin m.1).2⟩
    obtain ⟨unit_equation_ratio_height_le, -, four_tuple_coordinates⟩ := galois_compatibility_prime_tower a l1 D.symm m map_zeta_ratio_inv_action
    obtain ⟨γ, g1, δ, g2, lift_compatibility_of_intertwining⟩ := red z unit_equation_ratio_height_le
    obtain ⟨⟨γ', level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups⟩, δ', continuous_polynomial_of_lie_reduction, matrix_bound_of_auxiliary_estimates, local_valuation_bound_holds_2⟩ := And.intro (hΓ γ g1).2 (t2 δ g2)
    obtain ⟨bracket_quadratic_form_le, -, definable_formula_exists_arrays⟩ := mm _ (is_admissible_matrix.germ_computable_of_mem a.l determinant_bounds_of_local_subgroups) _ (generated_le_of_subset x₀.lv _ h3 local_valuation_bound_holds_2) z unit_equation_ratio_height_le
    have eva_104 := int_109 ⟨((γ', δ'), W), ⟨⟨level_subgroup_of_matrix_and_polynomial, continuous_polynomial_of_lie_reduction⟩, evr_100⟩, polynomial_bound_of_joint_filtration, matrix_bound_of_auxiliary_estimates⟩ _ determinant_bounds_of_local_subgroups _ ⟨def_100 map_zeta_ratio_inv_action.1, determinant_product_equations_of_fintype⟩
    refine ⟨⟨((γ', δ'), W), ⟨⟨level_subgroup_of_matrix_and_polynomial, continuous_polynomial_of_lie_reduction⟩, evr_100⟩, polynomial_bound_of_joint_filtration, matrix_bound_of_auxiliary_estimates⟩, _, bracket_quadratic_form_le, (local_congruence_of_intertwining p m _ bracket_quadratic_form_le).2 ⟨_, determinant_bounds_of_local_subgroups, _, local_valuation_bound_holds_2, z, map_zeta_ratio_inv_action, rfl⟩, definable_formula_exists_arrays.trans four_tuple_coordinates, ?_⟩
    rw [← paired_matrix_action_mul a (is_admissible_matrix.germ_computable_of_mem a.l determinant_bounds_of_local_subgroups) polynomial_bound_of_joint_filtration _ _ unit_equation_ratio_height_le]
    refine ⟨eva_104, ?_⟩
    rw [mul_inv_cancel_left, mul_inv_cancel_left]
    exact ⟨lift_compatibility_of_intertwining, a3 z map_zeta_ratio_inv_action γ g1 δ g2⟩) (lt_of_le_of_lt (by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_div_cancel₀ _ (by positivity), mul_assoc,
        ← Real.mul_rpow (by positivity) (by linarith)]
      exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hε.le) (by positivity)
        (abs_nonneg _)) h4)
  choose! q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 definable_exists_finite_coefficient_data normal_level_polynomial_bound definable_determinant_product_equations using mem_subfield_of_algebraic_sequence
  obtain ⟨ist_101, ite_101⟩ := i.2.2
  have complex_coordinate_components := fun p m => h1 p (u1 m)
  obtain ⟨x, v1, v2, v3, le_mul_pow_succ_of_div_le⟩ := hC i s (k + Module.finrank ℚ 𝔲) _ (F'.image fun p => aeval_preserves_congruence i.1.1.1 i.1.1.2 (q p)) (Nat.one_le_pow _ _ (by omega))
    (Finset.forall_mem_image.2 fun p m => ⟨normal_level_polynomial_bound p m, fun P o => (f1 i P o).2 _ ⟨⟨_, mem_of_closed_of_elimination hV (complex_coordinate_components p m).1 (bracket_quadratic_form_le p m) (definable_formula_exists_arrays p m), rfl⟩, (definable_exists_finite_coefficient_data p m).2⟩,
      by rw [(mm _ ist_101 _ ite_101 _ (bracket_quadratic_form_le p m)).2.2, eva_104 p m, ← derivative_transformed_section p (closed_subset hV (complex_coordinate_components p m).1), (complex_coordinate_components p m).2.1], definable_determinant_product_equations p m⟩) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (u1 hp) p' (u1 hp') (by
        obtain ⟨b, exi_122, evr_100⟩ := definable_formula_exists_arrays p hp
        obtain ⟨b', blm_100, def_100⟩ := polarization_symm (definable_formula_exists_arrays p' hp')
        rw [← exists_monomial_phase_transform a ist_101 i.1.1.2 (bracket_quadratic_form_le p' hp'), ← show _ = aeval_preserves_congruence _ _ (q p') from e, exists_monomial_phase_transform a ist_101 _ (bracket_quadratic_form_le p hp), evr_100, smul_smul] at def_100
        exact ⟨_, mul_ne_zero blm_100 exi_122, def_100⟩)])
  obtain ⟨p, m, e0⟩ := Finset.mem_image.1 v2
  have c1 := (tr _ ist_101 _ ite_101 V hV).1
  obtain ⟨W, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient, h_le_6298⟩ := ju _ (Z i) x c1 v1 (e0 ▸ (definable_exists_finite_coefficient_data p m).1) (fun t o => by
    have k := f2 i _ (v3 t o)
    have y := modular_coordinate_mem v1 t o
    obtain ⟨𝓕, mixed_anticommutator_eq_scaled_delta, y2⟩ := cl _ c1
    obtain ⟨j, h_le_4472⟩ := Function.ne_iff.1 (n0 _ y.2)
    refine ⟨y2.ge ⟨y, fun f hf => ?_⟩, y.1, funext fun n => ?_⟩
    · obtain ⟨n, P, distinguished_value_2, -, rfl⟩ := mixed_anticommutator_eq_scaled_delta hf
      exact k P n distinguished_value_2 fun T hT => (y2.le hT.1).2 _ hf
    have distinguished_value_2 := (isHomogeneous_monomial (1 : ℂ) ((Z i).deg n)).sub (isHomogeneous_monomial 1 rfl)
    have h_loc_9460 : ∀ z : B.P r, exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ z ∘ (·, j) = θ z.2 j • is_admissible_matrix.co M z.1 := fun z => funext fun _ => mul_comm _ _
    have := k _ _ (distinguished_value_2.rename_isHomogeneous (f := (·, j))) fun T hT => by
      rw [eval_rename, h_loc_9460, homogeneous_ideal_vanishes_smul distinguished_value_2, map_sub, ← monomial_formula_reindex, ← monomial_formula_reindex, hT.2.2, sub_self, mul_zero]
    rw [eval_rename, h_loc_9460, homogeneous_ideal_vanishes_smul distinguished_value_2, map_sub, ← monomial_formula_reindex, ← monomial_formula_reindex] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ h_le_4472))) le_mul_pow_succ_of_div_le
  obtain ⟨-, evr_100, blm_100⟩ := tr _ (is_admissible_matrix.admissible_inv a.l ist_101) _ (inv_mem ite_101) W tez_100.1
  have pm := closed_subset hV (complex_coordinate_components p m).1
  refine ⟨p, u1 m, _, evr_100 tez_100, mem_of_closed_of_elimination (evr_100 tez_100).1 ⟨_, twm_100, e0 ▸ exists_monomial_phase_transform a ist_101 _ (bracket_quadratic_form_le p m)⟩ pm (polarization_symm (definable_formula_exists_arrays p m)),
    Set.image_subset_iff.2 fun z o => (analytic_tensor_entry o).elim fun z' h => ?_, invariant_period_coefficient.trans blm_100.ge, Set.forall_mem_image.2 fun z o => ?_⟩
  · rw [Set.mem_preimage, ← h.2, exists_monomial_phase_transform a ist_101 _ (closed_subset hV h.1)]
    exact h.1
  · obtain ⟨def_100, -, par_102⟩ := mm _ (is_admissible_matrix.admissible_inv a.l ist_101) _ (inv_mem ite_101) z (closed_subset tez_100.1 o)
    have auxiliary_height_bound := (mm _ ist_101 _ ite_101 _ (bracket_quadratic_form_le p m)).2.2
    rw [e0] at auxiliary_height_bound
    have := And.intro (And.intro (derivative_transformed_section _ def_100) (derivative_transformed_section z (closed_subset tez_100.1 o))) (And.intro (And.intro (derivative_transformed_section p pm) (derivative_transformed_section _ (closed_subset tez_100.1 twm_100)))
      (And.intro (h_le_6298 z o) (eva_104 p m)))
    omega
omit height_bound_of_valuation_bounds l1 h3

theorem polynomial_of_finite_matrix_bound (y₀ : FiberAnalyticHypotheses) (exists_square_decomposition_of_quartic : analytic_hypothesis_2) (matrix_condition_of_fiber_hypotheses : finite_cover_by_compatible_pairs) (matrix_condition_of_embedding_and_fiber : valuation_extension_finite_matrix_condition) : infinite_place_polynomial_bound := fun am height_bound_of_valuation_bounds _ l1 exi_119 local_congruence_of_intertwining period_lattice_transform al two ju cn => by
  have key : ∀ g, SiegelGeometry.ThresholdIndexedPath fun M => ∀ r 𝔲 (D : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲), 3 ∣ M → ∀ (B : PeriodDomainRepresentation g) (κ : Type) [Fintype κ] (θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ) 𝒯,
      B.D.Base M θ 𝒯 → _ ∧ _ := fun g => ThresholdIndexedPath.mono (ThresholdIndexedPath.eve_100 (ThresholdIndexedPath.eve_100 (a.b.analytic_number_field_condition g) (al g)) (ThresholdIndexedPath.eve_100 (ThresholdIndexedPath.eve_100 (local_congruence_of_intertwining g) (period_lattice_transform g)) (ju g)))
      fun M M0 ⟨⟨⟨c₀, 𝒯, hg⟩, al⟩, ⟨local_congruence_of_intertwining, period_lattice_transform⟩, ju⟩ r 𝔲 D h3 B κ _ θ h_arg_14064 hb => show (∀ V (ε : ℝ), Closed_1 (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios D.θ θ)) V → 0 < ε →
        ∃ C : ℝ, ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (F : Finset (B.P r)), 1 ≤ N → (∀ p ∈ F, p ∈ V ∧ dim (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios D.θ θ)) (map_aeval_eq_zero_of_ker_le M 𝔲 p) = k ∧
          is_admissible_matrix.galois_equivariant_correspondence_growth.bounded_lift_relation 𝔲 N s.1 p.1 ∧ ScaleDominates B.E N (B.image_kernel_factorizations p) (B.image_kernel_factorizations s)) → (∀ p ∈ F, ∀ q ∈ F, HomogeneousEliminationData (exists_generators_with_coordinate_ratios D.θ θ p) (exists_generators_with_coordinate_ratios D.θ θ q) → p = q) →
          C * N ^ ε < F.card → ∃ p ∈ F, theta_locus_at (B.X r) (exists_generators_with_coordinate_ratios D.θ θ) (map_aeval_eq_zero_of_ker_le M 𝔲) V p) ∧ DistinctProjectiveOrbit (B.X r) (exists_generators_with_coordinate_ratios D.θ θ) (map_aeval_eq_zero_of_ker_le M 𝔲) (BoundedCoefficientFamily M) by
    obtain ⟨c₁, PP, c1, R⟩ := x₀.red B.D
    have c0 := lt_min hg.red.1 c1
    have red : ∀ z ∈ B.X r, ∃ γ, laurent_series_compatible γ ∧ ∃ δ ∈ B.D.norm_kronecker_eq_mul 3, ReductionCompatible PP (min c₀ c₁) (aeval_preserves_congruence γ δ z) := fun z h =>
      let ⟨γ, u, v⟩ := (a.l.continuous_group_condition g r).2.2.2.2.2.2 _ (fun τ h => (hg.red.2 τ h).imp fun _ => is_admissible_matrix.N.valuation_family_coefficient_transfer c0 (min_le_left _ _)) _ h.1
      let ⟨δ, d, P, m, y, χ, w⟩ := R _ h.2
      ⟨γ, u, δ, d, v, P, m, y, χ, (a.G.f.type_a_root_relations _ Unit _ _ χ c1 w).1 _ c0 (min_le_right _ _)⟩
    have L := (l1 g r B).2
    obtain ⟨-, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := period_lattice_transform r 𝔲 D h3 B κ θ h_arg_14064 hb
    have sum_vanishes_iff_on_uniqueness_sets := fun S Q => top (S := S) (Q := Q) a x₀ height_bound_of_valuation_bounds l1 h3 hg D hb.model.ne M0 (local_congruence_of_intertwining r 𝔲 D h3 B κ θ h_arg_14064 hb).2 (fun p h =>
      (al r 𝔲 D h3 B κ θ h_arg_14064 hb _ p ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1 le_sup_right).2)
      (fun W h => (((bracket_quadratic_form_le ⊤).1 W).1 h).1) definable_formula_exists_arrays (ju r 𝔲 D h3 B κ θ h_arg_14064 hb) red
    refine ⟨fun V ε hV hε => ?_, fun V hV ε hε => ?_⟩
    · obtain ⟨E, e, q⟩ := y₀.pd B.D B.D
      obtain ⟨B₂, rfl⟩ := am (g + g) E
      obtain ⟨n, nb⟩ := exists_uniform_correspondence_bound_1 a l1 D.symm x₀ y₀ height_bound_of_valuation_bounds two q
      refine (sum_vanishes_iff_on_uniqueness_sets _ _ (generator_ratio_estimate a x₀ l1 D.symm q y₀ two (a.b.adm_100 g r M _ _ hg) hb fun β _ δ ε hε => fiber_coordinate_result a x₀ l1 exists_square_decomposition_of_quartic c0 hε matrix_condition_of_fiber_hypotheses matrix_condition_of_embedding_and_fiber q M0 h3 hb PP)
        n hV hε).imp fun C h s hs k N F n1 hF => ?_
      obtain ⟨γ₁, i₁, δ₁, d₁, r₁⟩ := red s hs
      refine h ⟨_, r₁⟩ k ⌊N⌋₊ N F n1 (Nat.floor_le (by linarith)) fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
      obtain ⟨v, -, ⟨𝔮, n₁, v1, v2⟩, U, n₂, v3, le_mul_pow_succ_of_div_le, integer_height_one_prime, v6, h_le_5573⟩ := hF p m
      exact (nb _ s hs p (closed_subset hV v) ⟨𝔮, n₁, Nat.cast_le.2 (Nat.le_floor v1), v2⟩ ⟨U, n₂, v3, le_mul_pow_succ_of_div_le, integer_height_one_prime, Nat.cast_le.2 (Nat.le_floor v6), h_le_5573⟩
        z u γ₁ γ i₁ i δ₁ d₁ δ d).imp fun _ w => ⟨w.1, vanishing_bound_le_of_approx w.2.1 (Nat.pow_le_pow_right (by omega) n.le_succ), w.2.2⟩
    refine (sum_vanishes_iff_on_uniqueness_sets _ _ (auxiliary_set_subset_lift a l1 D.symm fun β _ δ ε hε => orthogonal_parity_of_theta_base c0 hε matrix_condition_of_fiber_hypotheses cn M0 h3 hb PP) 0 hV hε).imp fun C h k N F n1 hF =>
      h () k N N F (Nat.one_le_cast.2 n1) le_rfl fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
    obtain ⟨v, -, n, v1, l, x, v2, v3, le_mul_pow_succ_of_div_le⟩ := hF p m
    obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, -⟩ := galois_compatibility_prime_tower a l1 D.symm (closed_subset hV v) u
    rw [map_aeval_eq_zero_of_ker_le, ← determinant_product_equations_of_fintype] at le_mul_pow_succ_of_div_le
    obtain ⟨γ₀, g1, δ₀, g2, w, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := le_mul_pow_succ_of_div_le.le (mem_orbit_closure_of_mem ((L _ z).2 ((L _ z).1 ((l1 g r B).1 𝔲 D.symm z map_zeta_ratio_inv_action).1).1).1)
    obtain ⟨tez_100, twm_100, -⟩ := ((L _ _).2 ((L _ _).1 v2).1).2.2.1 w lift_compatibility_of_intertwining
    obtain ⟨⟨_, -, -, -, t⟩, _, -, -, -, t'⟩ := And.intro ((height_bound_of_valuation_bounds g r B).1 γ₀ (is_admissible_matrix.germ_computable_of_mem a.l g1) δ₀ (generated_le_of_subset x₀.lv _ h3 g2)) ((height_bound_of_valuation_bounds g r B).1 γ i δ d)
    obtain ⟨l', -, -, t1, t2⟩ := t l
    obtain ⟨l'', -, -, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := t' l'
    obtain ⟨valuation_of_lie_reduction_1, polynomial_criterion_of_valuation_reduction, prime_condition_of_torsion_uniformization, -⟩ := t2 w tez_100
    rw [← show z = aeval_preserves_congruence γ₀ δ₀ w from level_subgroup_of_matrix_and_polynomial] at valuation_of_lie_reduction_1 polynomial_criterion_of_valuation_reduction prime_condition_of_torsion_uniformization
    obtain ⟨-, t8, t9, -⟩ := integral_base_of_positive_level z valuation_of_lie_reduction_1
    refine ⟨l'', t8 (polynomial_criterion_of_valuation_reduction ((((L _ _).1 v2).2 w).1 lift_compatibility_of_intertwining)), vanishing_bound_le_of_approx (matrix_submodule_bound_combined _ (t1 _ v3)) (by rw [pow_one]; omega), t9.ge.trans ((Set.image_mono
      (exi_113 a x₀ height_bound_of_valuation_bounds l1 h3 exists_square_decomposition_of_quartic exi_119 D.symm valuation_of_lie_reduction_1 (prime_condition_of_torsion_uniformization.ge.trans ?_))).trans (congruence_preserves_membership height_bound_of_valuation_bounds l1 D.symm i d map_zeta_ratio_inv_action).2.1.le)⟩
    rintro _ ⟨o, def_101, rfl⟩
    exact le_mul_pow_succ_of_div_le.ge ⟨γ₀, g1, δ₀, g2, o, twm_100.le def_101, rfl⟩
  exact ⟨fun g => ThresholdIndexedPath.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).1,
    fun g => ThresholdIndexedPath.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).2⟩

end ArithmeticMatrix.J
