import P.ActionMatrixMulVec_M75109
import P.ConjugateProjectorIntertwining_M18807
import P.ExistsBoundedAnnihilatorOfAeval_M13361
import P.EvaluationBoundOfDoubledCoordinates_M38710

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix
open finite_scale_index finite_scale_index.L ArithmeticMatrix.L PeriodDomainRepresentation SiegelGeometry.F Module Matrix Metric Filter Topology
open SiegelGeometry (HomogeneousEliminationData)
open is_admissible_matrix (ThresholdIndexedPath.mono ThresholdIndexedPath.eve_100)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r}

theorem mem_product_bottom_iff (a : EmbeddingWeightHypotheses) (polynomial_bound_of_canonical_heights : form_zero_locus_characterization) (auxiliary_polynomial_substitution_1 : is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting 𝔲) {x z : B.P r} (h : x ∈ B.X r) :
    z ∈ analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲, ⊥) x ↔ z.1 ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲) x.1 ∧ z.2 = x.2 := and_congr_right fun w => by
  have nu := (((a.l.module_condition_1 g r).2.2 _ h.1).2.2.2.2.2 𝔲 auxiliary_polynomial_substitution_1).2.1
  have exi_122 : det_rename_update_eq_update_row B (is_admissible_matrix.bounded_doubled_coordinates g 𝔲) ≤ ⊥ := fun c hc => B.real_bound_of_theta_relations.1 (((LieSubalgebra.mem_bot _).1
    (annihilator_le_subalgebra a (annihilator_bound_mono_2 ((exists_orthogonal_matrix_splitting a nu.2.1).1.trans value_eq_of_sub_lt.le) hc))).trans (map_zero _).symm)
  have spe_100 := sub_eq_zero.1 (eq_zero_of_mem_bot_residue.le (derivation_residue_set_le_iff.2 exi_122 ((lie_compatibility_and_bound_decomposition (B := B) a polynomial_bound_of_canonical_heights nu).2.2 _ w).2))
  refine ⟨fun u => funext fun i => ?_, fun e => ?_⟩
  · exact (frame_right_apply i).symm.trans ((congrFun (sub_eq_zero.1 (eq_zero_of_mem_bot_residue.le u.2)) _).trans (frame_right_apply i))
  · rw [show B.image_kernel_factorizations z = B.image_kernel_factorizations x from congrArg₂ (fib_100.thi_100 B.e) spe_100 e]; exact ⟨image_mem_iff_of_transform h, by simp⟩
theorem doubled_bot_le (a : EmbeddingWeightHypotheses) (𝔩 : SiegelGeometry.Lie (g + r)) : is_admissible_matrix.bounded_doubled_coordinates g ⊥ ≤ 𝔩 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, u, rfl⟩
  rw [show S = 0 from u]; simp)
theorem uniform_matrix_estimate_of_arithmetic (a : EmbeddingWeightHypotheses) (polynomial_bound_of_canonical_heights : form_zero_locus_characterization) (period_lattice_transform : arithmetic_height_compatibility) (al : arithmetic_polynomial_degree_condition_2) : uniform_representation_condition fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, lie_subspace_compatible l x →
    matrix_domain_condition (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x)) ∧ dim (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x)) = dyadic_quadratic_valuation_bound l x := fun g =>
  ThresholdIndexedPath.mono (ThresholdIndexedPath.eve_100 (ThresholdIndexedPath.eve_100 (period_lattice_transform g) (al g)) (a.b.admissible_submodule_condition_1 g)) fun M _ ⟨⟨period_lattice_transform, al⟩, mu⟩ r _ _ h3 B κ _ θ 𝒯 b l x n => by
    obtain ⟨𝒟⟩ := mu r ⊥ fun S u => by rw [show S = 0 from u]; exact isSymm_zero
    have e : Closed_1 (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios 𝒟.θ θ)) = Closed_1 (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) := funext fun W => propext
      ((((period_lattice_transform r _ 𝒟 h3 B κ θ 𝒯 b).2.1 ⊤).1 W).trans (and_iff_left_of_imp fun c p u z v => by
        have hp := is_admissible_matrix.N.closed_subset c u
        obtain ⟨v1, v2⟩ := (mem_product_bottom_iff a polynomial_bound_of_canonical_heights 𝒟.symm hp).1 v
        obtain ⟨S, s1, s2⟩ := (((a.l.module_condition_1 g r).2.2 _ hp.1).2.2.2.2.2 _ 𝒟.symm).2.2.2.le v1
        have : S = 0 := by simpa [is_admissible_matrix.extend_matrix_subspace] using s1
        rwa [show z = p from Prod.ext (by rw [s2, this]; simp [is_admissible_matrix.idempotent_glue_mul]) v2]))
    have e1 : matrix_domain_condition (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios 𝒟.θ θ)) = matrix_domain_condition (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) := by unfold SiegelGeometry.F.matrix_domain_condition; rw [e]
    have e2 : dim (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios 𝒟.θ θ)) = dim (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) := by unfold SiegelGeometry.F.dim SiegelGeometry.F.exists_convex_interpolation_data; rw [e1]
    simpa only [e1, e2, finrank_bot, add_zero] using al r _ 𝒟 h3 B κ θ 𝒯 b l x n (doubled_bot_le a _)
open MvPolynomial in
theorem exists_field_of_partial_mem_ideal (G : is_admissible_matrix.ValuationGrowthHypotheses) (k : is_admissible_matrix.AdmissibleMatrixHypotheses) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯} (m : ProjectiveImageCriterion X θ 𝒯) :
    ∃ t : Finset ℂ, ∀ K : Subfield ℂ, IsAlgClosed K → ↑t ⊆ (K : Set ℂ) → ∀ p ∈ X, matrix_domain_condition X (exists_valuation_comparison_family θ) (exists_column_choice_for_det_product X θ K p) ∧
      dim X (exists_valuation_comparison_family θ) (exists_column_choice_for_det_product X θ K p) = is_admissible_matrix.exi_111 K (θ p) := by
  classical
  choose s hs using fun c => IsNoetherian.noetherian (vanishing_of_homogeneous_saturation θ c X)
  refine ⟨Finset.univ.biUnion fun c => (s c).biUnion fun P => P.support.image fun j => P.coeff j, fun K hK ht p hp => ?_⟩
  have n := m.ne p hp
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩ := G.f.scaled_corrections_integral_1 κ K (exists_intermediate_field_with_indep_generators θ c p)
  have ev : ∀ j (F : MvPolynomial κ ℂ), F.IsHomogeneous j → (eval (exists_intermediate_field_with_indep_generators θ c p) F = 0 ↔ eval (θ p) F = 0) := fun j F h => by
    rw [is_admissible_matrix.cartier_image_smul, is_admissible_matrix.homogeneous_ideal_vanishes_smul h, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hc))]
  have e : exists_homogenization X θ (polynomial_relation_ideal K (exists_intermediate_field_with_indep_generators θ c p)) = exists_column_choice_for_det_product X θ K p := Set.ext fun τ => and_congr_right fun _ =>
    ⟨fun h => by rintro _ ⟨j, F, a, b, rfl⟩ z; exact h F (Ideal.subset_span ⟨b, (ev j F a).2 z⟩) j a, fun h Q a j b =>
      Submodule.span_induction (p := fun Q _ => eval (θ τ) Q = 0) (fun F u => h _ ⟨j, F, u.1, u.2.1, rfl⟩ ((ev j F u.1).1 u.2.2)) (map_zero _)
        (fun _ _ _ _ a b => by rw [map_add, a, b, add_zero]) (fun c _ _ a => by rw [smul_eval, a, mul_zero]) (p2 Q a j b)⟩
  obtain ⟨T, t1, t2⟩ := m.exists_bounded_eliminant_of_invariant_family p hp
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (((G.f.siegel_field _ _ X θ 𝒯 m).2 c).2 (polynomial_relation_ideal K (exists_intermediate_field_with_indep_generators θ c p)) ((hs c).ge.trans (Submodule.span_mono fun P u =>
    ⟨fun j => (em (P.coeff j = 0)).elim (fun z => z ▸ K.zero_mem) fun z => ht (by
        simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.coe_image]
        exact ⟨c, by simp, P, u, j, mem_support_iff.2 z, rfl⟩),
      (hs c).le (Submodule.subset_span u) _ ⟨p, ⟨hp, hc⟩, rfl⟩⟩))).2 (p1 hK) ⟨T, t1, fun u => by
    have : eval (exists_intermediate_field_with_indep_generators θ c p) (∏ i ∈ T, MvPolynomial.X i) = 0 :=
      (show polynomial_relation_ideal K (exists_intermediate_field_with_indep_generators θ c p) ≤ RingHom.ker (eval _) from Ideal.span_le.2 fun P h => h.2) u
    simp only [map_prod, eval_X, exists_intermediate_field_with_indep_generators] at this
    exact Finset.prod_ne_zero_iff.2 (fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 t2 i hi) hc) this⟩
  rw [e] at bracket_quadratic_form_le definable_formula_exists_arrays
  refine ⟨bracket_quadratic_form_le, eq_of_forall_le_iff fun j => ?_⟩
  rw [(G.f.siegel_finiteness _ _ X θ 𝒯 m).2 _ c bracket_quadratic_form_le ⟨p, is_admissible_matrix.mem_own_fiber _ _ hp, hc⟩, definable_formula_exists_arrays, (G.f.complex_norm_data _ _ (p1 hK)).1, (k.hRK _ _ K _ _ n n).1 c hc]
  exact exists_congr fun i => projection_eq_of_bracket_eq_zero j i

theorem analytic_polynomial_compatibility (a : EmbeddingWeightHypotheses) (x₀ : LieHeightHypotheses) (polynomial_bound_of_canonical_heights : form_zero_locus_characterization) (exists_square_decomposition_of_quartic : analytic_hypothesis_2) (local_congruence_of_intertwining : arithmetic_degree_compatibility) : polynomial_differentiability_condition_2 := by
  classical
  intro height_bound_of_valuation_bounds l1 exi_119 period_lattice_transform al wei_121 ge g
  refine ThresholdIndexedPath.mono (ThresholdIndexedPath.eve_100 (ThresholdIndexedPath.eve_100 (ThresholdIndexedPath.eve_100 (period_lattice_transform g) (al g)) (ThresholdIndexedPath.eve_100 (wei_121 g) (ge g))) (ThresholdIndexedPath.eve_100 (local_congruence_of_intertwining g) (uniform_matrix_estimate_of_arithmetic a polynomial_bound_of_canonical_heights period_lattice_transform al g))) ?_
  rintro M M0 ⟨⟨⟨period_lattice_transform, al⟩, wei_121, ge⟩, local_congruence_of_intertwining, a0⟩ r 𝔲 𝒟 h3 B κ _ θ 𝒯 b V hV
  obtain ⟨⟨h_arg_11399, m₀⟩, period_lattice_transform, -⟩ := period_lattice_transform r 𝔲 𝒟 h3 B κ θ 𝒯 b
  obtain ⟨⟨h_arg_1246, m₁⟩, sep⟩ := local_congruence_of_intertwining r 𝔲 𝒟 h3 B κ θ 𝒯 b
  replace al := al r 𝔲 𝒟 h3 B κ θ 𝒯 b
  replace a0 := a0 r 𝔲 𝒟 h3 B κ θ 𝒯 b
  have n₀ := (a.G.f.siegel_finiteness _ _ _ _ _ m₀).1
  have n₁ := (a.G.f.siegel_finiteness _ _ _ _ _ m₁).1
  obtain ⟨-, cp, h_arg_6119, h_arg_5054, -⟩ := a.G.f.symplectic_shift _ _ _ n₀
  obtain ⟨int, -, -, h_arg_10987, st⟩ := a.G.f.symplectic_shift _ _ _ n₁
  obtain ⟨t₀, g₀⟩ := exists_field_of_partial_mem_ideal a.G a.k m₀
  obtain ⟨t₁, g₁⟩ := exists_field_of_partial_mem_ideal a.G a.k m₁
  have fd : ∀ Y, Closed_1 (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios 𝒟.θ θ)) Y → ∃ K : Subfield ℂ, (K : Set ℂ).Countable ∧ Closed_1 (B.X r) (complex_point_set (exists_generators_with_coordinate_ratios 𝒟.θ θ) K) Y ∧
      IsAlgClosed K ∧ ↑t₀ ⊆ (K : Set ℂ) ∧ ↑t₁ ⊆ (K : Set ℂ) := fun Y h => by
    obtain ⟨s, c⟩ := ((a.G.f.level_subgroup_1 _ _ _ _).1 Y h).1
    obtain ⟨_, _, K, -, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, -, -, card_orthogonal_set_le⟩ := is_admissible_matrix.exists_countable_alg_closed_superset_finite_basis (s ∪ (t₀ ∪ t₁))
    simp only [Finset.coe_union, Set.union_subset_iff] at card_orthogonal_set_le
    exact ⟨K, Set.countable_coe_iff.1 ad_mul_vec_eq_inclusion_mul_ad_mul_projection, is_admissible_matrix.closed_mono_coefficients (Subfield.closure_le.2 card_orthogonal_set_le.1) c, mul_106, card_orthogonal_set_le.2⟩
  have du : ∀ W Y, matrix_domain_condition (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) W → Closed_1 (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios 𝒟.θ θ)) Y → W ⊆ Y → ∃ W',
      matrix_domain_condition (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios 𝒟.θ θ)) W' ∧ W ⊆ W' ∧ W' ⊆ Y ∧
        dim (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) W ≤ dim (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios 𝒟.θ θ)) W' + finrank ℚ 𝔲 := fun W Y w y s => by
    obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison⟩ := fd Y y
    obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (a.G.f.binary_polynomial_1 _ _ _ _ _ m₀).1 W K w shifted_commutator_sandwich_eq_zero
    have hq := (definable_formula_exists_arrays bracket_quadratic_form_le).1
    refine ⟨_, (g₁ K ad_mul_vec_eq_inclusion_mul_ad_mul_projection connected_invariant_open_comparison q hq).1, definable_formula_exists_arrays.trans (is_admissible_matrix.point_closure_subset_closed (((period_lattice_transform K).1 _).1 (is_admissible_matrix.coordinate_constraint_closed _ _ _ q)).1 (is_admissible_matrix.mem_own_fiber _ _ hq)), is_admissible_matrix.point_closure_subset_closed mul_106 (s bracket_quadratic_form_le), ?_⟩
    rw [(g₁ K ad_mul_vec_eq_inclusion_mul_ad_mul_projection connected_invariant_open_comparison q hq).2]
    exact ((h_arg_5054 _ _ definable_formula_exists_arrays).trans (g₀ K ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq q hq).2.le).trans ((period_lattice_transform K).2 q hq).2.1
  have eq₁ : ∀ W W', matrix_domain_condition (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios 𝒟.θ θ)) W → matrix_domain_condition (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios 𝒟.θ θ)) W' → W ⊆ W' →
      dim (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios 𝒟.θ θ)) W' ≤ dim (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios 𝒟.θ θ)) W → W = W' := fun W W' u v s d =>
    by_contra fun ne => absurd ((st W u).2 W' v (s.ssubset_of_ne ne)) (not_lt.2 d)
  obtain ⟨c1, c2⟩ := cp V (((period_lattice_transform ⊤).1 V).1 hV.1).1
  choose! 𝒰 u1 mem_subfield_of_algebraic_sequence using ge r 𝔲 𝒟 h3 B κ θ 𝒯 b
  refine ⟨_, c1.biUnion fun Y y => u1 Y y.1.1, fun W w => ?_⟩
  obtain ⟨Z₀, z₀⟩ := (wei_121 r 𝔲 𝒟 h3 B κ θ 𝒯 b).1.2 W w.1
  have d₀ := chart_difference_formula a.G.f.symplectic_shift n₁ z₀
  obtain ⟨⟨l₀, y₀, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, rfl⟩, unit_equation_ratio_height_le⟩ := z₀.1
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison⟩ := fd W w.1.1
  obtain ⟨p, p1, p2⟩ := (a.G.f.binary_polynomial_1 _ _ _ _ _ m₁).1 W K w.1 shifted_commutator_sandwich_eq_zero
  have hp := (p2 p1).1
  have nu := fun x h => ((l1 g r B).1 𝔲 𝒟.symm x h).2.1
  obtain ⟨p', def_101, ist_100⟩ := (a.G.f.binary_polynomial_1 _ _ _ _ _ m₀).1 _ K (a0 _ p (nu p hp)).1 shifted_commutator_sandwich_eq_zero
  have hp' := (ist_100 def_101).1
  have par := (sep p hp p' hp').2 def_101
  have matrix_criterion_of_valuation_reduction : analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲, ⊥) p' ⊆ exists_column_choice_for_det_product (B.X r) (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) K p' := fun z u => ist_100 (by
    have hz := (((l1 g r B).2 _ _).2 (nu p' hp')).2.1 u
    obtain ⟨s, s0, e⟩ := par
    obtain ⟨s', h_loc_22890, e'⟩ := (sep p' hp' z hz).2 (mem_orbit_closure_of_mem u)
    exact (sep p hp z hz).1 ⟨s' * s, mul_ne_zero h_loc_22890 s0, by rw [e', e, mul_smul]⟩)
  obtain ⟨s₀, e₀⟩ := g₀ K ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq p' hp'
  have e₁ := ((period_lattice_transform K).2 p' hp').2.2 matrix_criterion_of_valuation_reduction
  have e₂ := (h_arg_10987 _ _ (p2.trans (is_admissible_matrix.projective_choice_eq K par).ge)).trans (g₁ K ad_mul_vec_eq_inclusion_mul_ad_mul_projection connected_invariant_open_comparison p' hp').2.le
  have coefficient_hom := is_admissible_matrix.point_closure_subset_closed (((period_lattice_transform K).1 W).1 mul_106).1 (is_admissible_matrix.N.mem_of_closed_of_elimination mul_106 p1 hp' par)
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2⟩ := (h_arg_6119 _ c1 fun Y y => y.1.1.1).2 _ s₀ ((coefficient_hom.trans w.2.1).trans c2.le)
  obtain ⟨W₁, v1, v2, v3⟩ := exists_orbit_with_local_defect a.G.f.symplectic_shift n₀ (period_function_space_2 M ⊥) s₀ y2
  obtain ⟨l, m, x, n, le⟩ := mem_subfield_of_algebraic_sequence Y mixed_anticommutator_eq_scaled_delta.1.1 W₁ v2
  have d₁ := chart_difference_formula a.G.f.symplectic_shift n₀ le
  have d₂ := derivation_defect_le_dimension_difference (X := B.X r) (𝓕 := exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) (is_subalgebra_orbit_image := period_function_space_2 M ⊥) ⟨l₀, y₀, map_zeta_ratio_inv_action, doubled_bot_le a _, rfl⟩ (coefficient_hom.trans unit_equation_ratio_height_le)
  have ul : is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ≤ l.1 := by
    obtain ⟨⟨Ω, Φ, f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector, -⟩, -⟩ := exists_square_decomposition_of_quartic g r B _ p' (nu p' hp')
    obtain ⟨_, ⟨⟨γ, δ⟩, ⟨i, d⟩, rfl⟩, h⟩ := exi_119 g r B _ Ω Φ ((fun q : SiegelGeometry.GermExpressionBound (g + r) × matrix_transformation_group B.D.n => aeval_preserves_congruence q.1 q.2 '' analytic_sequence_of_auxiliary_hypotheses l x) ''
      {q | is_admissible_matrix.laurent_series_compatible q.1 ∧ q.2 ∈ B.D.norm_kronecker_eq_mul 3}) f1 (f2.isConnected ⟨0, map_ring_bifiltration_exp_mul_exp⟩) bracket_map_of_fixed_vector (bracket_eq_zero_of_fixed.le.trans (((l1 g r B).2 _ _).2 (nu p' hp')).2.1)
      ((Set.to_countable _).image _) (by
        rintro _ ⟨⟨γ, δ⟩, ⟨i, d⟩, rfl⟩
        obtain ⟨η, -, -, -, t⟩ := (height_bound_of_valuation_bounds g r B).1 γ i δ d
        obtain ⟨l', -, -, -, t⟩ := t l
        exact ⟨l', _, (t x n).1, (t x n).2.2.1⟩)
      ⟨0, map_ring_bifiltration_exp_mul_exp, (f1.eventually_mem map_ring_bifiltration_exp_mul_exp).mono fun w hw => by
        obtain ⟨γ, i, δ, d, z, q, e⟩ := le.1.2 (v1 (matrix_criterion_of_valuation_reduction (bracket_eq_zero_of_fixed.le ⟨w, hw, rfl⟩)))
        exact ⟨_, ⟨(γ, δ), ⟨is_admissible_matrix.germ_computable_of_mem a.l i, generated_le_of_subset x₀.lv _ h3 d⟩, rfl⟩, z, q, e.symm⟩⟩
    obtain ⟨η, -, -, -, t⟩ := (height_bound_of_valuation_bounds g r B).1 γ i δ d
    obtain ⟨l', c, -, -, t⟩ := t l
    have h' := (bracket_eq_zero_of_fixed.ge.trans h).trans (t x n).2.2.1.le
    obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value, -⟩ := (a.l.analytic_continuity_2 g r _ _ (t x n).1.1).2.1 p'.1 (h' (((l1 g r B).2 _ _).2 (nu p' hp')).1).1
    have ev := (lie_inclusion_iff_evaluation_le a (nu p' hp').1 derivation_coordinate_eq_sum).1 fun T u => deriv_eq_sub_base_value.ge (h' (a := (T, p'.2)) ((mem_product_bottom_iff a polynomial_bound_of_canonical_heights 𝒟.symm hp').2 ⟨u, rfl⟩)).1
    refine (is_admissible_matrix.transfer_lie_bounds a.G a.l (is_admissible_matrix.admissible_inv a.l i) (is_admissible_matrix.rational_and_local_matrix_data_symm γ c)).2.1 𝔲 fun A hA => ?_
    obtain ⟨S, s1, rfl⟩ := ((a.l.scalar_field_condition g r).2.2.1 𝔲 A).1 hA
    exact (a.l.analytic_continuity_2 g r _ _ derivation_coordinate_eq_sum).2.2.2.2 S (ev (is_admissible_matrix.N.evaluation_bound_of_doubled_coordinates a.l 𝒟.symm hp'.1
      ⟨is_admissible_matrix.exists_nonzero_twisted_power_sum (is_admissible_matrix.exists_positive_trace_ratio S), Submodule.subset_span ⟨S, s1, by ext; simp [is_admissible_matrix.exists_nonzero_twisted_power_sum, is_admissible_matrix.exists_positive_trace_ratio]⟩, rfl⟩))
  obtain ⟨W', evr_100, blm_100, def_100, par_102⟩ := du W₁ _ v2.1 (int _ _ hV.1 (al l x n ul).1.1) (Set.subset_inter (v2.2.1.trans mixed_anticommutator_eq_scaled_delta.1.2) le.1.2)
  obtain ⟨W'', auxiliary_height_bound, -, polynomial_matrix_data_1, ideal_polynomial_data⟩ := du _ _ s₀ (int _ _ w.1.1 evr_100.1) (Set.subset_inter coefficient_hom (v1.trans blm_100))
  have hlo_149 : W ⊆ W' := (eq₁ _ _ auxiliary_height_bound w.1 (polynomial_matrix_data_1.trans Set.inter_subset_left) (by omega)).ge.trans (polynomial_matrix_data_1.trans Set.inter_subset_right)
  have d₃ := derivation_defect_le_dimension_difference (X := B.X r) (𝓕 := exists_valuation_comparison_family (exists_generators_with_coordinate_ratios 𝒟.θ θ)) (is_subalgebra_orbit_image := period_function_space_2 M 𝔲) ⟨l, x, n, ul, rfl⟩ (def_100.trans Set.inter_subset_right)
  have f1 := (al l x n ul).2
  have f2 := (al l₀ y₀ map_zeta_ratio_inv_action determinant_product_equations_of_fintype).2
  have map_ring_bifiltration_exp_mul_exp := (a0 l x n).2
  have lie_bracket_matrix_intertwine := (a0 l₀ y₀ map_zeta_ratio_inv_action).2
  have bracket_eq_zero_of_fixed := (d₁.ge.trans v3).trans d₂
  obtain rfl : W = W' := by_contra fun ne => by
    have := (d₀.ge.trans_lt (w.2.2 W' evr_100 (hlo_149.ssubset_of_ne ne) (def_100.trans Set.inter_subset_left))).trans_le d₃
    omega
  refine ⟨l, Set.mem_biUnion mixed_anticommutator_eq_scaled_delta m, x, n, ul, ?_⟩
  rw [← eq₁ _ _ (al l₀ y₀ map_zeta_ratio_inv_action determinant_product_equations_of_fintype).1 (al l x n ul).1 (z₀.2 ⟨⟨l, x, n, ul, rfl⟩, def_100.trans Set.inter_subset_right⟩) (by omega)]
  exact z₀
end ArithmeticMatrix
