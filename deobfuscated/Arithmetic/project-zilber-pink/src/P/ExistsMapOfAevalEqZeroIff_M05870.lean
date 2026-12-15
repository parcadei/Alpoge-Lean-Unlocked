import P.PeriodGrowthBounds_M74800
import P.ProjectionBoundOfSplitQuotient_M08782

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.E
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix PolynomialMethods.K PolynomialMethods.AckermannBounds_1 Set
open ArithmeticMatrix.S hiding normalized_vector_mem_succ GeneratedDegreeBound
open PolynomialMethods (ContainsSpecialLinear_1 A is_dependent_over_set dependent_automorphy_entries GradedFractionGenerators mem_succ_of_bounded_iteration HeightGrowthBounds IteratedIdealBounds)
open SiegelGeometry (coefficientNorm_1)
open is_admissible_matrix (bounded_aeval_of_common_denominator block_coordinate_linearity_and_recovery exists_action_period_matrix_bound upper_half_plane_action_laws theta_coordinate_value_pow_four_transform)
variable {n m g r i j a b R : ℕ} {D : ApproximateRootTranslations n} {F : ℕ → ℕ}

theorem exists_map_of_aeval_eq_zero_iff (l : coefficientNorm_1) (M : block_coordinate_linearity_and_recovery) (lie_word_functional_list : exists_action_period_matrix_bound) (analytic_index_list_1 : upper_half_plane_action_laws) {y₀ v₀ s₀} (h : PrincipalPartBasis D y₀) (wed_100 : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2) {L' : IntegralLieBracket m} {α β}
    (A : SplitLieQuotient D L' α β) (k : OrthogonalMatrixSplitting D g r) (S : FilteredValuationUnit D k.χ) (p : ∀ j, ArithmeticMatrix.S.GeneratedDegreeBound D y₀ (derivation_valuation_bound_mono ℝ (k.χ j))) {LieDirectSumDecomposition E ρ π e sg pr μ₀}
    (o : prime_quotient_substitution_relations D μ₀ = prime_quotient_substitution_relations D (twisted_mul_iterate D y₀ v₀ s₀)) : ∃ ε : TaggedMatrixPreservation D μ₀ r ⟨⟨m, L', _, A.homogeneous_system_of_integral_extension h⟩, LieDirectSumDecomposition, E, ρ, π, e, sg, pr⟩ (D.u.map (k.s ℚ)),
      ε.ρ = k.ρ ℚ M ∧ ε.α = α := by
  have c : ∀ x i j, k.ρ ℚ M x (is_admissible_matrix.spe_100 g r (.inl i)) (is_admissible_matrix.spe_100 g r (.inr (.inr j))) = (minpoly_eq_of_monic_irreducible ℚ (k.E j) *ᵥ x) i := fun x i j => by
    simp [OrthogonalMatrixSplitting.ρ, OrthogonalMatrixSplitting.ρ₀, bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul, OrthogonalMatrixSplitting.v]
  have c' : ∀ (v : Fin r → complex_coordinate_condition n ℚ), (fun i => ∑ j, k.ρ ℚ M (v j) (is_admissible_matrix.spe_100 g r (.inl i)) (is_admissible_matrix.spe_100 g r (.inr (.inr j)))) =
      ∑ j, minpoly_eq_of_monic_irreducible ℚ (k.E j) *ᵥ v j := fun v => funext fun i => by simp only [c, Finset.sum_apply]
  refine ⟨⟨k.ρ ℚ M, α, fun μ => Classical.epsilon fun x =>
    x ∈ theta_coordinate_value_pow_four_transform g r ×ˢ finite_scale_index.prime_quotient_substitution_relations L' (minpoly_eq_of_monic_irreducible ℝ α *ᵥ y₀) ∧ block_mem_lie_algebra_iff x.2 = I • minpoly_eq_of_monic_irreducible ℂ α *ᵥ μ ∧ is_admissible_matrix.transfer_invariant_valuation_predicate x.1 = (2 * I) • k.ρ ℂ M μ, ⟨?_, fun B => ?_⟩,
    fun x => ⟨?_, A.hom x, k.representation_ad_eq_commutator_1 M (nhds_within_eq_of_generation_bounds h) x⟩, ⟨A.finrank_add_one_of_cyclic_ker, k.inj S M A h, ?_, fun x q => (A.exists_finite_level_transforms (R := ℚ) q).1⟩, fun μ x => ?_,
    ⟨mapsTo_univ _ _, fun u a v b q => funext fun j => ?_, fun u _ => ⟨_, fun j => k.graded_generator_bound u, (c' _).trans (k.is_unit_of_specialized_block_matrix u)⟩⟩, fun s q d i => ?_⟩, rfl, rfl⟩
  · rintro _ ⟨x, -, rfl⟩
    exact isSymm_diagonal _
  · rw [(M g r).2.2.1]
    exact ⟨fun ⟨_, ⟨x, a, b⟩, d⟩ => ⟨x, a, by rw [d, ← b, k.rho_eq_of_mem_level_two M (D.low a)]⟩, fun ⟨x, a, b⟩ => ⟨_, ⟨x, a, rfl⟩, b.trans (k.rho_eq_of_mem_level_two M (D.low a))⟩⟩
  · exact (((M g r).2.1 ℚ _ _).2 ⟨_, _, _, k.place_specialization_apply (nhds_within_eq_of_generation_bounds h) x, isSymm_diagonal _, rfl⟩).imp_right fun q => ⟨_, q⟩
  · rw [eq_neg_iff_add_eq_zero, ← map_zero (k.ρ ℚ M), ← one_smul ℚ (is_admissible_matrix.quotient_curve_label g r), ← rational_vector_map_id D.w, k.representation_block_identity, is_admissible_matrix.quotient_curve_label,
      ((M g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    refine (k.specialization_components_eq M).2 ⟨(k.refinement_at_weight_eq_one (R := ℚ) S).imp_right fun q => ?_, ?_⟩
    · rw [exists_primitive_root_decomposition, q]; simp [exists_ring_maps_with_nilpotent_images]
    · simp [zero_grade_matrix_actions wei_121, k.localize_at_element S]
  · have := k.rel (μ := μ) S M A h l lie_word_functional_list analytic_index_list_1 p wed_100 hs
    rw [o, show ∑ i, μ i • is_admissible_matrix.toC (k.ρ ℚ M (Pi.single i 1)) = _ from k.sum_smul_basis_eq_representation M μ]
    refine ⟨fun q => q.2 ▸ Classical.epsilon_spec (this.1 q.1), fun q => ⟨this.2 ⟨x, q⟩, ?_⟩⟩
    have q' := Classical.epsilon_spec (this.1 (this.2 ⟨x, q⟩))
    exact Prod.ext (eq_of_transfer_invariant l M lie_word_functional_list analytic_index_list_1 q.1.1 q'.1.1 (q.2.2.trans q'.2.2.symm))
      (funext fun i => ofReal_injective (congrFun (q.2.1.trans q'.2.1.symm) i))
  · simpa [mulVec_sum, k.matrix_unit_mul_vec, matrix_actions_of_mem_middle (a j), matrix_actions_of_mem_middle (b j), -mulVec_mulVec] using
      congrArg (minpoly_eq_of_monic_irreducible ℚ (k.F j) *ᵥ ·) ((c' u).symm.trans (q.trans (c' v)))
  · obtain ⟨-, w⟩ | ⟨-, -, N, p⟩ := S
    · rw [← (exists_evaluation_multiplier q).2.2, (zero_grade_matrix_actions (siegel_geometry_of_local_estimates w s)).2.2]; rfl
    obtain ⟨j, j', p⟩ := p i
    have t : ∀ j, ∃ z : ℤ, 2 * (2 * k.χ j ⬝ᵥ s) = z := fun j => ⟨_, (Rat.coe_int_num_of_den_eq_one (by
      simpa [k.rho_eq_of_mem_level_two M q, bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul, OrthogonalMatrixSplitting.s, exists_evaluation_multiplier q, rational_vector_map_id] using d (is_admissible_matrix.spe_100 g r (.inr (.inl j))) (is_admissible_matrix.spe_100 g r (.inr (.inr j))))).symm⟩
    obtain ⟨z, a⟩ := t j
    obtain ⟨z', b⟩ := t j'
    rw [p s, a, b]
    exact_mod_cast Rat.den_intCast (N * (z - z'))
theorem iterate_mono_3 (g : GradedFractionGenerators F) (B : ContainsSpecialLinear_1 R) (k : ℕ) (h : j + 9 * i ≤ 9 * k := by omega) : A j ((product_coordinate_model_of_automorphic_norm g B).arithmetic_function_family_of_intertwining i) ≤ (product_coordinate_model_of_automorphic_norm g B).arithmetic_function_family_of_intertwining k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : i ≤ k)
  exact (generated_subring_le g (by omega) _).trans (Function.iterate_add_apply F m i R).ge
theorem weight_condition_mono {K β : Type} [Field K] [PolynomialMethods.WeightedAutomorphyFactor K β] {x : β} (h : dependent_automorphy_entries K a x) (l : a ≤ b) : dependent_automorphy_entries K b x := fun j => is_dependent_over_set_mono_1 (h j) l
theorem sq_le_sq_add_error {σ τ : Type} {α : Matrix σ τ ℚ} (h : IteratedIdealBounds a α) (l : a ≤ b) : IteratedIdealBounds b α := fun i j => is_dependent_over_set_mono_1 (h i j) l
theorem projective_point_field_mono {L : IntegralLieBracket n} (h : PolynomialMethods.projective_point_field_condition L a) (l : a ≤ b) : PolynomialMethods.projective_point_field_condition L b := ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Nat.cast_le.2 l)⟩
theorem height_growth_bounds_mono_1 {D : IsHypersurfacePresentation} (h : HeightGrowthBounds D a) (l : a ≤ b) : HeightGrowthBounds D b := ⟨h.1.trans l, projective_point_field_mono h.2.1 l, weight_condition_mono h.2.2 l⟩
theorem valuative_approximation_mono {B : PeriodDomainRepresentation g} (h : valuative_approximation B a) (l : a ≤ b) : valuative_approximation B b := ⟨height_growth_bounds_mono_1 h.1 l, height_growth_bounds_mono_1 h.2.1 l, height_growth_bounds_mono_1 h.2.2.1 l, fun i => sq_le_sq_add_error (h.2.2.2 i) l⟩
theorem exists_prime_polynomial_preimage {x : complex_coordinate_condition n ℚ} (h : HeightAxioms a x) (l : a ≤ b) : HeightAxioms b x := fun i => ⟨(h i).1.trans l, (h i).2.trans l⟩
theorem height_axioms_of_dependence {x : complex_coordinate_condition n ℚ} (h : HeightAxioms a x) : dependent_automorphy_entries ℚ a x := fun i => exists_bounded_annihilator_rat (h i.1).1 (h i.1).2
theorem projective_field_condition_mono (h : projective_point_field_condition D a) (l : a ≤ b) : projective_point_field_condition D b := ⟨h.1.trans l, (projective_point_field_mono ⟨h.1, h.2.1⟩ l).2, exists_prime_polynomial_preimage h.2.2.1 l,
  h.2.2.2.trans (Submodule.span_mono fun _ q => ⟨q.1, exists_prime_polynomial_preimage q.2 l⟩)⟩
theorem matrix_transform_bound_mono {μ₀} {B : PeriodDomainRepresentation g} {𝔲} {e : TaggedMatrixPreservation D μ₀ r B 𝔲} (h : matrix_transform_bound e a) (l : a ≤ b) : matrix_transform_bound e b :=
  ⟨projective_field_condition_mono h.1 l, h.2.1.trans l, valuative_approximation_mono h.2.2.1 l, sq_le_sq_add_error h.2.2.2.1 l, fun i => sq_le_sq_add_error (h.2.2.2.2.1 i) l, h.2.2.2.2.2.trans
    (Submodule.span_mono fun _ q => ⟨q.1, q.2.imp fun _ q => ⟨fun i j => (q.1 i j).trans (Nat.cast_le.2 l), q.2⟩⟩)⟩
theorem height_estimate_of_quartic_duplication {s : Sc} (h : projective_point_field_condition D a) (l : a ≤ s.R) : EvenHeightInequalities s D.L 0 ∧ BoundedProjectionData ℚ s D.w 0 := ⟨⟨projective_point_field_mono ⟨h.1, h.2.1⟩ l⟩, ⟨weight_condition_mono (height_axioms_of_dependence h.2.2.1) l⟩⟩

theorem finite_bound_of_iteration (x : EmbeddingWeightHypotheses) (γ : GradedFractionGenerators F) (frame_residual : PolynomialMethods.pol_105 F) (embedding_comparison_of_general_type : period_representation_valuative_approximation F) : prime_matrix_hypothesis (mem_succ_of_bounded_iteration F) := by
  rintro n D _ ⟨y₀, v₀, s₀, h₀, wed_100, hs, rfl⟩ R B cont_diff_at_smul_fderiv_apply
  obtain ⟨s, e⟩ : ∃ s, s = product_coordinate_model_of_automorphic_norm γ B := ⟨_, rfl⟩
  have st : ∀ {j i} k, j + 9 * i ≤ 9 * k → A j (s.arithmetic_function_family_of_intertwining i) ≤ s.arithmetic_function_family_of_intertwining k := fun k l => e ▸ iterate_mono_3 γ B k l
  have exists_injective_matrix_extension : ∀ i, F (s.arithmetic_function_family_of_intertwining i) = s.arithmetic_function_family_of_intertwining (i + 1) := fun i => e ▸ ((product_coordinate_model_of_automorphic_norm γ B).resolution_step_of_smooth i).symm
  rw [show mem_succ_of_bounded_iteration F R = s.arithmetic_function_family_of_intertwining 99 from e ▸ rfl]
  replace cont_diff_at_smul_fderiv_apply : ∀ i, projective_point_field_condition D (s.arithmetic_function_family_of_intertwining i) := fun i => projective_field_condition_mono cont_diff_at_smul_fderiv_apply (e ▸ (product_coordinate_model_of_automorphic_norm γ B).up (i := 0))
  clear e
  have := fun i => (height_estimate_of_quartic_duplication (s := coordinate_row_pairing (s.definable_vector_combination i)) (cont_diff_at_smul_fderiv_apply i) le_rfl).1
  have := fun i => (height_estimate_of_quartic_duplication (s := coordinate_row_pairing (s.definable_vector_combination i)) (cont_diff_at_smul_fderiv_apply i) le_rfl).2
  obtain ⟨m, L', α, β, a, ⟨c1⟩, ⟨c2⟩⟩ := exists_bounded_lie_quotient (s := coordinate_row_pairing (s.definable_vector_combination 0)) (D := D)
  replace c1 := projective_point_field_mono c1 (st 7 (by omega))
  replace c2 := weight_condition_mono c2 (st 8 (by omega))
  obtain ⟨_, o, curve_point_vanishing_of_fiber_hypotheses⟩ := frame_residual m L' _ (s.definable_vector_combination 7) c1 _ (a.homogeneous_system_of_integral_extension h₀)
  obtain ⟨y, q, rfl, -⟩ := a.exists_theta_mem_mul_with_smul_identity h₀ o
  have h := val_166.integral_factor_of_commuting_transform q
  rw [exists_injective_matrix_extension] at curve_point_vanishing_of_fiber_hypotheses
  have : BoundedProjectionData ℚ (coordinate_row_pairing (s.definable_vector_combination 8)) α 0 := ⟨c2⟩
  have : BoundedProjectionData ℝ (coordinate_row_pairing (s.definable_vector_combination 8)) (minpoly_eq_of_monic_irreducible ℝ α *ᵥ y) 0 := ⟨curve_point_vanishing_of_fiber_hypotheses⟩
  have : BoundedProjectionData ℝ (coordinate_row_pairing (s.definable_vector_combination 15)) y 0 := ⟨weight_condition_mono (projection_bound_of_split_quotient (s.definable_vector_combination 8) h a) (st 15 (by omega))⟩
  obtain ⟨r, partial_derivative_relations, χ, p, S, integer_ring_criterion_of_saturation⟩ := exists_filtered_valuation_unit (s.definable_vector_combination 15) h
  replace integer_ring_criterion_of_saturation := weight_condition_mono integer_ring_criterion_of_saturation (st 20 (by omega))
  have : ScaleDominates s n 0 := ⟨(cont_diff_at_smul_fderiv_apply 0).1⟩
  have : ScaleDominates s r 1 := ⟨partial_derivative_relations.trans (o097893 s _ _)⟩
  obtain ⟨_, _⟩ := height_estimate_of_quartic_duplication (s := is_term_fintype_sum 0 (s.definable_vector_combination 20)) (cont_diff_at_smul_fderiv_apply 20) le_rfl
  have : ScaleDominates (is_term_fintype_sum 0 (s.definable_vector_combination 20)) r 0 := ⟨o097893 s _ 20⟩
  have : BoundedProjectionData ℚ (is_term_fintype_sum 0 (s.definable_vector_combination 20)) χ 0 := ⟨integer_ring_criterion_of_saturation⟩
  obtain ⟨g, admissible_polynomial_family_estimate, k, rfl, curve_point_bound_of_auxiliary_bounds⟩ := exists_bounded_matrix_splitting (s := is_term_fintype_sum 0 (s.definable_vector_combination 20)) h χ p
  have : ScaleDominates s g 2 := ⟨admissible_polynomial_family_estimate.trans (o097893 s _ _)⟩
  have : ScaleDominates (coordinate_row_pairing (s.definable_vector_combination 22)) g 0 := ⟨o097893 s _ 22⟩
  have : ScaleDominates (coordinate_row_pairing (s.definable_vector_combination 22)) r 0 := ⟨o097893 s _ 22⟩
  have : BoundedProjectionData ℚ (coordinate_row_pairing (s.definable_vector_combination 22)) k.χ 0 := ⟨weight_condition_mono integer_ring_criterion_of_saturation s.up⟩
  have : ∀ j, BoundedProjectionData ℚ (coordinate_row_pairing (s.definable_vector_combination 22)) (k.F j) 0 := fun j => ⟨weight_condition_mono (curve_point_bound_of_auxiliary_bounds j).1.al ((iterate_ack_le_1 4 _ _).trans
    ((ack_le_ack (by omega) (o097893 s (s.arithmetic_function_family_of_intertwining 20 + (20 * (r * n) + 20)) 21)).trans (st (j := 1) 22 (by omega))))⟩
  have valuation_extension_of_approximation := bounded_projection_splitting (s := coordinate_row_pairing (s.definable_vector_combination 22)) k fun j => (curve_point_bound_of_auxiliary_bounds j).2
  obtain ⟨⟨_, LieDirectSumDecomposition, E, ρ, π, e, sg, pr⟩, rfl, uniform_bound_self_adjoint_integral_matrix⟩ := embedding_comparison_of_general_type g ⟨m, L', _, a.homogeneous_system_of_integral_extension h⟩ _ (o097893 s _ 8) ⟨s.definable_vector_combination 8, projective_point_field_mono c1 s.up, curve_point_vanishing_of_fiber_hypotheses⟩
  obtain ⟨ε, e1, e2⟩ := exists_map_of_aeval_eq_zero_iff x.G.f.coefficient_norm_1 x.l.scalar_field_condition x.l.continuous_group_condition x.l.analytic_matrix_condition_20 h wed_100 hs a k S p (sg := sg) (pr := pr)
    (connectedComponentIn_eq ((analytic_action_orthogonality h₀ wed_100 hs).2 ⟨y, q, _, wed_100, _, hs, rfl⟩))
  have := fun i : Fin n => (inferInstance : BoundedProjectionData ℚ (coordinate_row_pairing (s.definable_vector_combination 22)) (Pi.single i 1 : complex_coordinate_condition n ℚ) 1)
  refine ⟨g, r, _, _, ε, cont_diff_at_smul_fderiv_apply _, o097893 s _ _, valuative_approximation_mono uniform_bound_self_adjoint_integral_matrix ((exists_injective_matrix_extension 8).trans_le s.up), fun i j => (congrArg (is_dependent_over_set _ <| · i j) e2).mpr (is_dependent_over_set_mono_1 (c2 (i, j, ())) s.up),
    fun i => (congrArg (fun f : _ →ₗ[ℚ] _ => IteratedIdealBounds _ (f _)) e1).mpr (sq_le_sq_add_error (valuation_extension_of_approximation _).2 (st 99 (by omega))),
    Submodule.map_le_iff_le_comap.2 ((cont_diff_at_smul_fderiv_apply 22).2.2.2.trans (Submodule.span_le.2 fun z o => ?_))⟩
  have : BoundedProjectionData ℚ (coordinate_row_pairing (s.definable_vector_combination 22)) z 1 := ⟨weight_condition_mono (height_axioms_of_dependence o.2) (P.le_expanded_bound_of_level_le 1 _)⟩
  have : BoundedProjectionData ℚ s (k.s ℚ z) 26 := ⟨weight_condition_mono (valuation_extension_of_approximation z).1.al (st 26 (by omega))⟩
  choose c hc using fun i j => den box_parametrization_principle.arithmetic_valuation_condition_holds (exists_bounded_projective_scaling s 26 (q := k.s ℚ z i j))
  rw [SetLike.mem_coe, Submodule.mem_comap, ← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 (s.arithmetic_function_family_of_intertwining 26).factorial_ne_zero)]
  refine Submodule.subset_span ⟨Submodule.smul_mem _ _ ⟨z, o.1, rfl⟩, of c, fun i j => abs_int_le_of_dependent box_parametrization_principle.arithmetic_valuation_condition_holds ?_, Matrix.ext hc⟩
  rw [of_apply, hc]
  exact exists_bounded_projective_scaling s 99
end ArithmeticAlgebra.E
