import P.ActionMatrixMulVec_M75109

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix
open finite_scale_index finite_scale_index.L PeriodDomainRepresentation SiegelGeometry.F IndexedLocus MvPolynomial Module
open SiegelGeometry (HomogeneousEliminationData)
open is_admissible_matrix (ThresholdIndexedPath.mono ThresholdIndexedPath.eve_100)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem exists_primitive_residue_multiple {t : Set ℂ} (ht : t.Finite) (h : t ⊆ Alg_100) : ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ a ∈ t, σ a = a := by
  obtain ⟨E, e1, e2, spe_100⟩ := is_admissible_matrix.exists_number_field_containing ht h
  obtain ⟨ζ, z⟩ := Field.exists_primitive_element ℚ E
  refine ⟨ζ, is_admissible_matrix.mem_algebraic_numbers_iff_1.1 (spe_100 ζ.2), fun σ s a u => ?_⟩
  have : ∀ b ∈ IntermediateField.adjoin ℚ {ζ}, σ (b : E) = b := fun b hb => by
    induction hb using IntermediateField.adjoin_induction with
    | mem x hx => rw [hx]; exact s
    | algebraMap q => simp
    | add _ _ _ _ a b => simp [a, b]
    | inv _ _ a => simp [a]
    | mul _ _ _ _ a b => simp [a, b]
  exact this ⟨a, e2 u⟩ (z.ge trivial)
theorem exists_bihomogeneous_relations {S S' : IndexedLocus} {R : S.A → S'.A → Prop} (cl : ∃ 𝓡 : Set (MvPolynomial (S.κ ⊕ S'.κ) ℂ), (∀ f ∈ 𝓡, is_admissible_matrix.Over Alg_100 f) ∧
    ∀ p ∈ S.X, ∀ p' ∈ S'.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → ((∀ f ∈ 𝓡, eval (Sum.elim (a • S.θ p) (b • S'.θ p')) f = 0) ↔ R p p')) :
    ∃ t : Set ℂ, t.Finite ∧ t ⊆ Alg_100 ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ t, σ a = a) →
    ∀ p p' p₁ p₁', R p p' → FilteredMatrixExpansion S.X S.θ σ p p₁ → FilteredMatrixExpansion S'.X S'.θ σ p' p₁' → R p₁ p₁' := by
  obtain ⟨𝓡, r1, r2⟩ := cl
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset 𝓡).1 (IsNoetherian.noetherian (Ideal.span 𝓡))
  refine ⟨⋃ f ∈ s, (fun m => f.coeff m) '' f.support, s.finite_toSet.biUnion fun f _ => f.support.finite_toSet.image _, ?_, ?_⟩
  · exact Set.iUnion₂_subset fun f u => Set.image_subset_iff.2 fun m _ => r1 f (s1 u) m
  rintro σ hσ p p' p₁ p₁' h ⟨a1, a2, c, c0, e⟩ ⟨evr_100, blm_100, c', h_loc_2249, e'⟩
  refine (r2 p₁ a2 p₁' blm_100 _ _ (inv_ne_zero c0) (inv_ne_zero h_loc_2249)).1 fun f hf => ?_
  rw [e, e', inv_smul_smul₀ c0, inv_smul_smul₀ h_loc_2249]
  refine (show Submodule.span _ (s : Set _) ≤ RingHom.ker (eval _) from Submodule.span_le.2 fun f u => ?_) (s2.le (Submodule.subset_span hf))
  have := congrArg σ ((r2 p a1 p' evr_100 1 1 one_ne_zero one_ne_zero).2 h f (s1 u))
  rw [eval_eq, map_sum, map_zero] at this
  refine (eval_eq _ _).trans (Eq.trans (Finset.sum_congr rfl fun m v => ?_) this)
  rw [map_mul, hσ _ (Set.mem_biUnion u ⟨m, v, rfl⟩), map_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rcases i with i | i <;> simp
theorem exists_theta_addition_numerator {G : Type} [Group G] {H K G₁ : Subgroup G} (h : K ≤ G₁) (f : (H.subgroupOf G₁).FiniteIndex) :
    ∃ T : Set G, T.Finite ∧ ∀ δ ∈ K, ∃ δ' ∈ T, δ' ∈ K ∧ δ'⁻¹ * δ ∈ H := by
  let φ : K → G₁ ⧸ H.subgroupOf G₁ := fun δ => (⟨δ.1, h δ.2⟩ : G₁)
  refine ⟨_, Set.finite_range fun q => (Function.invFun φ q).1, fun δ u => ⟨_, ⟨φ ⟨δ, u⟩, rfl⟩, Subtype.prop _, ?_⟩⟩
  exact Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (Function.invFun_eq (f := φ) ⟨⟨δ, u⟩, rfl⟩))
theorem homogeneous_elimination_comp {κ κ' : Type} {u u' : κ → ℂ} {v v' : κ' → ℂ} (h : HomogeneousEliminationData (fun i : κ × κ' => u i.1 * v i.2) fun i => u' i.1 * v' i.2)
    (a : u' ≠ 0) (b : v' ≠ 0) : HomogeneousEliminationData u u' ∧ HomogeneousEliminationData v v' := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 a
  obtain ⟨j, hj⟩ := Function.ne_iff.1 b
  have e : ∀ i j, u' i * v' j = s * (u i * v j) := fun i j => congrFun e (i, j)
  have z := mul_ne_zero_iff.1 (right_ne_zero_of_mul ((e i j).symm.trans_ne (mul_ne_zero hi hj)))
  exact ⟨⟨s * v j / v' j, div_ne_zero (mul_ne_zero s0 z.2) hj, funext fun k => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, e]; ring⟩,
    ⟨s * u i / u' i, div_ne_zero (mul_ne_zero s0 z.1) hi, funext fun k => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi, mul_comm, e]; ring⟩⟩

variable {g r M : ℕ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r}
def PairedRepresentationBounds (𝔲 : is_admissible_matrix.Sub r) (n : ℕ) (l : B.L r) (x : B.P r) : Prop := lie_subspace_compatible l x ∧ is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ≤ l.1 ∧ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses l.1 x.1 ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.witt_lie_lift 𝔲 x.1) x.1 ∧
  B.E.analytic_sequence_of_auxiliary_hypotheses l.2 (B.image_kernel_factorizations x) ⊆ B.E.analytic_sequence_of_auxiliary_hypotheses (B.E.subobject_of_weighted_submodule (B.image_kernel_factorizations x)) (B.image_kernel_factorizations x) ∧ is_admissible_matrix.dyadic_quadratic_valuation_bound l.1 x.1 + B.E.dyadic_quadratic_valuation_bound l.2 (B.image_kernel_factorizations x) = n
variable (a : EmbeddingWeightHypotheses) (x₀ : LieHeightHypotheses) (height_bound_of_valuation_bounds : hypersurface_action_compatibility)
include a x₀ height_bound_of_valuation_bounds
theorem trdeg_quotient_ker_of_independent_vars {γ : SiegelGeometry.GermExpressionBound (g + r)} (i : is_admissible_matrix.laurent_series_compatible γ) {δ : matrix_transformation_group B.D.n} (d : δ ∈ B.D.norm_kronecker_eq_mul 3) :
    (∀ x ∈ B.X r, aeval_preserves_congruence γ δ x ∈ B.X r ∧ B.E.sd (B.image_kernel_factorizations (aeval_preserves_congruence γ δ x)) = B.E.sd (B.image_kernel_factorizations x)) ∧
    ∀ l : B.L r, ∃ l' : B.L r, (∀ N, PolynomialExpressionBound l N → PolynomialExpressionBound l' N) ∧ ∀ n, ∀ x ∈ B.X r, PairedRepresentationBounds 𝔲 n l x → PairedRepresentationBounds 𝔲 n l' (aeval_preserves_congruence γ δ x) := by
  obtain ⟨η, e, -, t1, t2⟩ := (height_bound_of_valuation_bounds g r B).1 γ i δ d
  refine ⟨fun x h => ⟨(t1 x h).1, by rw [(t1 x h).2]; exact degree_arithmetic_action x₀ e ((B.prod_map_permuted_ratio.2.1 _ _).2 ⟨B.real_bound_of_theta_relations.2.2.2.2.1.1 h.1.2, h.2⟩)⟩, fun l => ?_⟩
  obtain ⟨l', c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := t2 l
  refine ⟨l', curve_point_vanishing_of_fiber_hypotheses, fun n x h ⟨g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration⟩ => ?_⟩
  obtain ⟨-, u1, mem_subfield_of_algebraic_sequence⟩ := is_admissible_matrix.transfer_lie_bounds a.G a.l i c1
  obtain ⟨-, -, triple_sub_one_mul_eq_zero, u4⟩ := mem_subfield_of_algebraic_sequence _ h.1
  have h_loc_20248 := ((is_admissible_matrix.transfer_lie_bounds a.G a.l i (is_admissible_matrix.witt_lift_action_compatible a.G a.l i 𝔲 h.1)).2.2 _ h.1).2.2.1
  obtain ⟨-, v1, v2, v3, -⟩ := lie_compatibility_of_action x₀ e g1.2
  have le_mul_pow_succ_of_div_le := (lie_compatibility_of_action x₀ e (lie_compatible_of_small_range (small_range_sequence_of_det g1.2.1))).2.1
  refine ⟨(integer_ring_criterion_of_saturation x g1).1, u1 _ g2, triple_sub_one_mul_eq_zero.ge.trans ((Set.image_mono lift_compatibility_of_intertwining).trans h_loc_20248.le), ?_, ?_⟩
  · rw [(t1 x h).2, c2, v3, ← v1, ← le_mul_pow_succ_of_div_le]; exact Set.image_mono level_subgroup_of_matrix_and_polynomial
  · rw [(t1 x h).2, c2, v2, ← polynomial_bound_of_joint_filtration]; exact congrArg (· + _) u4
theorem exists_finite_expression_family (pow_100 : uniform_finite_valuation_pair_cover) (group_action_of_lie_data : polynomial_analytic_regularity) {𝒯} (combine_algebra_blocks : is_admissible_matrix.ThetaMonodromyCriterion g r M 𝒯) (M0 : 0 < M) (N : ℕ) : ∃ 𝒩 : Set (B.L r), 𝒩.Finite ∧
    ∀ n l, ∀ x ∈ B.X r, PairedRepresentationBounds 𝔲 n l x → PolynomialExpressionBound l N → ∃ l' ∈ 𝒩, ∃ z ∈ mem_of_iterate_smul_relation M {x}, PairedRepresentationBounds 𝔲 n l' z := by
  obtain ⟨c, F, c0, f, hr⟩ := pow_100 g r B
  choose 𝒩 n1 power_growth_estimate_of_le_pow using fun p : matrix_transformation_group B.E.n × B.D.CompactDomainData => (group_action_of_lie_data g r B).2 p.1 p.2 c N c0
  obtain ⟨G, hG⟩ := combine_algebra_blocks.fin
  obtain ⟨T, t1, t2⟩ := exists_theta_addition_numerator (generated_le_of_subset x₀.lv B.D (one_dvd 3)) ((x₀.idx B.D).1 M M0).2
  choose! τ _ hτ using fun (γ : SiegelGeometry.GermExpressionBound (g + r)) (i : is_admissible_matrix.laurent_series_compatible γ) δ d => (trdeg_quotient_ker_of_independent_vars (𝔲 := 𝔲) (B := B) (δ := δ) a x₀ height_bound_of_valuation_bounds i d).2
  refine ⟨_, ((G.finite_toSet.prod t1).prod (f.biUnion fun p _ => n1 p)).image fun q => τ q.1.1⁻¹ q.1.2⁻¹ q.2, fun n l x h g_of_lefschetz_and_symmetric_operators sz => ?_⟩
  obtain ⟨γ, i, δ, d, p, m, re⟩ := hr x h
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := trdeg_quotient_ker_of_independent_vars (𝔲 := 𝔲) a x₀ height_bound_of_valuation_bounds i d
  obtain ⟨l₁, s1, s2⟩ := mem_subfield_of_algebraic_sequence l
  obtain ⟨g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration⟩ := s2 n x h g_of_lefschetz_and_symmetric_operators
  obtain ⟨l₂, dot_product_singleton_words, evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩ := (power_growth_estimate_of_le_pow p _ _ re (s1 N sz)).2 g1
  obtain ⟨γ', bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := (hG γ i).2
  obtain ⟨δ', definable_exists_finite_coefficient_data, normal_level_polynomial_bound, definable_determinant_product_equations⟩ := t2 δ d
  have i' := is_admissible_matrix.admissible_inv a.l definable_formula_exists_arrays
  refine ⟨_, ⟨((γ', δ'), l₂), ⟨⟨bracket_quadratic_form_le, definable_exists_finite_coefficient_data⟩, Set.mem_biUnion m dot_product_singleton_words⟩, rfl⟩, _, ⟨_, eva_104, _, definable_determinant_product_equations, x, rfl, (paired_matrix_action_mul a i i' _ _ h).symm⟩,
    hτ _ i' _ (inv_mem normal_level_polynomial_bound) l₂ n _ (u1 x h).1 ⟨def_100, auxiliary_height_bound _ g2, par_102.le.trans lift_compatibility_of_intertwining, by rw [blm_100]; exact level_subgroup_of_matrix_and_polynomial, ?_⟩⟩
  rw [blm_100, ← polynomial_bound_of_joint_filtration, le_antisymm (is_admissible_matrix.dyadic_bound_mono evr_100 _) ((is_admissible_matrix.compatible_lie_subspaces a.l g1.1 def_100.1 par_102.ge).trans (is_admissible_matrix.dyadic_bound_mono inf_le_right _))]

omit height_bound_of_valuation_bounds in
set_option maxHeartbeats 800000 in
theorem conjugate_order_of_bounded_features (weighted_monomial_mem : fib_100.tagged_matrix_inverse_separation_condition) (proj_comp_smul_add : lie_matrix_subgroup.modular_matrix_condition_3) : analytic_relation_of_even_theta_bounds := by
  classical
  intro exists_alg_equiv_of_fixed_values height_bound_of_valuation_bounds pow_100 l1 group_action_of_lie_data exi_136 al mk sl S g
  refine ThresholdIndexedPath.mono (ThresholdIndexedPath.eve_100 (ThresholdIndexedPath.eve_100 (al g) (mk S g)) (ThresholdIndexedPath.eve_100 (sl S g) (ThresholdIndexedPath.eve_100 (a.b.analytic_number_field_condition g) (a.b.module_compatibility g)))) ?_
  rintro M M0 ⟨⟨al, mk⟩, sl, ⟨c₀, 𝒯, hg⟩, am⟩ h3 f b
  have bs := fun D => (S.C D).base M M0 h3
  have L := (l1 g b.r b.B).2
  have ad := fun (b : FiniteRelationWitnesses g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have h_loc_16484 : ∀ (b : FiniteRelationWitnesses g M), ∀ x ∈ b.B.X b.r, (f b).map_aeval_eq_zero_of_ker_le.sd x + finrank ℚ b.𝔲 = dyadic_quadratic_valuation_bound (witt_lie_lift b.𝔲 x) x := fun b x hx =>
    (al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _).1 _ x (((l1 g b.r b.B).2 _ x).1 (ad b x hx)).1 le_sup_right).2
  have inv : ∀ (b : FiniteRelationWitnesses g M), ∀ p ∈ b.B.X b.r, ∀ x ∈ mem_of_iterate_smul_relation M {p}, x ∈ b.B.X b.r ∧ dyadic_quadratic_valuation_bound (witt_lie_lift b.𝔲 x) x = dyadic_quadratic_valuation_bound (witt_lie_lift b.𝔲 p) p ∧
      is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift b.𝔲 x.1) x.1 = is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift b.𝔲 p.1) p.1 ∧ b.B.E.sd (b.B.image_kernel_factorizations x) = b.B.E.sd (b.B.image_kernel_factorizations p) ∧
      b.B.D.sd x.2 = b.B.D.sd p.2 ∧ ∀ c, b.OrthogonalIdempotentDecomposition c p → b.OrthogonalIdempotentDecomposition c x := by
    rintro b p hp _ ⟨γ, u, δ, v, p₀, e, rfl⟩
    rw [show p₀ = p from e]
    have i := is_admissible_matrix.germ_computable_of_mem a.l u
    have d := generated_le_of_subset x₀.lv _ h3 v
    have t := (trdeg_quotient_ker_of_independent_vars (𝔲 := b.𝔲) a x₀ height_bound_of_valuation_bounds i d).1 p hp
    exact ⟨t.1, (congruence_preserves_membership height_bound_of_valuation_bounds l1 b.𝒟.symm i d hp).2.2, ((is_admissible_matrix.transfer_lie_bounds a.G a.l i (is_admissible_matrix.witt_lift_action_compatible a.G a.l i _ hp.1)).2.2 _ hp.1).2.2.2, t.2,
      degree_arithmetic_action x₀ (((x₀.lv _ 3).1 δ).1 d).1 hp.2, fun c => Or.imp (bounded_period_arithmetic_action a b.𝒟.symm i) (projective_point_field_arithmetic_action_1 x₀ proj_comp_smul_add d)⟩
  have commuting_span_involution_bound : ∀ (b : FiniteRelationWitnesses g M) (σ : ℂ ≃+* ℂ) p p₁, σ (SiegelGeometry.ex (1 / (2 * M ^ 2))) = SiegelGeometry.ex (1 / (2 * M ^ 2)) → σ ((S.C b.B.D).ζ M) = (S.C b.B.D).ζ M →
      FilteredMatrixExpansion (b.B.X b.r) (b.θ S) σ p p₁ → is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift b.𝔲 p₁.1) p₁.1 = is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift b.𝔲 p.1) p.1 ∧ b.B.D.sd p₁.2 = b.B.D.sd p.2 := by
    rintro b σ p p₁ map_zeta_ratio_inv_action determinant_product_equations_of_fintype ⟨h1, h2, h⟩
    obtain ⟨u, v⟩ := homogeneous_elimination_comp (u := fun i => σ (b.𝒟.θ p.1 i)) (v := fun i => σ ((S.C b.B.D).θ M p.2 i))
      (by simp only [exists_generators_with_coordinate_ratios, map_mul] at h; exact h) (b.𝒟.eval_ne_zero_iff_eventually h2.1) ((bs _).1.model.ne _ h2.2)
    have e1 := (((a.G.f.finite_place_chordal_laws _ _ _ _ _ _ _ _ _ b.𝒟.model (am _ _ b.𝒟).1).2.2 σ map_zeta_ratio_inv_action).2 _ _ ⟨h1.1, h2.1, u⟩).1
    have e2 := is_admissible_matrix.dist_le_of_observable_family_close.finrank_eq_lift_bound a.l (D := b.𝒟) (am _ _ _) h1.1
    have spe_100 := is_admissible_matrix.dist_le_of_observable_family_close.finrank_eq_lift_bound a.l (D := b.𝒟) (am _ _ _) h2.1
    obtain ⟨x1, deformed_anticommutator⟩ := (S.C b.B.D).ex M σ M0 h3 determinant_product_equations_of_fintype
    obtain ⟨y, w, m1, dot_product_singleton_words⟩ := x1 _ h1.2
    obtain ⟨-, mixed_anticommutator_eq_scaled_delta, s, s0, y2⟩ := deformed_anticommutator _ _ _ m1 dot_product_singleton_words
    obtain ⟨s', h_loc_22890, h_le_4472⟩ := v
    obtain ⟨δ, d, e⟩ := ((bs _).1.sep y mixed_anticommutator_eq_scaled_delta _ h2.2).1 ⟨s' * s⁻¹, mul_ne_zero h_loc_22890 (inv_ne_zero s0), by
      rw [y2, h_le_4472, mul_smul, inv_smul_smul₀ s0]⟩
    exact ⟨spe_100.symm.trans ((congrArg (· + _) e1).trans e2), by rw [e, degree_arithmetic_action x₀ (((x₀.lv _ M).1 δ).1 d).1 mixed_anticommutator_eq_scaled_delta, (exists_alg_equiv_of_fixed_values S _ σ _ _ _ m1).1]⟩
  let J := {l : b.B.L b.r × ℕ // ∃ x, PairedRepresentationBounds b.𝔲 l.2 l.1 x}
  choose x₁ hx₁ using fun j : J => j.2
  choose 𝔮 h_arg_4013 admissible_subobject analytic_matrix_bounds t E' e' h s1 s2 R mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos using fun j : J => sl h3 f b _ _ (hx₁ j).1 (hx₁ j).2.1
  let G := fun (j : J) (p : b.B.P b.r) (p' : (b.B.up (h j)).P b.r) => p ∈ b.B.X b.r ∧ p' ∈ (b.B.up (h j)).X b.r ∧
    ∃ x ∈ mem_of_iterate_smul_relation M {p}, ∃ x' ∈ mem_of_iterate_smul_relation (B := b.B.up (h j)) M {p'}, EvenHeightInequalities j.1.1 (h_arg_4013 j) (t j) x x' ∧ PairedRepresentationBounds b.𝔲 j.1.2 j.1.1 x
  have exists_linear_retraction_1 : ∀ (j : J), ∀ p ∈ b.B.X b.r, ∀ x ∈ mem_of_iterate_smul_relation M {p}, PairedRepresentationBounds b.𝔲 j.1.2 j.1.1 x → ∃ p', G j p p' := fun j p hp x u v =>
    let ⟨x', w⟩ := (s2 j x v.1).2.2
    ⟨x', hp, ⟨w.2.1.1, w.2.2.2.1.1⟩, x, u, x', mem_orbit_closure_of_mem rfl, w, v⟩
  have symmetric_shear_conjugation : ∀ p ∈ b.B.X b.r, PairedRepresentationBounds b.𝔲 (finrank ℚ b.𝔲) (is_admissible_matrix.bounded_doubled_coordinates g b.𝔲, ⊥) p := fun p hp => by
    have n := ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm p hp).2.1
    have e := finrank_residue_inf_plane n.2
    have z : finrank ℝ ↥(derivation_residue_set (⊥ : RootCorootAxioms b.B.E.n) ⊓ b.B.E.pp (b.B.image_kernel_factorizations p)) ≤ 0 :=
      (Submodule.finrank_mono inf_le_left).trans (real_span_finrank_eq_rational.trans (finrank_bot _ _)).le
    have m := (((a.l.module_condition_1 g b.r).2.2 _ hp.1).2.2.2.2.2 _ b.𝒟.symm).2.2.1
    exact ⟨n, le_rfl, is_admissible_matrix.auxiliary_set_mono le_sup_right _, analytic_locus_mono bot_le, by dsimp only at e ⊢; omega⟩
  obtain ⟨p₀, hp₀⟩ := ((f b).spec.sub _ (f b).spec.top).1.2.1
  refine ⟨J, _, R, G, fun j => j.1.2, finrank ℂ (SiegelGeometry.WittCoordinateLift (g + b.r)) + finrank ℝ (complex_coordinate_condition b.B.E.n ℝ),
    ⟨⟨(_, _), p₀, symmetric_shear_conjugation p₀ hp₀⟩, fun p hp => exists_linear_retraction_1 _ p hp p (mem_orbit_closure_of_mem rfl) (symmetric_shear_conjugation p hp)⟩, fun j => ⟨?_, ?_, ?_, fun c => ?_⟩⟩
  · exact (hx₁ j).2.2.2.2.ge.trans (add_le_add (Submodule.finrank_le _) ((Nat.div_le_self _ _).trans (Submodule.finrank_le _)))
  · rintro p p' ⟨hp, hp', x, u, x', v, w, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, -⟩
    refine ⟨(determinant_product_equations_of_pos j p hp p' hp').2 ⟨x, u, x', v, w⟩, ?_⟩
    obtain ⟨frame_residual, mixed_anticommutator_eq_scaled_delta, -⟩ := inv b p hp x u
    have y2 : dyadic_quadratic_valuation_bound (witt_lie_lift (admissible_subobject j) x') x' = dyadic_quadratic_valuation_bound (witt_lie_lift (admissible_subobject j) p') p' := (inv ⟨_, _, analytic_matrix_bounds j, b.B.up (h j)⟩ p' hp' x' v).2.1
    have h_le_4472 : _ + finrank ℚ (admissible_subobject j) = dyadic_quadratic_valuation_bound (witt_lie_lift (admissible_subobject j) p') p' := h_loc_16484 ⟨_, _, analytic_matrix_bounds j, b.B.up (h j)⟩ p' hp'
    have distinguished_value_2 := h_loc_16484 b p hp
    have h_loc_9460 := (exi_136 g b.r b.B _ _ (h j) _ _ _ b.𝔲 _ _ x x' (s1 j) g2 (s2 j x g1).1 w).1
    have h_loc_14151 := (((L _ x).2 g1).2.2.2 _ ((L _ x).1 (ad b x frame_residual)).1).2.2.2.1 fun z q => ⟨lift_compatibility_of_intertwining q.1, level_subgroup_of_matrix_and_polynomial q.2⟩
    have h_loc_15686 := (s2 j x g1).2.1
    have h_le_2392 := mul_vec_eq_zero_of_det_ne_zero j
    show (f ⟨_, _, analytic_matrix_bounds j, b.B.up (h j)⟩).map_aeval_eq_zero_of_ker_le.sd p' + (R j).lam ≤ (f b).map_aeval_eq_zero_of_ker_le.sd p
    omega
  · obtain ⟨t₁, t1, t2, matrix_submodule_bound_combined⟩ := exists_bihomogeneous_relations (R j).cl
    obtain ⟨ζ, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := mk b.r b.𝔲 b.𝒟 h3 b.B
    obtain ⟨ξ, unit_equation_ratio_height_le, four_tuple_coordinates⟩ := exists_primitive_residue_multiple ((((t1.insert ζ).insert (SiegelGeometry.ex (1 / (2 * M ^ 2)))).insert ((S.C b.B.D).ζ M)).insert ((S.C b.B.E).ζ M))
      (Set.insert_subset (is_admissible_matrix.mem_algebraic_numbers_iff_1.2 (bs _).2) (Set.insert_subset (is_admissible_matrix.mem_algebraic_numbers_iff_1.2 (bs _).2)
        (Set.insert_subset (is_admissible_matrix.exp_inv_twice_square_mem_algebraic_numbers M0) (Set.insert_subset (is_admissible_matrix.mem_algebraic_numbers_iff_1.2 map_zeta_ratio_inv_action) t2))))
    refine ⟨ξ, unit_equation_ratio_height_le, ?_⟩
    rintro σ hσ p p' p₁ p₁' ⟨hp, hp', x, u, x', v, w, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration⟩ c1 c2
    have h_loc_6351 := four_tuple_coordinates σ hσ
    simp only [Set.forall_mem_insert] at h_loc_6351
    obtain ⟨h_le_5733, h_loc_19342, h_loc_17138, h_loc_13042, h_loc_6351⟩ := h_loc_6351
    obtain ⟨y, u', y', v', w'⟩ := (determinant_product_equations_of_pos j _ c1.2.1 _ c2.2.1).1 (matrix_submodule_bound_combined σ h_loc_6351 _ _ _ _ ((determinant_product_equations_of_pos j p hp p' hp').2 ⟨x, u, x', v, w⟩) c1 c2)
    refine ⟨c1.2.1, c2.2.1, y, u', y', v', w', w'.1, g2, ?_⟩
    obtain ⟨a0, -, a1, a2, -⟩ := inv b p hp x u
    obtain ⟨exi_122, -, evr_100, blm_100, -⟩ := inv b p₁ c1.2.1 y u'
    obtain ⟨-, -, a3 : is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift (admissible_subobject j) x'.1) x'.1 = is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift (admissible_subobject j) p'.1) p'.1, -, le_one_sub_inv_mul : b.B.E.sd x'.2 = b.B.E.sd p'.2, -⟩ :=
      inv ⟨_, _, analytic_matrix_bounds j, b.B.up (h j)⟩ p' hp' x' v
    obtain ⟨-, -, def_100 : is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift (admissible_subobject j) y'.1) y'.1 = is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift (admissible_subobject j) p₁'.1) p₁'.1, -, par_102 : b.B.E.sd y'.2 = b.B.E.sd p₁'.2, -⟩ :=
      inv ⟨_, _, analytic_matrix_bounds j, b.B.up (h j)⟩ p₁' c2.2.1 y' v'
    have d1 := (commuting_span_involution_bound b σ _ _ h_loc_17138 h_loc_19342 c1).1
    obtain ⟨d2 : is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift (admissible_subobject j) p₁'.1) p₁'.1 = is_admissible_matrix.dyadic_quadratic_valuation_bound (is_admissible_matrix.witt_lie_lift (admissible_subobject j) p'.1) p'.1, d3 : b.B.E.sd p₁'.2 = b.B.E.sd p'.2⟩ :=
      commuting_span_involution_bound ⟨_, _, analytic_matrix_bounds j, b.B.up (h j)⟩ σ _ _ h_loc_17138 h_le_5733 c2
    obtain ⟨m, hm⟩ := (determinant_product_equations_of_fintype σ h_loc_13042 p hp).2 _ c1
    have analytic_complexity_bound := (exists_alg_equiv_of_fixed_values S _ σ _ _ _ hm).1
    obtain ⟨e1, e2, -⟩ := a.l.modular_compatibility_1 g b.r _ _ _ b.𝔲 _ _ _ (s1 j) g2 (s2 j x g1).1 w.2.1 w.2.2.1
    obtain ⟨spe_100, finite_prime_condition_of_max_valuation_diff, -⟩ := a.l.modular_compatibility_1 g b.r _ _ _ b.𝔲 _ _ _ (s1 j) g2 (s2 j y w'.1).1 w'.2.1 w'.2.2.1
    have integral_polynomial_hypothesis_of_aux_conditions := (s2 j x g1).1.twice_valuation_bound_eq_lift_add_finrank a.l (s2 j y w'.1).1
    have eval_zero_combination_eq_sq := w.2.2.1.twice_valuation_bound_eq_lift_add_finrank a.l w'.2.2.1
    have h_loc_14860 : _ ≤ is_admissible_matrix.dyadic_quadratic_valuation_bound (_ ⊓ is_admissible_matrix.witt_lie_lift b.𝔲 x.1) x.1 := is_admissible_matrix.compatible_lie_subspaces a.l g1.1 ((ad b x a0).1.exists_spanning_field_generators a.l) lift_compatibility_of_intertwining
    have f1 := (exi_136 g b.r b.B _ _ (h j) _ _ _ b.𝔲 _ _ x x' (s1 j) g2 (s2 j x g1).1 w).2.1
    have f2 := (exi_136 g b.r b.B _ _ (h j) _ _ _ b.𝔲 _ _ y y' (s1 j) g2 (s2 j y w'.1).1 w').2.1
    have map_ring_bifiltration_exp_mul_exp := dyadic_bound_le_inf x₀ g1.2 (lie_compatible_of_small_range (small_range_sequence_of_det g1.2.1)) level_subgroup_of_matrix_and_polynomial
    have lie_bracket_matrix_intertwine := valuation_bound_le_of_compatible g1.2 w'.1.2.1
    have bracket_eq_zero_of_fixed := valuation_bound_le_of_compatible w'.1.2 g1.2.1
    exact ⟨((a.l.analytic_continuity_2 g b.r _ _ w'.1.1).2.2.2.1 (is_admissible_matrix.witt_lie_lift b.𝔲 y.1) ((ad b y exi_122).1.exists_spanning_field_generators a.l)).2.2.2.1.2 (by omega),
      auxiliary_family_mono x₀ w'.1.2 (lie_compatible_of_small_range (small_range_sequence_of_det w'.1.2.1)) (by omega), by omega⟩
  · obtain ⟨N, n1, power_growth_estimate_of_le_pow⟩ := (group_action_of_lie_data g b.r b.B).1 _ _ (hx₁ j).1
    obtain ⟨N₁, h1⟩ := admissible_small_range_transform a g b.r N c
    obtain ⟨N₂, h2⟩ := fiber_pair_of_auxiliary x₀ proj_comp_smul_add weighted_monomial_mem b.B.E N c
    obtain ⟨𝒩, f1, f2⟩ := exists_finite_expression_family (𝔲 := b.𝔲) (B := b.B) a x₀ height_bound_of_valuation_bounds pow_100 group_action_of_lie_data (a.b.adm_100 g b.r M c₀ 𝒯 hg) M0 (N + N₁ + N₂)
    have h_loc_15785 : {j : J | j.1 ∈ 𝒩 ×ˢ Set.Iic (finrank ℂ (SiegelGeometry.WittCoordinateLift (g + b.r)) + finrank ℝ (complex_coordinate_condition b.B.E.n ℝ))}.Finite :=
      (f1.prod (Set.finite_Iic _)).preimage Subtype.val_injective.injOn
    refine ⟨h_loc_15785.toFinset, ?_⟩
    rintro p p' ⟨hp, hp', x, u, x', v, w, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration⟩ id
    obtain ⟨n, l, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ : ∃ n l, j.1.2 < n ∧ PairedRepresentationBounds b.𝔲 n l x ∧ PolynomialExpressionBound l (N + N₁ + N₂) := by
      rcases (inv ⟨_, _, analytic_matrix_bounds j, b.B.up (h j)⟩ p' hp' x' v).2.2.2.2.2 c id with i | i
      · obtain ⟨𝔪, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, core_condition_22⟩ := h1 _ _ _ _ _ _ _ b.𝒟.symm (analytic_matrix_bounds j).symm (s1 j) g2 (s2 j x g1).1 g1.1 w.2.1 w.2.2.1 lift_compatibility_of_intertwining n1 i
        exact ⟨_, (𝔪, j.1.1.2), by dsimp only; omega, ⟨⟨m1, g1.2⟩, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, level_subgroup_of_matrix_and_polynomial, rfl⟩, is_admissible_matrix.homogeneous_bound_prod_pow core_condition_22 (by omega),
          power_growth_estimate_of_le_pow.imp fun _ q => ⟨by omega, q.2⟩⟩
      · obtain ⟨V, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := h2 _ _ _ _ g1.2 level_subgroup_of_matrix_and_polynomial w.2.2.2.1 w.2.2.2.2 power_growth_estimate_of_le_pow i
        exact ⟨_, (j.1.1.1, V), by dsimp only; omega, ⟨⟨g1.1, m1⟩, g2, lift_compatibility_of_intertwining, dot_product_singleton_words, rfl⟩, is_admissible_matrix.homogeneous_bound_prod_pow n1 (by omega),
          number_field_polynomial_data_2.imp fun _ q => ⟨by omega, q.2⟩⟩
    obtain ⟨l', m1, z, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := f2 n l x (inv b p hp x u).1 mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    exact ⟨⟨(l', n), z, ad_cube_apply_eq_ad_apply⟩, h_loc_15785.mem_toFinset.2 ⟨m1, ad_cube_apply_eq_ad_apply.2.2.2.2.ge.trans (add_le_add (Submodule.finrank_le _)
      ((Nat.div_le_self _ _).trans (Submodule.finrank_le _)))⟩, shifted_commutator_sandwich_eq_zero, exists_linear_retraction_1 ⟨(l', n), z, ad_cube_apply_eq_ad_apply⟩ p hp z
        (relation_closure_subset a (Set.singleton_subset_iff.2 hp) (orbit_locus_mono (Set.singleton_subset_iff.2 u) dot_product_singleton_words)) ad_cube_apply_eq_ad_apply⟩
end ArithmeticMatrix
