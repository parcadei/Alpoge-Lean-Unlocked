import P.ExistsIntermediateFieldDescent_M42255
import P.FgAdjoinAndIsTranscendenceBasis_M15935
import P.ExistsUniformValuationBoundOfIsAlgebra_M38006
import P.GeneratedLeOfSubset_M15673
import P.ExistsBoundedAnnihilatorOfAeval_M13361
import P.EqOfBottomSequence_M29069
import P.NormalizedWeightCoordinates_M11044
import P.BlockMatrixPosDef_M04731

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.B
open finite_scale_index hiding mem_of_iterate_smul_relation
open ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation Function
open SiegelGeometry.F (exists_valuation_comparison_family)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r j M M' : ℕ} {B : PeriodDomainRepresentation g} {κ κ' : Type} [Fintype κ] [Fintype κ'] {θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ} {l : B.L r} {x z w : B.P r}

theorem countable_rational_submodules (V : Type) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] [Countable V] : Countable (Submodule ℚ V) :=
  Surjective.countable (show Surjective fun s : Finset V => Submodule.span ℚ (s : Set V) from fun U => IsNoetherian.noetherian U)
theorem level_set_countable : Countable (B.L r) :=
  have : Countable (SiegelGeometry.upper_half_plane_relation (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have := countable_rational_submodules (SiegelGeometry.upper_half_plane_relation (g + r) ℚ)
  have : Countable (SiegelGeometry.Lie (g + r)) := LieSubalgebra.toSubmodule_injective.countable
  have := countable_rational_submodules (complex_coordinate_condition B.E.n ℚ)
  inferInstance
theorem singleton_orbit_countable (x : B.P r) : (mem_of_iterate_smul_relation M {x}).Countable := by
  have : Countable (transform_compatible B.D.n ℤ) := inferInstanceAs (Countable (Fin B.D.n → Fin B.D.n → ℤ))
  have : Countable (matrix_transformation_group B.D.n) := Units.val_injective.countable
  have : Countable (SiegelGeometry.upper_half_plane_relation (g + r) ℤ) := inferInstanceAs (Countable (SiegelGeometry.power_series_order_ideal (g + r) → SiegelGeometry.power_series_order_ideal (g + r) → ℤ))
  have : Countable (SiegelGeometry.GermExpressionBound (g + r)) := Subtype.countable
  refine (Set.countable_range fun c : SiegelGeometry.GermExpressionBound (g + r) × matrix_transformation_group B.D.n => aeval_preserves_congruence c.1 c.2 x).mono ?_
  rintro _ ⟨γ, -, δ, -, _, rfl, rfl⟩
  exact ⟨(γ, δ), rfl⟩
theorem auxiliary_polynomial_substitution_1 : is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting (⊥ : is_admissible_matrix.Sub r) := fun _ u => (Submodule.mem_bot ℚ).1 u ▸ Matrix.isSymm_zero
theorem exists_eventual_simultaneous_approximation (𝔩 : SiegelGeometry.Lie (g + r)) : is_admissible_matrix.bounded_doubled_coordinates g ⊥ ≤ 𝔩 :=
  LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; simp [(Submodule.mem_bot ℚ).1 h])
open fib_100.BoundedMatrixComparison PolynomialMethods.U in
theorem block_adjoint_arithmetic_action (lv : F.CanonicalHeights_1) (D : IsHypersurfacePresentation) : ∀ j (E : IsHypersurfacePresentation) (e : Fin j × Fin D.n ≃ Fin E.n), ProjectivePolynomial.TupleClosureAxioms e → ∀ δ : Fin j → matrix_transformation_group D.n,
    (∀ i, δ i ∈ D.norm_kronecker_eq_mul 3) → ∃ η ∈ E.norm_kronecker_eq_mul 3, ∀ p, arithmeticAction_1 η (ProjectivePolynomial.block_diagonal_adjoint e p) = ProjectivePolynomial.block_diagonal_adjoint e fun i => arithmeticAction_1 (δ i) (p i)
  | 0, _, e, _, _, _ => ⟨1, one_mem _, fun _ => funext fun k => (e.symm k).1.elim0⟩
  | j + 1, E', e', h', δ, m => by
    obtain ⟨E, e, h⟩ := ProjectivePolynomial.exists_uniform_valuation_bound_of_is_algebraic D j
    obtain ⟨η, u, v⟩ := block_adjoint_arithmetic_action lv D j E e h (Fin.tail δ) fun _ => m _
    refine ⟨_, (mem_block_group_iff (h.prod_map_permuted_ratio.2 h') lv dvd_rfl _).2 ⟨_, m 0, η, u, rfl⟩, fun p => ?_⟩
    rw [ProjectivePolynomial.block_diagonal_eq_head_tail e, ProjectivePolynomial.block_diagonal_eq_head_tail e, arithmetic_action_block_sum, v]; rfl

variable (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (t : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3)
include a
theorem block_projection_arithmetic_action : ∀ j (γ : Fin j → SiegelGeometry.GermExpressionBound (g + r)), (∀ i, is_admissible_matrix.laurent_series_compatible (γ i)) → ∃ η : SiegelGeometry.GermExpressionBound (g * j + r * j), is_admissible_matrix.laurent_series_compatible η ∧
    ∀ p, (∀ i, p i ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r) → SiegelGeometry.arithmeticAction_1 η.1 (is_admissible_matrix.period_block_projection.block_diagonal_adjoint j p) = is_admissible_matrix.period_block_projection.block_diagonal_adjoint j fun i => SiegelGeometry.arithmeticAction_1 (γ i).1 (p i)
  | 0, _, _ => ⟨1, is_admissible_matrix.germ_computable_of_mem (M := 1) a.l (one_mem _), fun _ _ => Matrix.ext fun i => i.elim0⟩
  | j + 1, γ, m => by
    obtain ⟨η, u, v⟩ := block_projection_arithmetic_action j (Fin.init γ) fun _ => m _
    obtain ⟨δ, s, -, q⟩ := (a.l.analytic_continuity_1 (g * j) (r * j) g r).2.1 η _ u (m (Fin.last j))
    exact ⟨δ, s, fun p h => (q _ (is_admissible_matrix.period_block_projection.block_matrix_pos_def j (Fin.init p) fun _ => h _) _ (h _)).trans
      (congrArg (is_admissible_matrix.polynomial_sum_bound · _) (v _ fun _ => h _))⟩
theorem orbit_membership_symm (h : x ∈ B.X r) (u : z ∈ mem_of_iterate_smul_relation M {x}) : x ∈ mem_of_iterate_smul_relation M {z} := by
  obtain ⟨_, rfl, v, -⟩ := exists_mutual_orbit_representative a (Set.singleton_subset_iff.2 h) u
  exact v
theorem orbit_mem_transitive {W} (h : W ⊆ B.X r) (u : z ∈ mem_of_iterate_smul_relation M W) (v : w ∈ mem_of_iterate_smul_relation M {z}) : w ∈ mem_of_iterate_smul_relation M W :=
  relation_closure_subset a h (orbit_locus_mono (Set.singleton_subset_iff.2 u) v)
theorem analytic_sequence_of_domain_point (h : x ∈ B.X r) : analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g ⊥, ⊥) x = {x} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨is_admissible_matrix.mem_analytic_sequence_of_transform _ h.1, L.image_mem_iff_of_transform h, by simp⟩, fun z u => Prod.ext ?_ ?_⟩
  · refine is_admissible_matrix.exponential_coordinate_list.eq_of_transfer_invariant (a.l.analytic_matrix_condition_20 g r _ u.1.1).1 (a.l.analytic_matrix_condition_20 g r _ h.1).1 (sub_eq_zero.1 ((Submodule.span_le (p := ⊥)).2 ?_ u.1.2))
    rintro _ ⟨A, v, rfl⟩
    rw [(LieSubalgebra.mem_bot A).1 (exists_eventual_simultaneous_approximation ⊥ v)]
    exact Matrix.map_zero _ Rat.cast_zero
  · exact (L.project_tail_blocks _ _).symm.trans ((congrArg (· ∘ (B.e ∘ Sum.inr)) (sub_eq_zero.1 (L.eq_zero_of_mem_bot_residue.le u.2.2))).trans (L.project_tail_blocks _ _))
include l1
omit a in
theorem small_range_witt_lift_bot (h : x ∈ B.X r) : SmallRangeSequence (witt_lie_lift ⊥ x) x := ((l1 g r B).1 ⊥ auxiliary_polynomial_substitution_1 x h).1
omit a in
theorem sequence_subset_and_eq_small_range (h : SmallRangeSequence l x) : lie_subspace_compatible l x ∧ x ∈ analytic_sequence_of_auxiliary_hypotheses l x ∧ analytic_sequence_of_auxiliary_hypotheses l x ⊆ B.X r ∧ analytic_sequence_of_auxiliary_hypotheses l x = {z | SmallRangeSequence l z} :=
  have u := ((l1 g r B).2 l x).1 h
  have v := ((l1 g r B).2 l x).2 u.1
  ⟨u.1, v.1, v.2.1, Set.ext u.2⟩
theorem lift_image_subset (h : SmallRangeSequence l x) : analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift ⊥ x) x ⊆ analytic_sequence_of_auxiliary_hypotheses l x := fun _ u =>
  have s := witt_splitting_of_transform a h (exists_eventual_simultaneous_approximation _)
  ⟨⟨u.1.1, is_admissible_matrix.mem_complexification_mono s.1 u.1.2⟩, L.auxiliary_set_mono s.2 u.2⟩
variable (L : SeparatingLevelCoordinates B r M θ)
include L
theorem orbit_restriction_eq_zero (h : x ∈ B.X r) : SiegelGeometry.F.matrix_domain_condition (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) (mem_of_iterate_smul_relation M {x}) ∧
    SiegelGeometry.F.dim (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) (mem_of_iterate_smul_relation M {x}) = 0 := by
  obtain ⟨-, n, e, -⟩ := (l1 g r B).1 ⊥ auxiliary_polynomial_substitution_1 x h
  have := L.alg _ _ n
  rwa [analytic_sequence_of_domain_point a h, e, finrank_bot] at this
theorem iterate_mem_of_mem (h : x ∈ B.X r) (u : z ∈ mem_of_iterate_smul_relation M {x}) : z ∈ B.X r := is_admissible_matrix.subfield_descent.combine_coordinate_families (orbit_restriction_eq_zero a l1 L h).1.1 u
theorem exists_nsmul_mem_lattice_span {W} (c : SiegelGeometry.F.Closed_1 (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) W) (h : x ∈ W) (u : z ∈ mem_of_iterate_smul_relation M {x}) : z ∈ W := by
  obtain ⟨T, s, rfl⟩ := c
  have m := iterate_mem_of_mem a l1 L h.1 u
  exact ⟨m, fun f v => (is_admissible_matrix.vanishes_iff_of_homogeneous_elimination (s v) ((L.sep x h.1 z m).2 u)).2 (h.2 f v)⟩
theorem exists_chart_containing_subset {W P} (s : SiegelGeometry.F.matrix_domain_condition (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) W) (h : P ⊆ B.X r) (c : W ⊆ mem_of_iterate_smul_relation M P) :
    ∃ z ∈ P, W ⊆ map_aeval_eq_zero_of_ker_le M ⊥ z := by
  obtain ⟨𝒯, local_congruence_of_intertwining⟩ := L.mod
  have := level_set_countable (B := B) (r := r)
  obtain ⟨_, ⟨z, u, rfl⟩, v⟩ := local_approximation_bound.projective_image_closed_family a.G.f.binary_polynomial_1 local_congruence_of_intertwining (𝒞 := map_aeval_eq_zero_of_ker_le M ⊥ '' P) s
    ((Set.countable_range fun l : B.L r => mem_of_iterate_smul_relation M {z | SmallRangeSequence l z}).mono (by
      rintro _ ⟨z, u, rfl⟩
      exact ⟨_, congrArg _ (sequence_subset_and_eq_small_range l1 (small_range_witt_lift_bot l1 (h u))).2.2.2.symm⟩))
    (by rintro _ ⟨z, u, rfl⟩; exact (L.alg _ _ (sequence_subset_and_eq_small_range l1 (small_range_witt_lift_bot l1 (h u))).1).1.1) fun w m => by
      obtain ⟨z, u, -, v⟩ := exists_mutual_orbit_representative a h (c m)
      exact ⟨_, ⟨z, u, rfl⟩, orbit_locus_mono (Set.singleton_subset_iff.2 (sequence_subset_and_eq_small_range l1 (small_range_witt_lift_bot l1 (h u))).2.1) v⟩
  exact ⟨z, u, v⟩
include y t
theorem orbit_chart_mem_intersection (h : x ∈ B.X r) : IsLeast {S | is_subalgebra_orbit_image M ⊥ S ∧ x ∈ S} (map_aeval_eq_zero_of_ker_le M ⊥ x) := by
  refine ⟨⟨⟨_, _, small_range_witt_lift_bot l1 h, exists_eventual_simultaneous_approximation _, rfl⟩, mem_orbit_closure_of_mem (sequence_subset_and_eq_small_range l1 (small_range_witt_lift_bot l1 h)).2.1⟩, ?_⟩
  rintro _ ⟨⟨l, z, o, -, rfl⟩, γ, u, δ, v, w, m, rfl⟩
  obtain ⟨-, -, s, e⟩ := sequence_subset_and_eq_small_range l1 o
  refine (orbit_locus_mono fun p q => ?_).trans (relation_closure_subset a s)
  obtain ⟨p', q', rfl⟩ := (congruence_preserves_membership t l1 auxiliary_polynomial_substitution_1 (is_admissible_matrix.germ_computable_of_mem a.l u) (generated_le_of_subset y.lv _ L.norm_kronecker_eq_mul.2.1 v) (s m)).2.1.ge q
  exact ⟨γ, u, δ, v, p', e.ge ((sequence_subset_and_eq_small_range l1 (e.le m)).2.2.2.le (lift_image_subset a l1 (e.le m) q')), rfl⟩
end ArithmeticAlgebra.B
