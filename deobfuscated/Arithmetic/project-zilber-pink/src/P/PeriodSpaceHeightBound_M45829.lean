import P.ArithmeticCompatibility_M34877
import P.IsAlgebraicOfMulLeSpanPow_M97296
import P.MemOrbitClosureOfMem_M29868

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.has_prescribed_valuation_weights_1
open finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation ArithmeticMatrix.observable_filtration_of_binary_height_bound Matrix
open SiegelGeometry.F (exists_valuation_comparison_family)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : PeriodDomainRepresentation g} {κ : Type} [Fintype κ] {θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ}

theorem auxiliary_polynomial_substitution_1 : is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting (⊥ : is_admissible_matrix.Sub r) := fun S h => by rw [(Submodule.mem_bot ℚ).1 h]; exact isSymm_zero
variable (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (t : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3) (h : SeparatingLevelCoordinates B r M θ)
include a y t l1 h
theorem period_space_height_bound : SiegelGeometry.F.zilber_pink_height_bound_2 (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) (period_function_space_2 M ⊥) := by
  obtain ⟨𝒯, local_congruence_of_intertwining⟩ := h.mod
  have ad_cube_apply_eq_ad_apply := h.norm_kronecker_eq_mul.2.1
  have sum_mul_map_sub_sum : ∀ S, period_function_space_2 M ⊥ S → SiegelGeometry.F.matrix_domain_condition (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) S := by
    rintro _ ⟨l, x, n, -, rfl⟩
    exact (h.alg l x n).1
  clear h
  refine ⟨sum_mul_map_sub_sum, fun W w => ?_⟩
  have differential_lie_comparison_sigma : W ⊆ B.X r := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  obtain ⟨x₁, h₁⟩ := w.2.1
  obtain ⟨𝔭, p1, p2⟩ := (a.l.module_condition_1 g r).2.1
  obtain ⟨_, ⟨⟨l, x, n, u, rfl⟩, sigma_mem_subring⟩, m768693⟩ := (a.G.f.siegel_finiteness _ _ _ _ _ local_congruence_of_intertwining).1.wf {S | period_function_space_2 M ⊥ S ∧ W ⊆ S}
    ⟨_, ⟨(𝔭, ⊤), x₁, ⟨(p2 _ (differential_lie_comparison_sigma h₁).1).1.exists_spanning_field_generators a.l, ArithmeticMatrix.L.image_mem_iff_of_transform (differential_lie_comparison_sigma h₁), fun _ _ _ _ => trivial, fun _ _ => finite_scale_index.L.mem_derivation_residue_set_top⟩,
      fun A h => (p1 A).2 (((l1 g r B).1 ⊥ auxiliary_polynomial_substitution_1 x₁ (differential_lie_comparison_sigma h₁)).2.1.1.2.1 A h), rfl⟩,
      fun v h => mem_orbit_closure_of_mem ⟨(p2 _ (differential_lie_comparison_sigma h₁).1).2.1.ge (differential_lie_comparison_sigma h).1, ArithmeticMatrix.L.image_mem_iff_of_transform (differential_lie_comparison_sigma h), finite_scale_index.L.mem_derivation_residue_set_top⟩⟩ fun S h => (sum_mul_map_sub_sum S h.1).1
  refine ⟨_, ⟨⟨l, x, n, u, rfl⟩, sigma_mem_subring⟩, ?_⟩
  rintro _ ⟨⟨k, z, n', u', rfl⟩, h_arg_12040⟩
  have : Countable (transform_compatible B.D.n ℤ) := inferInstanceAs (Countable (Fin B.D.n → Fin B.D.n → ℤ))
  have : Countable (matrix_transformation_group B.D.n) := Units.val_injective.countable
  have : Countable (SiegelGeometry.upper_half_plane_relation (g + r) ℤ) := inferInstanceAs (Countable (SiegelGeometry.power_series_order_ideal (g + r) → SiegelGeometry.power_series_order_ideal (g + r) → ℤ))
  have : Countable (SiegelGeometry.GermExpressionBound (g + r)) := Subtype.countable
  have exists_minor_with_bounded_coordinates_1 := (((l1 g r B).2 l x).2 n).2.1
  have log_product_ratio_le_matrix_bound := (((l1 g r B).2 k z).2 n').2.1
  have key : ∀ p : is_admissible_matrix.iterated_ratio_analytic_criterion g r M × B.D.norm_kronecker_eq_mul M, (analytic_sequence_of_auxiliary_hypotheses l x ∩ aeval_preserves_congruence p.1.1 p.2.1 '' analytic_sequence_of_auxiliary_hypotheses k z).Nonempty →
      period_function_space_2 M ⊥ (PeriodDomainRepresentation.mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x ∩ aeval_preserves_congruence p.1.1 p.2.1 '' analytic_sequence_of_auxiliary_hypotheses k z)) := fun p ⟨v, h, h'⟩ => by
    obtain ⟨k', m, e, eva_110⟩ := level_three_congruence a y t ad_cube_apply_eq_ad_apply p.1.2 p.2.2 n'
    obtain ⟨a1, a2, -⟩ := (((l1 g r B).2 l x).2 n).2.2.1 v h
    obtain ⟨evr_100, blm_100, -⟩ := (((l1 g r B).2 k' _).2 m).2.2.1 v (e.le h')
    obtain ⟨c1, c2⟩ := ArithmeticMatrix.L.analytic_set_eq_inter a a1 evr_100
    exact ⟨_, v, c1, le_inf u (eva_110 _ u'), by rw [c2, a2, blm_100, e]⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, c⟩ := finite_scale_index.local_approximation_bound.projective_image_closed_family a.G.f.binary_polynomial_1 local_congruence_of_intertwining w ((Set.to_countable
    {p : is_admissible_matrix.iterated_ratio_analytic_criterion g r M × B.D.norm_kronecker_eq_mul M | (analytic_sequence_of_auxiliary_hypotheses l x ∩ aeval_preserves_congruence p.1.1 p.2.1 '' analytic_sequence_of_auxiliary_hypotheses k z).Nonempty}).image
      fun p => PeriodDomainRepresentation.mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x ∩ aeval_preserves_congruence p.1.1 p.2.1 '' analytic_sequence_of_auxiliary_hypotheses k z)) (by rintro _ ⟨p, hp, rfl⟩; exact (sum_mul_map_sub_sum _ (key p hp)).1) fun v wed_100 => by
    obtain ⟨p, hp, o, o'⟩ := exists_mutual_orbit_representative a exists_minor_with_bounded_coordinates_1 (sigma_mem_subring wed_100)
    obtain ⟨γ, h1, δ, h2, q, hq, e⟩ := relation_closure_subset a log_product_ratio_le_matrix_bound (orbit_locus_mono (Set.singleton_subset_iff.2 (h_arg_12040 wed_100)) o)
    have m : p ∈ analytic_sequence_of_auxiliary_hypotheses l x ∩ aeval_preserves_congruence γ δ '' analytic_sequence_of_auxiliary_hypotheses k z := ⟨hp, q, hq, e.symm⟩
    exact ⟨_, ⟨(⟨γ, h1⟩, ⟨δ, h2⟩), ⟨p, m⟩, rfl⟩, orbit_locus_mono (Set.singleton_subset_iff.2 m) o'⟩
  refine Set.Subset.trans (m768693 ⟨key p hp, c⟩ (orbit_locus_mono Set.inter_subset_left)) ((orbit_locus_mono ?_).trans (relation_closure_subset a log_product_ratio_le_matrix_bound))
  rintro _ ⟨-, q, hq, rfl⟩
  exact ⟨_, p.1.2, _, p.2.2, q, hq, rfl⟩
omit y in
theorem top : SiegelGeometry.F.matrix_domain_condition (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) (B.X r) := by
  obtain ⟨𝔭, -, q⟩ := (a.l.module_condition_1 g r).2.1
  obtain ⟨τ, hτ⟩ := (a.G.f.coefficient_norm_1 g).2.2.2
  have m : (_, B.D.y₀) ∈ B.X r := ⟨((a.l.continuous_group_condition g r).2.1 τ hτ 0 0 isSymm_zero).1, mem_connectedComponentIn B.D.mem⟩
  have A : ∀ p ∈ B.X r, SmallRangeSequence (𝔭, ⊤) p := fun p u => ⟨(q p.1 u.1).1, ArithmeticMatrix.L.image_mem_iff_of_transform u, fun _ _ _ _ => trivial, finite_scale_index.L.mem_derivation_residue_set_top⟩
  obtain ⟨n, e⟩ := ((l1 g r B).2 _ _).1 (A _ m)
  have s := (h.alg _ _ n).1
  obtain ⟨T, -, c⟩ := s.1
  rwa [Set.Subset.antisymm (fun _ u => (c.le u).1) fun p u => mem_orbit_closure_of_mem (M := M) ((e p).2 (A p u))] at s
omit y in
theorem orbit_image_height_bound : SiegelGeometry.F.zilber_pink_height_bound_2 (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) (is_subalgebra_orbit_image M ⊥) := by
  obtain ⟨𝒯, local_congruence_of_intertwining⟩ := h.mod
  obtain ⟨L1, L2⟩ := l1 g r B
  have sum_mul_map_sub_sum : ∀ S, is_subalgebra_orbit_image M ⊥ S → SiegelGeometry.F.matrix_domain_condition (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) S := by
    rintro _ ⟨l, x, n, -, rfl⟩
    exact (h.alg l x ((L2 _ _).1 n).1).1
  refine ⟨sum_mul_map_sub_sum, fun W w => ?_⟩
  have differential_lie_comparison_sigma : W ⊆ B.X r := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  have h_exists_141 : ∀ p ∈ W, is_subalgebra_orbit_image M ⊥ (map_aeval_eq_zero_of_ker_le M ⊥ p) := fun p m => ⟨_, p, (L1 ⊥ auxiliary_polynomial_substitution_1 p (differential_lie_comparison_sigma m)).1, le_sup_right, rfl⟩
  have cs : ∀ (E : Type) [AddCommGroup E] [Module ℚ E] [Module.Finite ℚ E] [Countable E], Countable (Submodule ℚ E) := fun E _ _ _ _ =>
    Function.Surjective.countable (f := fun s : Finset E => Submodule.span ℚ (s : Set E)) IsNoetherian.noetherian
  have : Countable (SiegelGeometry.upper_half_plane_relation (g + r) ℚ) := inferInstanceAs (Countable (SiegelGeometry.power_series_order_ideal (g + r) → SiegelGeometry.power_series_order_ideal (g + r) → ℚ))
  have := cs (SiegelGeometry.upper_half_plane_relation (g + r) ℚ)
  have : Countable (SiegelGeometry.Lie (g + r)) := LieSubalgebra.toSubmodule_injective.countable
  have := cs (complex_coordinate_condition B.E.n ℚ)
  have : Countable (B.L r) := inferInstanceAs (Countable (SiegelGeometry.Lie (g + r) × Submodule ℚ (complex_coordinate_condition B.E.n ℚ)))
  obtain ⟨_, ⟨p, m, rfl⟩, c⟩ := finite_scale_index.local_approximation_bound.projective_image_closed_family a.G.f.binary_polynomial_1 local_congruence_of_intertwining w (𝒞 := map_aeval_eq_zero_of_ker_le M ⊥ '' W) ((Set.countable_range
    fun l : B.L r => PeriodDomainRepresentation.mem_of_iterate_smul_relation M {z | SmallRangeSequence l z}).mono (Set.forall_mem_image.2 fun p m =>
      Set.mem_range.2 ⟨witt_lie_lift ⊥ p, congrArg (PeriodDomainRepresentation.mem_of_iterate_smul_relation M) (Set.ext ((L2 _ _).1 (L1 ⊥ auxiliary_polynomial_substitution_1 p (differential_lie_comparison_sigma m)).1).2).symm⟩)) (Set.forall_mem_image.2 fun p m => (sum_mul_map_sub_sum _ (h_exists_141 p m)).1)
    fun p m => ⟨_, ⟨p, m, rfl⟩, mem_orbit_closure_of_mem ((L2 _ _).2 ((L2 _ _).1 (L1 ⊥ auxiliary_polynomial_substitution_1 p (differential_lie_comparison_sigma m)).1).1).1⟩
  refine ⟨_, ⟨h_exists_141 p m, c⟩, ?_⟩
  rintro _ ⟨⟨l, q, k, u, rfl⟩, s⟩
  obtain ⟨l', i, j⟩ := coordinate_algebra_analytic_independence.bounded_double_coordinates a t l1 h.norm_kronecker_eq_mul.2.1 k (s m)
  exact coordinate_algebra_analytic_independence.relation_closure_subset a ((L2 _ _).2 ((L2 _ _).1 k).1).2.1 ((coordinate_algebra_analytic_independence.auxiliary_set_mono (witt_splitting_of_transform a i.1 (j ⊥ u)) p).trans i.2)
end ArithmeticAlgebra.has_prescribed_valuation_weights_1
