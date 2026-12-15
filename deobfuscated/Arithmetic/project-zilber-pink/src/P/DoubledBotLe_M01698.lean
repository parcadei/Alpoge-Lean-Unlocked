import P.SumVanishesIffOnUniquenessSets_M85025
import P.GeneratedLeOfSubset_M15673
import P.MemOrbitClosureOfMem_M29868
import P.EqOfBottomSequence_M29069

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.DominatesAckermann
open Matrix finite_scale_index ArithmeticMatrix Set
open ArithmeticMatrix.PeriodDomainRepresentation (SmallRangeSequence lie_subspace_compatible analytic_sequence_of_auxiliary_hypotheses witt_lie_lift is_subalgebra_orbit_image exists_generators_with_coordinate_ratios)
open is_admissible_matrix.subfield_descent (combine_coordinate_families mem_of_closed_of_elimination homogeneous_elimination_refl)
open SiegelGeometry.F (exists_valuation_comparison_family)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {n g r M : ℕ} {D : ApproximateRootTranslations n} {μ₀ : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r}
theorem doubled_bot_le (𝔥 : SiegelGeometry.Lie (g + r)) : is_admissible_matrix.bounded_doubled_coordinates g ⊥ ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, h, rfl⟩
  rw [(Submodule.mem_bot ℚ).1 h]; simp)
theorem bottom_orthogonal_splitting : is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting (⊥ : is_admissible_matrix.Sub r) := fun S h => by rw [(Submodule.mem_bot ℚ).1 h]; exact isSymm_zero
def tagged_preservation_bot (e : TaggedMatrixPreservation D μ₀ r B 𝔲) : TaggedMatrixPreservation D.box_parametrization_bot μ₀ r B ⊥ := ⟨e.ρ, e.α, e.σ, ⟨bottom_orthogonal_splitting, fun A => ⟨fun h => ⟨0, zero_mem _,
  ((LieSubalgebra.mem_bot _).1 (doubled_bot_le ⊥ h)).trans (map_zero _).symm⟩, fun ⟨x, u, h⟩ => by
    rw [h, show x = 0 from u, map_zero]; exact zero_mem _⟩⟩, e.exists_integral_commutator_expansion, e.inj, e.pt, e.col, e.exists_kernel_vector_or_bounded_multiplier⟩

variable {κ : Type} [Fintype κ] {θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ}
theorem sound (a : EmbeddingWeightHypotheses) (t : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3) (lm : SeparatingLevelCoordinates B r M θ) : SiegelGeometry.F.zilber_pink_height_bound_2 (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) (is_subalgebra_orbit_image M ⊥) := by
  obtain ⟨𝒯, dyadic_quadratic_valuation_bound⟩ := lm.mod
  obtain ⟨L1, L2⟩ := l1 g r B
  have := @ArithmeticMatrix.RationalBoxApproximation.lie_102
  have : Countable (SiegelGeometry.upper_half_plane_relation (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have : Countable (SiegelGeometry.Lie (g + r)) := (Function.Surjective.countable (f := fun s : Finset (SiegelGeometry.upper_half_plane_relation (g + r) ℚ) =>
    LieSubalgebra.lieSpan ℚ _ (Submodule.span ℚ (s : Set (SiegelGeometry.upper_half_plane_relation (g + r) ℚ)))) fun U => (IsNoetherian.noetherian U.toSubmodule).imp
      fun s h => by simp only [h]; exact U.lieSpan_eq)
  refine differential_continuity_condition.ControlledDifferentialFactorization.exists_local_analytic_factorization (fun V v _ => finite_scale_index.local_approximation_bound.projective_image_closed_family a.G.f.binary_polynomial_1 dyadic_quadratic_valuation_bound v) ((countable_range fun l : B.L r => PeriodDomainRepresentation.mem_of_iterate_smul_relation M {z | SmallRangeSequence l z}).mono ?_) ?_
    fun p u => have w := (L1 ⊥ bottom_orthogonal_splitting p u).1; ⟨_, ⟨⟨_, p, w, doubled_bot_le _, rfl⟩, ArithmeticMatrix.mem_orbit_closure_of_mem ((((L2 _ _).1 w).2 _).2 w)⟩, ?_⟩
  · rintro _ ⟨l, x, h, -, rfl⟩; exact ⟨l, congrArg _ (Set.ext ((L2 l x).1 h).2).symm⟩
  · rintro _ ⟨l, x, h, -, rfl⟩; exact (lm.alg l x ((L2 _ _).1 h).1).1
  · rintro _ ⟨⟨l, q, h, -, rfl⟩, m⟩
    obtain ⟨l', k, -⟩ := coordinate_algebra_analytic_independence.bounded_double_coordinates a t l1 lm.norm_kronecker_eq_mul.2.1 h m
    exact coordinate_algebra_analytic_independence.relation_closure_subset a ((L2 _ _).2 ((L2 _ _).1 h).1).2.1 ((coordinate_algebra_analytic_independence.auxiliary_set_mono (witt_splitting_of_transform a k.1 (doubled_bot_le _)) p).trans k.2)

theorem map_linear_vector_field (a : EmbeddingWeightHypotheses) (t : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3) (h_loc_9589 : local_conjugate_weight_compatibility) : analytic_continuity_condition_3 := by
  intro n D μ₀ p g r B 𝔲 e M κ _ θ Γ lm gp
  have s0 := sound a t l1 lm
  obtain ⟨⟨-, ad_cube_apply_eq_ad_apply, -⟩, ⟨𝒯, dyadic_quadratic_valuation_bound⟩, sep, -⟩ := lm
  beta_reduce
  generalize exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ = Θ at s0 dyadic_quadratic_valuation_bound sep ⊢
  obtain ⟨-, -, d3, analytic_complexity_bound⟩ := h_loc_9589 n D.box_parametrization_bot μ₀ p g r B ⊥ (tagged_preservation_bot e)
  have m : ∀ μ ∈ ArithmeticMatrix.prime_quotient_substitution_relations D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
  have valuation_bound_polynomial_eval : ∀ μ ∈ ArithmeticMatrix.prime_quotient_substitution_relations D μ₀, ∀ μ' ∈ ArithmeticMatrix.prime_quotient_substitution_relations D μ₀, SiegelGeometry.HomogeneousEliminationData (Θ (e.σ μ)) (Θ (e.σ μ')) ↔ Eqv D.box_parametrization_bot Γ μ μ' := fun μ u μ' v =>
    (sep _ (m μ u) _ (m μ' v)).trans (gp.2.2 μ u μ' v).1
  have subgroup_image_eq_orbit : ∀ W ⊆ ArithmeticMatrix.prime_quotient_substitution_relations D μ₀, exists_nsmul_mem_lattice_span (B.X r) Θ e.σ W = PeriodDomainRepresentation.mem_of_iterate_smul_relation M (e.σ '' W) := fun W s => Subset.antisymm
    (fun z ⟨u, x, v, q⟩ => ArithmeticMatrix.orbit_locus_mono (singleton_subset_iff.2 (mem_image_of_mem _ v)) ((sep _ (m x (s v)) _ u).1 q)) (by
      rintro _ ⟨γ, u, δ, v, _, ⟨x, w, rfl⟩, rfl⟩
      obtain ⟨η, -, -, k, -⟩ := (t g r B).1 γ (is_admissible_matrix.germ_computable_of_mem a.l u) δ (fib_100.generated_le_of_subset ad_cube_apply_eq_ad_apply v)
      have z := (k _ (m x (s w))).1
      exact ⟨z, x, w, (sep _ (m x (s w)) _ z).2 ⟨γ, u, δ, v, _, rfl, rfl⟩⟩)
  have ul : ∀ {W Z}, W ⊆ ArithmeticMatrix.prime_quotient_substitution_relations D μ₀ → SiegelGeometry.F.Closed_1 (B.X r) (exists_valuation_comparison_family Θ) Z → (∀ x ∈ W, e.σ x ∈ Z) → exists_nsmul_mem_lattice_span (B.X r) Θ e.σ W ⊆ Z :=
    fun s c h T ⟨t, x, u, q⟩ => (mem_of_closed_of_elimination c (m x (s u)) t q).2 (h x u)
  have sU : ∀ U, ArithmeticMatrix.RationalBoxApproximation.AbelianUniformizationData_1 D.box_parametrization_bot U → (ArithmeticMatrix.exists_uniform_specialization_bounds D.box_parametrization_bot μ₀ U).Nonempty → is_subalgebra_orbit_image M ⊥ (exists_nsmul_mem_lattice_span (B.X r) Θ e.σ (ArithmeticMatrix.exists_uniform_specialization_bounds D.box_parametrization_bot μ₀ U)) ∧
      exists_nsmul_mem_lattice_span (B.X r) Θ e.σ (is_admissible_matrix.exists_bounded_galois_extension (Eqv D.box_parametrization_bot Γ) (ArithmeticMatrix.exists_uniform_specialization_bounds D.box_parametrization_bot μ₀ U)) = exists_nsmul_mem_lattice_span (B.X r) Θ e.σ (ArithmeticMatrix.exists_uniform_specialization_bounds D.box_parametrization_bot μ₀ U) := fun U u ⟨μ, v⟩ =>
    have s : is_subalgebra_orbit_image M ⊥ (exists_nsmul_mem_lattice_span (B.X r) Θ e.σ (ArithmeticMatrix.exists_uniform_specialization_bounds D.box_parametrization_bot μ₀ U)) := ⟨_, _, (d3 U u.1 μ v).1, doubled_bot_le _,
      (subgroup_image_eq_orbit (ArithmeticMatrix.exists_uniform_specialization_bounds D.box_parametrization_bot μ₀ U) fun _ x => x.1).trans (congrArg (PeriodDomainRepresentation.mem_of_iterate_smul_relation M) (d3 U u.1 μ v).2.2.symm)⟩
    have c : is_admissible_matrix.exists_bounded_galois_extension (Eqv D.box_parametrization_bot Γ) (ArithmeticMatrix.exists_uniform_specialization_bounds D.box_parametrization_bot μ₀ U) ⊆ ArithmeticMatrix.prime_quotient_substitution_relations D μ₀ := fun x ⟨y, q, w⟩ => by
      obtain ⟨γ, i, rfl⟩ := equiv_iff_exists_matrix.1 w
      exact ArithmeticMatrix.RationalBoxApproximation.InvariantTensorStabilizer.pow_mul_mem_of_span_mul_le (γ := γ) (gp.1.1 γ i) q.1
    ⟨s, Subset.antisymm (ul c (s0.1 _ s).1 fun x v => v.elim fun y q => ⟨m x (c v), y, q.1, (valuation_bound_polynomial_eval _ q.1.1 _ (c v)).2 q.2⟩)
      (lattice_span_locus_mono fun x v => ⟨x, v, ArithmeticMatrix.RationalBoxApproximation.eqv_refl x⟩)⟩
  refine ⟨s0, ⟨m, fun μ u μ' v => (valuation_bound_polynomial_eval μ u μ' v).trans equiv_iff_exists_matrix, ?_, fun Z z s => ?_⟩,
    fun c h => ⟨fun δ V v => by rw [subgroup_image_eq_orbit V (combine_coordinate_families (cut_out_in_weight_implies_filtered_bound (D := D.box_parametrization_bot) v))]; exact (h δ).1 V v, fun δ => (h δ).2⟩⟩
  · rintro _ ⟨U, u, u', v, rfl⟩
    rw [(sU U ⟨u, u'⟩ v).2]
    exact (sU U ⟨u, u'⟩ v).1
  · have := @ArithmeticMatrix.RationalBoxApproximation.lie_102
    have c := s0.1 Z s
    obtain ⟨_, ⟨U, ⟨u, v, l⟩, rfl⟩, q⟩ := finite_scale_index.local_approximation_bound.projective_image_closed_family a.G.f.binary_polynomial_1 dyadic_quadratic_valuation_bound (𝒞 := (fun U => exists_nsmul_mem_lattice_span (B.X r) Θ e.σ (ArithmeticMatrix.exists_uniform_specialization_bounds D.box_parametrization_bot μ₀ U)) ''
      {U | ArithmeticMatrix.RationalBoxApproximation.AbelianUniformizationData_1 D.box_parametrization_bot U ∧ (ArithmeticMatrix.exists_uniform_specialization_bounds D.box_parametrization_bot μ₀ U).Nonempty ∧ ∀ x ∈ ArithmeticMatrix.exists_uniform_specialization_bounds D.box_parametrization_bot μ₀ U, e.σ x ∈ Z}) c ((to_countable _).image _)
      (forall_mem_image.2 fun U u => (s0.1 _ (sU U u.1 u.2.1).1).1) fun T i => by
        obtain ⟨j, x, v, q⟩ := z i
        replace i := (mem_of_closed_of_elimination c.1 (m x v) j q).1 i
        obtain ⟨l, y, h, -, rfl⟩ := s
        obtain ⟨l', w, -⟩ := coordinate_algebra_analytic_independence.bounded_double_coordinates a t l1 ad_cube_apply_eq_ad_apply h i
        obtain ⟨U, u, u', k⟩ := analytic_complexity_bound l' x v w.1 (doubled_bot_le _)
        have o := k.ge ⟨v, ((((l1 g r B).2 _ _).1 w.1).2 _).2 w.1⟩
        exact ⟨_, ⟨U, ⟨⟨u, u'⟩, ⟨x, o⟩, fun y z => w.2 (k.le z).2⟩, rfl⟩, j, x, o, q⟩
    exact ⟨_, ⟨U, u.1, u.2, v, rfl⟩, (q.antisymm (ul (W := ArithmeticMatrix.exists_uniform_specialization_bounds D.box_parametrization_bot μ₀ U) (fun _ x => x.1) c.1 l)).trans (sU U u v).2.symm⟩
end ArithmeticAlgebra.DominatesAckermann
