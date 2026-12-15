import P.NormKroneckerEqMul_M86732
import P.UniformMatrixEstimateOfArithmetic_M83979

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.IsSaturated_1
open Matrix finite_scale_index ArithmeticMatrix Set Module
open ArithmeticMatrix.PeriodDomainRepresentation hiding up
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (exists_valuation_comparison_family ProjectiveImageCriterion NoetherianHeightHypotheses exists_column_choice_for_det_product)
open is_admissible_matrix.subfield_descent (combine_coordinate_families mem_of_closed_of_elimination)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r M : ℕ} {D : ApproximateRootTranslations n} {μ₀ : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} {Γ : Subgroup (matrix_transformation_group n)}

theorem exists_polynomial_relations_of_integral {A : Type} {X : Set A} {𝓕 𝓖 : Set (A → ℂ)} (e : SiegelGeometry.F.Closed_1 X 𝓕 = SiegelGeometry.F.Closed_1 X 𝓖) :
    SiegelGeometry.F.matrix_domain_condition X 𝓕 = SiegelGeometry.F.matrix_domain_condition X 𝓖 ∧ SiegelGeometry.F.dim X 𝓕 = SiegelGeometry.F.dim X 𝓖 ∧ (NoetherianHeightHypotheses X 𝓖 → NoetherianHeightHypotheses X 𝓕) := by
  have e1 : SiegelGeometry.F.matrix_domain_condition X 𝓕 = SiegelGeometry.F.matrix_domain_condition X 𝓖 := by unfold SiegelGeometry.F.matrix_domain_condition; rw [e]
  have e2 : SiegelGeometry.F.exists_convex_interpolation_data X 𝓕 = SiegelGeometry.F.exists_convex_interpolation_data X 𝓖 := by unfold SiegelGeometry.F.exists_convex_interpolation_data; rw [e1]
  exact ⟨e1, by unfold SiegelGeometry.F.dim; rw [e2], fun n => ⟨by rw [e]; exact n.empty, by rw [e]; exact n.union, by rw [e]; exact n.wf,
    by rw [e2]; exact n.bdd⟩⟩
theorem theta_image_and_ideal_locus (e : TaggedMatrixPreservation D μ₀ r B 𝔲) : ∀ μ ∈ ArithmeticMatrix.prime_quotient_substitution_relations D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
theorem sum_vanishes_iff_on_uniqueness_sets : ArithmeticMatrix.exists_uniform_specialization_bounds D μ₀ ⊤ = ArithmeticMatrix.prime_quotient_substitution_relations D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => finite_scale_index.L.mem_rat_span_iff_forall_linear.2 fun _ => trivial
theorem addition_formula_derivatives (zero_free_polydisc_iff_ring_bifiltration : analytic_matrix_condition_4) (p : μ₀ ∈ ArithmeticMatrix.homogeneous_system_of_integral_extension D) (e : TaggedMatrixPreservation D μ₀ r B 𝔲) (gp : e.matrix_subgroup_level_condition M Γ) {κ : Type} [Fintype κ] {θ : B.P r → κ → ℂ} {𝒯}
    (dyadic_quadratic_valuation_bound : ProjectiveImageCriterion (B.X r) θ 𝒯) (par : ∀ x ∈ B.X r, ∀ z ∈ B.X r, HomogeneousEliminationData (θ x) (θ z) ↔ z ∈ PeriodDomainRepresentation.mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲, ⊥) x))
    (sf : ∀ x ∈ B.X r, x ∈ analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲, ⊥) x) (cS : SiegelGeometry.F.Closed_1 (B.X r) (exists_valuation_comparison_family θ) (PeriodDomainRepresentation.mem_of_iterate_smul_relation M (e.σ '' ArithmeticMatrix.prime_quotient_substitution_relations D μ₀)))
    (analytic_estimate_of_local_identity : ∀ W, SiegelGeometry.F.Closed_1 (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (exists_valuation_comparison_family fun μ => θ (e.σ μ)) W → SiegelGeometry.F.Closed_1 (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (affine_pullback_mem D μ₀) W)
    (homogeneous_pullback_vanishing : ∀ W, SiegelGeometry.F.Closed_1 (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D μ₀ Γ) W → SiegelGeometry.F.Closed_1 (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (exists_valuation_comparison_family fun μ => θ (e.σ μ)) W) :
    ProjectiveImageCriterion (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (fun μ => θ (e.σ μ)) 𝒯 ∧
      SiegelGeometry.F.Closed_1 (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D μ₀ Γ) = SiegelGeometry.F.Closed_1 (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (exists_valuation_comparison_family fun μ => θ (e.σ μ)) := by
  have m := theta_image_and_ideal_locus e
  have hl := (((zero_free_polydisc_iff_ring_bifiltration _ D μ₀ p Γ gp.1).1 (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀)).1 ⟨∅, empty_subset _, by simp⟩).2
  refine ⟨⟨fun μ u => dyadic_quadratic_valuation_bound.ne _ (m μ u), fun μ u => dyadic_quadratic_valuation_bound.exists_bounded_eliminant_of_invariant_family _ (m μ u), fun x x0 x1 deformed_anticommutator => ?_⟩, funext fun W => propext ⟨homogeneous_pullback_vanishing W, fun c =>
    ((zero_free_polydisc_iff_ring_bifiltration _ D μ₀ p Γ gp.1).1 W).2 ⟨analytic_estimate_of_local_identity W c, Subset.antisymm (fun y ⟨x, u, q⟩ =>
      have v := hl.le ⟨x, combine_coordinate_families c u, q⟩
      (mem_of_closed_of_elimination c (combine_coordinate_families c u) v ((par _ (m x (combine_coordinate_families c u)) _ (m y v)).2 ((gp.2.2 x (combine_coordinate_families c u) y v).2.2 q))).2 u)
        fun x u => ⟨x, u, RationalBoxApproximation.eqv_refl x⟩⟩⟩⟩
  obtain ⟨τ, t, s, s0, rfl⟩ := dyadic_quadratic_valuation_bound.image x x0 x1 fun k P h z => deformed_anticommutator k P h fun μ u => z _ (m μ u)
  obtain ⟨T, T1, adjoint_translation_formula⟩ := cS
  have o : τ ∈ PeriodDomainRepresentation.mem_of_iterate_smul_relation M (e.σ '' ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) := adjoint_translation_formula.ge ⟨t, fun f v => by
    obtain ⟨k, P, h, -, rfl⟩ := T1 v
    have := deformed_anticommutator k P h fun μ u => (adjoint_translation_formula.le (mem_orbit_closure_of_mem ⟨μ, u, rfl⟩)).2 _ v
    rwa [is_admissible_matrix.homogeneous_ideal_vanishes_smul h, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)] at this⟩
  obtain ⟨γ, b, δ, b', _, ⟨μ, u, rfl⟩, q⟩ := o
  obtain ⟨s', h_loc_22890, e'⟩ := (par _ (m μ u) _ t).2 ⟨γ, b, δ, b', _, sf _ (m μ u), q⟩
  exact ⟨μ, u, s * s', mul_ne_zero s0 h_loc_22890, by rw [e', mul_smul]⟩
theorem bottom_orthogonal_splitting : is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting (⊥ : is_admissible_matrix.Sub r) := fun S u => by rw [show S = 0 from u]; exact isSymm_zero
def tagged_preservation_bot (a : EmbeddingWeightHypotheses) (e : TaggedMatrixPreservation D μ₀ r B 𝔲) : TaggedMatrixPreservation D.box_parametrization_bot μ₀ r B ⊥ :=
  ⟨e.ρ, e.α, e.σ, ⟨bottom_orthogonal_splitting, fun _ => ⟨fun h => ⟨0, zero_mem _, ((LieSubalgebra.mem_bot _).1 (doubled_bot_le a ⊥ h)).trans (map_zero _).symm⟩,
    fun ⟨x, u, h⟩ => by rw [h, show x = 0 from u, map_zero]; exact zero_mem _⟩⟩, e.exists_integral_commutator_expansion, e.inj, e.pt, e.col, e.exists_kernel_vector_or_bounded_multiplier⟩
theorem eq_of_bottom_sequence (a : EmbeddingWeightHypotheses) (polynomial_bound_of_canonical_heights : form_zero_locus_characterization) {x z : B.P r} (hp : x ∈ B.X r) (v : z ∈ analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g (⊥ : is_admissible_matrix.Sub r), ⊥) x) : z = x := by
  obtain ⟨v1, v2⟩ := (mem_product_bottom_iff a polynomial_bound_of_canonical_heights bottom_orthogonal_splitting hp).1 v
  obtain ⟨S, s1, s2⟩ := (((a.l.module_condition_1 g r).2.2 _ hp.1).2.2.2.2.2 _ bottom_orthogonal_splitting).2.2.2.le v1
  have : S = 0 := by simpa [is_admissible_matrix.extend_matrix_subspace] using s1
  exact Prod.ext (by rw [s2, this]; simp [is_admissible_matrix.idempotent_glue_mul]) v2

theorem matrix_weight_bound_of_degree_estimates (a : EmbeddingWeightHypotheses) (polynomial_bound_of_canonical_heights : form_zero_locus_characterization) (bounded_aeval_int : absolute_value_hypothesis) (l1 : analytic_regularity_hypothesis_3) (emb : tagged_matrix_analytic_condition) (h_loc_9589 : local_conjugate_weight_compatibility) (zero_free_polydisc_iff_ring_bifiltration : analytic_matrix_condition_4) (grp : even_theta_relations_condition_5) (analytic_estimate_of_local_identity : infinite_place_condition) (homogeneous_pullback_vanishing : archimedean_polynomial_condition)
    (mod : arithmetic_degree_compatibility) (alg : arithmetic_polynomial_degree_condition_2) (period_lattice_transform : arithmetic_height_compatibility) (p : μ₀ ∈ ArithmeticMatrix.homogeneous_system_of_integral_extension D) : ∃ Γ₀, ArithmeticMatrix.is_arithmetic_subgroup D μ₀ Γ₀ ∧
      NoetherianHeightHypotheses (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D μ₀ Γ₀) ∧ NoetherianHeightHypotheses (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D.box_parametrization_bot μ₀ Γ₀) ∧ ∃ c, ∀ W,
        SiegelGeometry.F.Closed_1 (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D μ₀ Γ₀) W → SiegelGeometry.F.matrix_domain_condition (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D.box_parametrization_bot μ₀ Γ₀) W →
          SiegelGeometry.F.dim (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D.box_parametrization_bot μ₀ Γ₀) W = SiegelGeometry.F.dim (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D μ₀ Γ₀) W + c := by
  classical
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := RationalBoxApproximation.norm_kronecker_eq_mul (RationalBoxApproximation.norm_kronecker_eq_mul (RationalBoxApproximation.norm_kronecker_eq_mul (period_lattice_transform g) (grp n D μ₀ p g r B 𝔲 e)) (RationalBoxApproximation.norm_kronecker_eq_mul (analytic_estimate_of_local_identity g) (homogeneous_pullback_vanishing g)))
    (RationalBoxApproximation.norm_kronecker_eq_mul (RationalBoxApproximation.norm_kronecker_eq_mul (mod g) (alg g)) (a.b.admissible_submodule_condition_1 g))
  have ad_cube_apply_eq_ad_apply := dvd_mul_right 3 M
  obtain ⟨⟨⟨period_lattice_transform, Γ₀, gp⟩, analytic_estimate_of_local_identity, homogeneous_pullback_vanishing⟩, ⟨mod, alg⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨_, θ, 𝒯, bs⟩ := bounded_aeval_int B.D _ (mul_pos three_pos M0) ad_cube_apply_eq_ad_apply
  obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := l1 g r B
  have sf := fun 𝔲 y x h => ((exists_square_decomposition_of_quartic _ _).2 (l1 𝔲 y x h).2.1).1
  have K : ∀ (D : ApproximateRootTranslations n) 𝔲 (e : TaggedMatrixPreservation D μ₀ r B 𝔲) (𝒟 : is_admissible_matrix.dist_le_of_observable_family_close g r (3 * M) 𝔲), μ₀ ∈ ArithmeticMatrix.homogeneous_system_of_integral_extension D → e.matrix_subgroup_level_condition (3 * M) Γ₀ →
      ((∃ 𝒯, ProjectiveImageCriterion (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (fun μ => exists_generators_with_coordinate_ratios 𝒟.θ θ (e.σ μ)) 𝒯) ∧
        SiegelGeometry.F.Closed_1 (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D μ₀ Γ₀) = SiegelGeometry.F.Closed_1 (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (exists_valuation_comparison_family fun μ => exists_generators_with_coordinate_ratios 𝒟.θ θ (e.σ μ))) ∧
      ∀ μ ∈ ArithmeticMatrix.prime_quotient_substitution_relations D μ₀, analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲, ⊥) (e.σ μ) ⊆ e.σ '' ArithmeticMatrix.prime_quotient_substitution_relations D μ₀ := fun D 𝔲 e 𝒟 p gp => by
    obtain ⟨⟨h_arg_14064, dyadic_quadratic_valuation_bound⟩, par⟩ := mod r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B _ _ _ bs
    have d3 := (h_loc_9589 n D μ₀ p g r B 𝔲 e).2.2.1 ⊤ fun _ _ _ _ => trivial
    rw [sum_vanishes_iff_on_uniqueness_sets] at d3
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := d3 μ₀ (mem_connectedComponentIn p)
    have cS := (alg r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B _ _ _ bs _ _ ((exists_square_decomposition_of_quartic _ _).1 shifted_commutator_sandwich_eq_zero).1 (mul_106 le_top)).1.1
    rw [ad_mul_vec_eq_inclusion_mul_ad_mul_projection] at cS
    obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := addition_formula_derivatives zero_free_polydisc_iff_ring_bifiltration p e gp dyadic_quadratic_valuation_bound par (sf 𝔲 e.auxiliary_polynomial_substitution_1.1) cS (analytic_estimate_of_local_identity r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B _ _ _ bs n D μ₀ e Γ₀ p gp)
      (homogeneous_pullback_vanishing r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B _ _ _ bs n D μ₀ e Γ₀ p gp)
    refine ⟨⟨⟨_, bracket_quadratic_form_le⟩, definable_formula_exists_arrays⟩, fun μ u => ?_⟩
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := d3 μ u
    have := (((exists_square_decomposition_of_quartic _ _).2 (l1 𝔲 e.auxiliary_polynomial_substitution_1.1 _ (theta_image_and_ideal_locus e μ u)).2.1).2.2.2 _ ((exists_square_decomposition_of_quartic _ _).1 shifted_commutator_sandwich_eq_zero).1).2.1
    rw [inf_eq_left.2 (show (is_admissible_matrix.bounded_doubled_coordinates g 𝔲, ⊥) ≤ e.root_system_element ⊤ from ⟨mul_106 le_top, bot_le⟩)] at this
    exact this.le.trans (inter_subset_right.trans ad_mul_vec_eq_inclusion_mul_ad_mul_projection.le)
  have m := theta_image_and_ideal_locus e
  obtain ⟨𝒟⟩ := mu r 𝔲 e.auxiliary_polynomial_substitution_1.1
  obtain ⟨h_loc_18361⟩ := mu r ⊥ bottom_orthogonal_splitting
  obtain ⟨⟨⟨h_arg_1246, m₁⟩, e₁⟩, w₁⟩ := K D 𝔲 e 𝒟 p gp
  obtain ⟨⟨⟨h_arg_11399, m₀⟩, e₀⟩, -⟩ := K D.box_parametrization_bot ⊥ (tagged_preservation_bot a e) h_loc_18361 p ⟨gp.1, gp.2.1, fun μ u μ' u' => ⟨(gp.2.2 μ u μ' u').1,
    (Eq.to_iff (congrArg (fun Z => e.σ μ' ∈ PeriodDomainRepresentation.mem_of_iterate_smul_relation (3 * M) Z) (eq_singleton_iff_unique_mem.2
      ⟨sf ⊥ bottom_orthogonal_splitting _ (m μ u), fun z v => eq_of_bottom_sequence a polynomial_bound_of_canonical_heights (m μ u) v⟩))).trans (gp.2.2 μ u μ' u').1⟩⟩
  change ProjectiveImageCriterion (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (fun μ => exists_generators_with_coordinate_ratios h_loc_18361.θ θ (e.σ μ)) h_arg_11399 at m₀
  change SiegelGeometry.F.Closed_1 (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D.box_parametrization_bot μ₀ Γ₀) = SiegelGeometry.F.Closed_1 (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (exists_valuation_comparison_family fun μ => exists_generators_with_coordinate_ratios h_loc_18361.θ θ (e.σ μ)) at e₀
  refine ⟨Γ₀, gp.1, (exists_polynomial_relations_of_integral e₁).2.2 (a.G.f.siegel_finiteness _ _ _ _ _ m₁).1, (exists_polynomial_relations_of_integral e₀).2.2 (a.G.f.siegel_finiteness _ _ _ _ _ m₀).1, finrank ℚ 𝔲, fun W c w => ?_⟩
  have hl := (((zero_free_polydisc_iff_ring_bifiltration _ D μ₀ p Γ₀ gp.1).1 W).1 c).2
  rw [(exists_polynomial_relations_of_integral e₀).1] at w
  rw [e₁] at c
  rw [(exists_polynomial_relations_of_integral e₀).2.1, (exists_polynomial_relations_of_integral e₁).2.1]
  obtain ⟨t₀, g₀⟩ := exists_field_of_partial_mem_ideal a.G a.k m₀
  obtain ⟨t₁, g₁⟩ := exists_field_of_partial_mem_ideal a.G a.k m₁
  obtain ⟨s, c'⟩ := ((a.G.f.level_subgroup_1 _ _ _ _).1 W c).1
  obtain ⟨_, _, K, -, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, -, -, card_orthogonal_set_le⟩ := is_admissible_matrix.exists_countable_alg_closed_superset_finite_basis (s ∪ (t₀ ∪ t₁))
  simp only [Finset.coe_union, Set.union_subset_iff] at card_orthogonal_set_le
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (a.G.f.binary_polynomial_1 _ _ _ _ _ m₀).1 W K w (Set.countable_coe_iff.1 ad_mul_vec_eq_inclusion_mul_ad_mul_projection)
  have hq := (definable_formula_exists_arrays bracket_quadratic_form_le).1
  obtain ⟨has_maximal_galois_displacement, weighted_value_condition⟩ := (period_lattice_transform r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B _ _ _ bs).2.1 K
  obtain ⟨galois_extension_condition_3, CoordinateDifferentiation⟩ := (period_lattice_transform r ⊥ h_loc_18361 ad_cube_apply_eq_ad_apply B _ _ _ bs).2.1 K
  have lo : ∀ {κ : Type} (Θ : B.P r → κ → ℂ), ∀ μ ∈ ArithmeticMatrix.prime_quotient_substitution_relations D μ₀,
      μ ∈ exists_column_choice_for_det_product (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (fun μ => Θ (e.σ μ)) K q ↔ e.σ μ ∈ exists_column_choice_for_det_product (B.X r) Θ K (e.σ q) := fun Θ μ u =>
    ⟨fun h => ⟨m μ u, by rintro _ ⟨k, P, p1, p2, rfl⟩ z; exact h.2 _ ⟨k, P, p1, p2, rfl⟩ z⟩,
      fun h => ⟨u, by rintro _ ⟨k, P, p1, p2, rfl⟩ z; exact h.2 _ ⟨k, P, p1, p2, rfl⟩ z⟩⟩
  have i0 := is_admissible_matrix.point_closure_subset_closed ((galois_extension_condition_3 _).2 ⟨is_admissible_matrix.coordinate_constraint_closed _ _ _ (e.σ q), fun x u z v => (eq_of_bottom_sequence a polynomial_bound_of_canonical_heights u.1 v).symm ▸ u⟩) (is_admissible_matrix.mem_own_fiber _ _ (m q hq))
  have ist_101 := is_admissible_matrix.point_closure_subset_closed ((has_maximal_galois_displacement _).1 (is_admissible_matrix.coordinate_constraint_closed _ _ _ (e.σ q))).1 (is_admissible_matrix.mem_own_fiber _ _ (m q hq))
  have j : exists_column_choice_for_det_product (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (fun μ => exists_generators_with_coordinate_ratios h_loc_18361.θ θ (e.σ μ)) K q ⊆ exists_column_choice_for_det_product (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (fun μ => exists_generators_with_coordinate_ratios 𝒟.θ θ (e.σ μ)) K q :=
    fun μ u => (lo _ μ u.1).2 (ist_101 (i0 ((lo _ μ u.1).1 u)))
  have j' := is_admissible_matrix.point_closure_subset_closed (is_admissible_matrix.closed_mono_coefficients (Subfield.closure_le.2 card_orthogonal_set_le.1) c') bracket_quadratic_form_le
  have r1 := (weighted_value_condition _ (m q hq)).2.2 fun z v => by
    obtain ⟨μ, u, rfl⟩ := w₁ q hq v
    exact i0 ((lo _ μ u).1 (definable_formula_exists_arrays (hl.le ⟨q, bracket_quadratic_form_le, (gp.2.2 q hq μ u).2.1 (mem_orbit_closure_of_mem v)⟩)))
  have tendsto_inv_pow_at_top_zero := CoordinateDifferentiation _ (m q hq)
  have d0 := (g₀ K mul_106 card_orthogonal_set_le.2.1 q hq).2
  have d1 := (g₁ K mul_106 card_orthogonal_set_le.2.2 q hq).2
  rw [← definable_formula_exists_arrays.antisymm (j.trans j')] at d0
  rw [← (definable_formula_exists_arrays.trans j).antisymm j'] at d1
  rw [finrank_bot, add_zero] at tendsto_inv_pow_at_top_zero
  exact d0.trans ((tendsto_inv_pow_at_top_zero.1.antisymm tendsto_inv_pow_at_top_zero.2.1).trans (r1.trans (congrArg (· + _) d1.symm)))

end ArithmeticAlgebra.IsSaturated_1
