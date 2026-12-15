import P.ExistsUniformValuationConstant_M17517
import P.ExistsNearbyValueWithBoundedFinset_M50068
import P.PrimeDegreeBoundsMapCastIntMatrix_M98250

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.T
open finite_scale_index finite_scale_index.fib_100 finite_scale_index.fib_100.BoundedMatrixComparison PeriodDomainRepresentation Module
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F
open is_admissible_matrix (bounded_doubled_coordinates)
open is_admissible_matrix.subfield_descent (up combine_coordinate_families closed_lift_of_closed up_preimage_eq exists_prime_le_of_derivative_det_not_mem map_mem_up_iff)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r}

theorem countable_rational_submodules (V : Type) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] [Countable V] : Countable (Submodule ℚ V) :=
  Function.Surjective.countable (show Function.Surjective fun s : Finset V => Submodule.span ℚ (s : Set V) from fun U => IsNoetherian.noetherian U)
theorem level_set_countable : Countable (B.L r) :=
  have : Countable (SiegelGeometry.upper_half_plane_relation (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have := countable_rational_submodules (SiegelGeometry.upper_half_plane_relation (g + r) ℚ)
  have : Countable (SiegelGeometry.Lie (g + r)) := LieSubalgebra.toSubmodule_injective.countable
  have := countable_rational_submodules (complex_coordinate_condition B.E.n ℚ)
  inferInstance
theorem finrank_add_inf_le {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] {A A' : Submodule ℂ V} (h : A ≤ A') (t : Submodule ℂ V) :
    finrank ℂ A + finrank ℂ ↥(A' ⊓ t) ≤ finrank ℂ A' + finrank ℂ ↥(A ⊓ t) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, ← inf_assoc, inf_eq_left.2 h]
  exact Nat.add_le_add_right (Submodule.finrank_mono (sup_le h inf_le_left)) _
theorem analytic_locus_mono {l l' : B.L r} (h : l ≤ l') (z : B.P r) : analytic_sequence_of_auxiliary_hypotheses l z ⊆ analytic_sequence_of_auxiliary_hypotheses l' z := fun _ t => ⟨is_admissible_matrix.auxiliary_set_mono h.1 _ t.1, t.2.1, local_approximation_bound.derivation_residue_set_mono_1 h.2 t.2.2⟩
theorem partial_derivative_sum_mono {V W : Set (B.P r)} (h : V ⊆ W) (z : B.P r) : PeriodDomainRepresentation.sum_eval_partial_derivatives V z ≤ PeriodDomainRepresentation.sum_eval_partial_derivatives W z :=
  Submodule.span_mono fun _ ⟨β, a, b, c⟩ => ⟨β, a, b.mono fun _ t => h t, c⟩
variable (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (height_bound_of_valuation_bounds : hypersurface_action_compatibility) (ad_cube_apply_eq_ad_apply : 3 ∣ M)
include a x height_bound_of_valuation_bounds ad_cube_apply_eq_ad_apply
theorem orbit_criterion_of_local_congruence {κ : Type} {θ : B.P r → κ → ℂ} (local_congruence_of_intertwining : ∀ x ∈ B.X r, ∀ z ∈ B.X r, HomogeneousEliminationData (θ x) (θ z) ↔ z ∈ mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲, ⊥) x))
    {z} (m : z ∈ B.X r) {γ} (u : γ ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M) {δ} (v : δ ∈ B.D.norm_kronecker_eq_mul M) : aeval_preserves_congruence γ δ z ∈ B.X r ∧ HomogeneousEliminationData (θ z) (θ (aeval_preserves_congruence γ δ z)) :=
  let ⟨_, _, _, t, _⟩ := (height_bound_of_valuation_bounds g r B).1 γ (is_admissible_matrix.germ_computable_of_mem a.l u) δ (generated_le_of_subset x.lv _ ad_cube_apply_eq_ad_apply v)
  ⟨(t z m).1, (local_congruence_of_intertwining z m _ (t z m).1).2 ⟨γ, u, δ, v, z, ⟨is_admissible_matrix.mem_analytic_sequence_of_transform _ m.1, local_approximation_bound.mem_analytic_sequence_of_transform ((image_mem_iff_of_transform B m.1).2 m.2)⟩, rfl⟩⟩

theorem symmetric_filter_matrix_estimate (y : FiberAnalyticHypotheses) (l1 : analytic_regularity_hypothesis_3) (exists_square_decomposition_of_quartic : analytic_hypothesis_2) (exists_ring_maps_with_nilpotent_images : filtration_integrability_condition_1) {B₂ : PeriodDomainRepresentation (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (valuation_bound_polynomial_eval : analytic_polynomial_principle e)
    (auxiliary_polynomial_substitution_1 : ∀ S ∈ 𝔲, S.IsSymm) {κ κ₂ : Type} [Fintype κ] [Fintype κ₂] {θ : B.P r → κ → ℂ} {Θ : B₂.P (r + r) → κ₂ → ℂ} {𝒯 h_arg_1630 ζ}
    (local_congruence_of_intertwining : ProjectiveImageCriterion (B.X r) θ 𝒯) (matrix_transform_bound_mono_1 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, HomogeneousEliminationData (θ x) (θ z) ↔ z ∈ mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲, ⊥) x))
    (h_arg_10881 : ProjectiveImageCriterion (B₂.X (r + r)) Θ h_arg_1630)
    (h_loc_10856 : ∀ x ∈ B₂.X (r + r), ∀ z ∈ B₂.X (r + r), HomogeneousEliminationData (Θ x) (Θ z) ↔ z ∈ mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates (g + g) (mem_subfield_of_algebraic_sequence 𝔲), ⊥) x))
    (al : ∀ l x, lie_subspace_compatible l x → bounded_doubled_coordinates g 𝔲 ≤ l.1 → matrix_domain_condition (B.X r) (exists_valuation_comparison_family θ) (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x)) ∧
      dim (B.X r) (exists_valuation_comparison_family θ) (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x)) + finrank ℚ 𝔲 = dyadic_quadratic_valuation_bound l x)
    (al₂ : ∀ l x, lie_subspace_compatible l x → bounded_doubled_coordinates (g + g) (mem_subfield_of_algebraic_sequence 𝔲) ≤ l.1 → matrix_domain_condition (B₂.X (r + r)) (exists_valuation_comparison_family Θ) (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x)) ∧
      dim (B₂.X (r + r)) (exists_valuation_comparison_family Θ) (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x)) + finrank ℚ (mem_subfield_of_algebraic_sequence 𝔲) = dyadic_quadratic_valuation_bound l x)
    (wei_121 : ∀ W (𝒞 : Set (Set (B.P r))), matrix_domain_condition (B.X r) (exists_valuation_comparison_family θ) W → 𝒞.Countable → (∀ Z ∈ 𝒞, Closed_1 (B.X r) (exists_valuation_comparison_family θ) Z) → W ⊆ ⋃₀ 𝒞 →
      ∃ Z ∈ 𝒞, W ⊆ Z) (exists_nonzero_specialization_factor : Spec (B₂.X (r + r)) Θ (is_subalgebra_orbit_image M (mem_subfield_of_algebraic_sequence 𝔲)) (map_aeval_eq_zero_of_ker_le M (mem_subfield_of_algebraic_sequence 𝔲)) (BoundedCoefficientFamily M) ζ)
    (zp : witt_lift_matrix_differential_condition (B₂.X (r + r)) (exists_valuation_comparison_family Θ) (is_subalgebra_orbit_image M (mem_subfield_of_algebraic_sequence 𝔲)))
    (c2 : ∀ W, Closed_1 (B.X r ×ˢ B.X r) (exists_valuation_comparison_family fun p => sum_vanishes_iff_on_uniqueness_sets (θ p.1) (θ p.2)) W ↔ Closed_1 (B.X r ×ˢ B.X r) (exists_valuation_comparison_family fun p => Θ (sec_103 e p.1 p.2)) W)
    {p} (hp : p ∈ B.X r) : zilber_pink_height_bound_2 (B.X r) (exists_valuation_comparison_family θ) (DifferentialValuationCut M 𝔲 p) ∧ witt_lift_matrix_differential_condition (B.X r) (exists_valuation_comparison_family θ) (DifferentialValuationCut M 𝔲 p) := by
  have no := (a.G.f.siegel_finiteness _ _ _ _ _ local_congruence_of_intertwining).1
  have h_loc_3488 := (a.G.f.siegel_finiteness _ _ _ _ _ h_arg_10881).1
  have m : ∀ z ∈ B.X r, sec_103 e p z ∈ B₂.X (r + r) := fun z t => (automorphy_factor_mem_1 valuation_bound_polynomial_eval).2 ⟨hp, t⟩
  have m₂ : ∀ q ∈ B.X r ×ˢ B.X r, sec_103 e q.1 q.2 ∈ B₂.X (r + r) := fun q t => (automorphy_factor_mem_1 valuation_bound_polynomial_eval).2 t
  have ad := fun l Z => ((l1 _ (r + r) B₂).2 l Z).1
  have galois_valuation_estimate := fun l Z => ((l1 _ (r + r) B₂).2 l Z).2
  have residue_approximation_of_discrete_norm := @small_range_section_relation g r M 𝔲 B B₂ e a y valuation_bound_polynomial_eval p auxiliary_polynomial_substitution_1 exists_ring_maps_with_nilpotent_images
  obtain ⟨𝔭, p1, p2⟩ := (a.l.module_condition_1 g r).2.1
  obtain ⟨E₂, e₂, p₂⟩ := y.pd B.E B.E
  have exists_ring_maps_with_nilpotent_images := (exists_ring_maps_with_nilpotent_images g r B B B₂ e E₂ e₂ valuation_bound_polynomial_eval p₂).1 p hp
  have cl : ∀ W, Closed_1 (B.X r) (exists_valuation_comparison_family θ) W ↔ Closed_1 (B.X r) (exists_valuation_comparison_family fun z => Θ (sec_103 e p z)) W := fun W => ⟨fun c =>
    exists_polynomial_lift_with_support ((c2 (B.X r ×ˢ W)).1 (closed_of_reindex (comparison_family_stable_under_pairing (φ := fun q : B.P r × B.P r => θ q.2) (ψ := fun q : B.P r × B.P r => θ q.1)
      (exists_polynomial_lift_with_support c Prod.snd id (Set.prod_mono_right (combine_coordinate_families c))
      fun q t => ⟨t.2, fun _ => rfl, and_iff_right t.1⟩) fun q t => local_congruence_of_intertwining.ne _ t.1) Prod.swap fun _ _ => mul_comm _ _)) (Prod.mk p) id (combine_coordinate_families c)
      fun z t => ⟨⟨hp, t⟩, fun _ => rfl, (and_iff_right hp).symm⟩, fun c => saturation_of_divisor_data.2 ⟨combine_coordinate_families c, fun z t n => by
    obtain ⟨k, P, u, v, w⟩ := (saturation_of_divisor_data.1 c).2 z t n
    obtain ⟨k', P', u', v', w'⟩ := (saturation_of_divisor_data.1 (initial_filtration_closed (v := θ p) (ψ := θ) (exists_polynomial_lift_with_support (X := B.X r) (W := {z ∈ B.X r | MvPolynomial.eval (Θ (sec_103 e p z)) P = 0}) ((c2 _).2
      ⟨{fun q : B.P r × B.P r => MvPolynomial.eval (Θ (sec_103 e q.1 q.2)) P}, Set.singleton_subset_iff.2 ⟨k, P, u, fun _ => trivial, rfl⟩, rfl⟩) (Prod.mk p) id
      (fun _ h => h.1) fun z t => ⟨⟨hp, t⟩, fun _ => rfl, and_congr (iff_of_true t ⟨hp, t⟩) (by simp)⟩))).2 z t fun h => w h.2
    exact ⟨k', P', u', fun q h => v' q ⟨combine_coordinate_families c h, v q h⟩, w'⟩⟩⟩
  have weierstrass_coordinate_data : Closed_1 (B₂.X (r + r)) (exists_valuation_comparison_family Θ) (up (B₂.X (r + r)) Θ (sec_103 e p) (B.X r)) := by
    obtain ⟨𝔥, h⟩ := (a.l.analytic_continuity_1 g r g r).2.2.2 𝔭 𝔭 𝔭 (fun A => (p1 A).1) le_rfl 𝔭.le_normalizer le_rfl
    have h1 : ∀ q ∈ B.X r ×ˢ B.X r, SmallRangeSequence (𝔥, ⊤) (sec_103 e q.1 q.2) := fun q t => ⟨(h _).2 ⟨_, _, rfl, (p2 _ t.1.1).1, (p2 _ t.2.1).1,
      (p2 _ t.1.1).2.1.ge t.2.1⟩, (image_mem_iff_of_transform B₂ (m₂ q t).1).2 (m₂ q t).2, fun _ _ _ _ => trivial, L.mem_derivation_residue_set_top⟩
    obtain ⟨o, w⟩ := ad _ _ (h1 (p, p) ⟨hp, hp⟩)
    have c := (al₂ _ _ o (doubled_coordinates_le a.l (symmetric_of_mem_span auxiliary_polynomial_substitution_1) o.1.1 fun Y t => by
      obtain ⟨Z, u, Z', u', rfl⟩ := (mem_auxiliary_iff_exists_sum a.l auxiliary_polynomial_substitution_1 hp.1 hp.1).1 t
      exact ((w _).2 (h1 ((Z, p.2), (Z', p.2)) ⟨⟨u.1, hp.2⟩, u'.1, hp.2⟩)).1)).1.1
    have c' : Closed_1 (B₂.X (r + r)) (exists_valuation_comparison_family Θ) (up (B₂.X (r + r)) Θ (fun q : B.P r × B.P r => sec_103 e q.1 q.2) (B.X r ×ˢ B.X r)) := by
      convert c using 1
      refine Set.Subset.antisymm (fun Z ⟨t, q, u, v⟩ => mem_closed_of_equivalent c (mem_orbit_closure_of_mem ((w _).2 (h1 q u))) t v) ?_
      rintro _ ⟨γ, u, δ, v, ⟨Z, t⟩, z, rfl⟩
      obtain ⟨T, T', rfl, -⟩ := (h Z).1 ((w _).1 z).1
      obtain ⟨t, t', rfl⟩ := exists_split_fin_vector e t
      have s := endpoints_mem_of_small_range valuation_bound_polynomial_eval (p := (T, t)) (z := (T', t')) ((w _).1 z)
      obtain ⟨i, j⟩ := orbit_criterion_of_local_congruence a x height_bound_of_valuation_bounds ad_cube_apply_eq_ad_apply h_loc_10856 ((automorphy_factor_mem_1 valuation_bound_polynomial_eval).2 s) u v
      exact ⟨i, ((T, t), (T', t')), s, j⟩
    convert closed_lift_of_closed c' ((c2 _).1 (comparison_family_stable_under_pairing (exists_multiple_of_eigenvalue_mem (φ := fun q : B.P r × B.P r => θ q.1) (local_congruence_of_intertwining.ne p hp) fun q t => local_congruence_of_intertwining.ne _ t.1) fun q t => local_congruence_of_intertwining.ne _ t.2))
      using 1
    refine Set.Subset.antisymm (fun Z ⟨t, z, u, v⟩ => ⟨t, (p, z), ⟨⟨hp, u⟩, homogeneous_elimination_refl_1 _⟩, v⟩) fun Z ⟨t, q, ⟨u, v⟩, s⟩ =>
      ⟨t, q.2, u.2, is_admissible_matrix.C.div_eq_of_homogeneous_elimination_1 (mem_closed_of_equivalent ((c2 _).2 (exists_multiple_of_eigenvalue_mem (h_arg_10881.ne _ (m _ u.2)) fun q t => h_arg_10881.ne _ (m₂ q t))) (p := (p, q.2))
        ⟨⟨hp, u.2⟩, homogeneous_elimination_refl_1 _⟩ u (homogeneous_elimination_sum v (homogeneous_elimination_refl_1 _))).2 s⟩
  have dyadic_weighted_fiber_estimate : ∀ W, Closed_1 (B.X r) (exists_valuation_comparison_family θ) W → {z ∈ B.X r | sec_103 e p z ∈ up (B₂.X (r + r)) Θ (sec_103 e p) W} = W :=
    fun W c => Set.ext fun z => ⟨fun h => (map_mem_up_iff m ((cl W).1 c) h.1).1 h.2, fun h => ⟨combine_coordinate_families c h, (map_mem_up_iff m ((cl W).1 c) (combine_coordinate_families c h)).2 h⟩⟩
  have hy : is_admissible_matrix.K.NaturalArithmetic_4.CubicSplittingHeightData (B.X r) (exists_valuation_comparison_family θ) (B₂.X (r + r)) (exists_valuation_comparison_family Θ) (up (B₂.X (r + r)) Θ (sec_103 e p)) :=
    ⟨fun W W₁ => by ext T; simp only [is_admissible_matrix.subfield_descent.up, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or, and_or_left],
      by simp [is_admissible_matrix.subfield_descent.up], ⟨fun W c => ⟨closed_lift_of_closed weierstrass_coordinate_data ((cl W).1 c), fun T ⟨x, p, hp, e⟩ => ⟨x, p, combine_coordinate_families c hp, e⟩⟩,
        fun W c W₁ c₁ e => by rw [← dyadic_weighted_fiber_estimate W c, e, dyadic_weighted_fiber_estimate W₁ c₁], fun W' c => ⟨_, (cl _).2 (exists_prime_le_of_derivative_det_not_mem m c.1), up_preimage_eq m c.1 c.2⟩⟩,
      no.union, no.empty, ⟨∅, by simp, by simp⟩⟩
  have pri_104 : ∀ l z, SmallRangeSequence l (sec_103 e p z) → bounded_doubled_coordinates (g + g) (mem_subfield_of_algebraic_sequence 𝔲) ≤ l.1 → matrix_domain_condition (B.X r) (exists_valuation_comparison_family θ) (mem_of_iterate_smul_relation M {w | SmallRangeSequence l (sec_103 e p w)}) ∧
      dim (B.X r) (exists_valuation_comparison_family θ) (mem_of_iterate_smul_relation M {w | SmallRangeSequence l (sec_103 e p w)}) + finrank ℚ 𝔲 =
        finrank ℂ ↥(PeriodDomainRepresentation.sum_eval_partial_derivatives (analytic_sequence_of_auxiliary_hypotheses l (sec_103 e p z)) (sec_103 e p z) ⊓ PeriodDomainRepresentation.sum_eval_partial_derivatives (sec_103 e p '' B.X r) (sec_103 e p z)) := fun l z h u => by
    have t := (endpoints_mem_of_small_range valuation_bound_polynomial_eval h).2
    obtain ⟨k, o, u', q⟩ := exi_113 a y valuation_bound_polynomial_eval auxiliary_polynomial_substitution_1 h u
    obtain ⟨k₁, o₁, q₁, d⟩ := exists_ring_maps_with_nilpotent_images k z o
    obtain ⟨k₂, o₂, q₂, -⟩ := exists_ring_maps_with_nilpotent_images (𝔭, ⊤) z ⟨(p2 _ t.1).1.exists_spanning_field_generators a.l, (image_mem_iff_of_transform B t.1).2 t.2, fun _ _ _ _ => trivial, fun _ _ => L.mem_derivation_residue_set_top⟩
    rw [show analytic_sequence_of_auxiliary_hypotheses (𝔭, ⊤) z = B.X r from Set.ext fun w => ⟨fun s => ⟨s.1.1, (image_mem_iff_of_transform B s.1.1).1 s.2.1⟩,
      fun s => ⟨(p2 _ t.1).2.1.ge s.1, (image_mem_iff_of_transform B s.1).2 s.2, L.mem_derivation_residue_set_top⟩⟩] at q₂
    have q₃ : analytic_sequence_of_auxiliary_hypotheses l (sec_103 e p z) ∩ analytic_sequence_of_auxiliary_hypotheses k₂ (sec_103 e p z) = analytic_sequence_of_auxiliary_hypotheses k₁ (sec_103 e p z) := by
      rw [show analytic_sequence_of_auxiliary_hypotheses k₂ (sec_103 e p z) = _ from q₂, show analytic_sequence_of_auxiliary_hypotheses k₁ (sec_103 e p z) = _ from q₁, q]
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨s, w, -, rfl⟩
        exact ⟨w, ((ad _ _ h).2 _).1 s, rfl⟩
      · rintro _ ⟨w, s, rfl⟩
        exact ⟨((ad _ _ h).2 _).2 s, w, (endpoints_mem_of_small_range valuation_bound_polynomial_eval s).2, rfl⟩
    rw [← q, ← show analytic_sequence_of_auxiliary_hypotheses k₂ (sec_103 e p z) = sec_103 e p '' B.X r from q₂, ← (exists_square_decomposition_of_quartic _ _ B₂ l _ (ad _ _ h).1).2.2.1 k₂ o₂,
      ((galois_valuation_estimate _ _ (ad _ _ h).1).2.2.2 k₂ o₂).2.1, q₃, (exists_square_decomposition_of_quartic _ _ B₂ k₁ (sec_103 e p z) o₁).2.1, show dyadic_quadratic_valuation_bound k₁ (sec_103 e p z) = _ from d]
    exact al k z o u'
  have sum_mul_map_sub_sum : ∀ S, DifferentialValuationCut M 𝔲 p S → matrix_domain_condition (B.X r) (exists_valuation_comparison_family θ) S := fun S h => by
    obtain ⟨l, z, k, u, rfl⟩ := residue_approximation_of_discrete_norm.1 h
    exact (pri_104 l z k u).1
  have am : ∀ z ∈ B.X r, SmallRangeSequence (witt_lie_lift (mem_subfield_of_algebraic_sequence 𝔲) (sec_103 e p z)) (sec_103 e p z) := fun z t => ((l1 _ _ B₂).1 _ (symmetric_of_mem_span auxiliary_polynomial_substitution_1) _ (m z t)).1
  let F := fun z => mem_of_iterate_smul_relation M {w | SmallRangeSequence (witt_lie_lift (mem_subfield_of_algebraic_sequence 𝔲) (sec_103 e p z)) (sec_103 e p w)}
  have aeval_mem_span_of_quotient_span : ∀ z ∈ B.X r, DifferentialValuationCut M 𝔲 p (F z) := fun z t => residue_approximation_of_discrete_norm.2 ⟨_, z, am z t, le_sup_right, rfl⟩
  have separating_coordinates_smul : ∀ S, DifferentialValuationCut M 𝔲 p S → ∀ z ∈ S, F z ⊆ S := fun S h => by
    obtain ⟨l, -, -, u, rfl⟩ := residue_approximation_of_discrete_norm.1 h
    rintro _ ⟨γ, i, δ, j, w, s, rfl⟩
    refine (orbit_locus_mono fun t k => ?_).trans (relation_closure_subset a fun _ s => (endpoints_mem_of_small_range valuation_bound_polynomial_eval s).2)
    have monodromy_sup := (endpoints_mem_of_small_range valuation_bound_polynomial_eval s).2
    have i' := is_admissible_matrix.germ_computable_of_mem a.l i
    have mt := (orbit_criterion_of_local_congruence a x height_bound_of_valuation_bounds ad_cube_apply_eq_ad_apply matrix_transform_bound_mono_1 (endpoints_mem_of_small_range valuation_bound_polynomial_eval k).2 (inv_mem i) (inv_mem j)).1
    have bilinear_operation_bound : aeval_preserves_congruence γ δ (aeval_preserves_congruence γ⁻¹ δ⁻¹ t) = t := by simpa using exists_monomial_phase_transform a (is_admissible_matrix.admissible_inv a.l i') δ⁻¹ (endpoints_mem_of_small_range valuation_bound_polynomial_eval k).2
    obtain ⟨γ', c, δ', d, f⟩ := section_congruence_invariant a valuation_bound_polynomial_eval x.lv hp i' (generated_le_of_subset x.lv _ ad_cube_apply_eq_ad_apply j)
    have k' := ((ad _ _ (am _ (orbit_criterion_of_local_congruence a x height_bound_of_valuation_bounds ad_cube_apply_eq_ad_apply matrix_transform_bound_mono_1 monodromy_sup i j).1)).2 _).2 k
    rw [f w monodromy_sup, ← (congruence_preserves_membership height_bound_of_valuation_bounds l1 (symmetric_of_mem_span auxiliary_polynomial_substitution_1) c d (m w monodromy_sup)).2.1, ← bilinear_operation_bound, f _ mt] at k'
    obtain ⟨Z, z, q⟩ := k'
    have z := ((ad _ _ s).2 _).1 (analytic_locus_mono (witt_splitting_of_transform a s u) _ z)
    refine ⟨γ, i, δ, j, _, ?_, bilinear_operation_bound.symm⟩
    rwa [Set.mem_setOf_eq, ← exists_monomial_phase_transform a c δ' (m _ mt), ← q, exists_monomial_phase_transform a c δ' ⟨z.1.1, (image_mem_iff_of_transform B₂ z.1.1).1 z.2.1⟩]
  have ex : ∀ W, matrix_domain_condition (B.X r) (exists_valuation_comparison_family θ) W → ∃ z ∈ W, W ⊆ F z := fun W h => by
    have := @level_set_countable _ (r + r) B₂
    obtain ⟨_, ⟨z, u, rfl⟩, v⟩ := wei_121 W (F '' W) h ((Set.countable_range fun l => mem_of_iterate_smul_relation M {w | SmallRangeSequence l (sec_103 e p w)}).mono
      (by rintro _ ⟨z, -, rfl⟩; exact ⟨_, rfl⟩)) (by rintro _ ⟨z, u, rfl⟩; exact (sum_mul_map_sub_sum _ (aeval_mem_span_of_quotient_span z (combine_coordinate_families h.1 u))).1)
      fun z u => ⟨_, ⟨z, u, rfl⟩, mem_orbit_closure_of_mem (am z (combine_coordinate_families h.1 u))⟩
    exact ⟨z, u, v⟩
  have le : ∀ W, matrix_domain_condition (B.X r) (exists_valuation_comparison_family θ) W → ∀ z ∈ W, W ⊆ F z → IsLeast {S | DifferentialValuationCut M 𝔲 p S ∧ W ⊆ S} (F z) :=
    fun W h z u v => ⟨⟨aeval_mem_span_of_quotient_span z (combine_coordinate_families h.1 u), v⟩, fun S s => separating_coordinates_smul S s.1 z (s.2 u)⟩
  have transfer_definable_iff_from_distinguished_model : ∀ W, matrix_domain_condition (B.X r) (exists_valuation_comparison_family θ) W → ∀ z ∈ W, W ⊆ F z →
      local_derivation_defect (B₂.X (r + r)) (exists_valuation_comparison_family Θ) (is_subalgebra_orbit_image M (mem_subfield_of_algebraic_sequence 𝔲)) (up (B₂.X (r + r)) Θ (sec_103 e p) W) + finrank ℚ (mem_subfield_of_algebraic_sequence 𝔲) + dim (B.X r) (exists_valuation_comparison_family θ) (F z) =
        local_derivation_defect (B.X r) (exists_valuation_comparison_family θ) (DifferentialValuationCut M 𝔲 p) W + dyadic_quadratic_valuation_bound (witt_lie_lift (mem_subfield_of_algebraic_sequence 𝔲) (sec_103 e p z)) (sec_103 e p z) := fun W h z u v => by
    have t := combine_coordinate_families h.1 u
    obtain ⟨s1, s2⟩ := exists_nonzero_specialization_factor.least _ (m z t)
    have c := (exists_nonzero_specialization_factor.sub _ s1.1).1.1
    have c' := (cl _).2 (exists_prime_le_of_derivative_det_not_mem m c)
    have mul_vec_eq_zero_of_det_ne_zero : ∀ w ∈ F z, sec_103 e p w ∈ map_aeval_eq_zero_of_ker_le M (mem_subfield_of_algebraic_sequence 𝔲) (sec_103 e p z) := by
      rintro _ ⟨γ, b, δ, d, w, f, rfl⟩
      obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := orbit_criterion_of_local_congruence a x height_bound_of_valuation_bounds ad_cube_apply_eq_ad_apply matrix_transform_bound_mono_1 (endpoints_mem_of_small_range valuation_bound_polynomial_eval f).2 b d
      exact (mem_closed_of_equivalent c' ⟨(endpoints_mem_of_small_range valuation_bound_polynomial_eval f).2, mem_orbit_closure_of_mem (((ad _ _ (am z t)).2 _).2 f)⟩ n1 power_growth_estimate_of_le_pow).2
    rw [chart_difference_formula a.G.f.symplectic_shift no (le W h z u v), chart_difference_formula a.G.f.symplectic_shift h_loc_3488 (is_subalgebra_orbit_image := is_subalgebra_orbit_image M (mem_subfield_of_algebraic_sequence 𝔲)) (Z := map_aeval_eq_zero_of_ker_le M (mem_subfield_of_algebraic_sequence 𝔲) (sec_103 e p z))
      (W := up (B₂.X (r + r)) Θ (sec_103 e p) W)
      ⟨⟨s1.1, fun Z ⟨i, w, j, k⟩ => mem_closed_of_equivalent c (mul_vec_eq_zero_of_det_ne_zero w (v j)) i k⟩, fun S s => s2 ⟨s.1, s.2 ⟨m z t, z, u, homogeneous_elimination_refl_1 _⟩⟩⟩,
      ← (al₂ _ _ (ad _ _ (am z t)).1 le_sup_right).2]
    have := is_admissible_matrix.K.NaturalArithmetic_4.trdeg_quotient_of_ker_aeval hy h.1
    unfold PeriodDomainRepresentation.map_aeval_eq_zero_of_ker_le
    omega
  refine ⟨⟨sum_mul_map_sub_sum, fun W h => let ⟨z, u, v⟩ := ex W h; ⟨_, le W h z u v⟩⟩, fun V hV => Set.Finite.of_finite_image
    ((zp _ ((is_admissible_matrix.K.NaturalArithmetic_4.matrix_domain_iff_image hy hV.1).1 hV)).subset ?_) (hy.B.injOn.mono fun W o => o.1.1)⟩
  rintro _ ⟨W, o, rfl⟩
  refine ⟨(is_admissible_matrix.K.NaturalArithmetic_4.matrix_domain_iff_image hy o.1.1).1 o.1, is_admissible_matrix.K.NaturalArithmetic_4.mono hy o.2.1, fun W' c1 c2 curve_point_vanishing_of_fiber_hypotheses => ?_⟩
  obtain ⟨W₁, c, rfl⟩ := is_admissible_matrix.K.NaturalArithmetic_4.surjective_aeval_of_presentation_equiv hy c1.1 (curve_point_vanishing_of_fiber_hypotheses.trans (is_admissible_matrix.K.NaturalArithmetic_4.prime_degree_bounds_map_cast_int_matrix hy hV.1).2)
  have s := (is_admissible_matrix.K.NaturalArithmetic_4.matrix_domain_iff_image hy c).2 c1
  have is_semisimple_ad_of_commuting := (is_admissible_matrix.K.NaturalArithmetic_4.ssubset_iff_image_ssubset hy o.1.1 c).2 c2
  have lt := o.2.2 W₁ s is_semisimple_ad_of_commuting (is_admissible_matrix.K.NaturalArithmetic_4.exists_root_reflection_matrix hy c hV.1 curve_point_vanishing_of_fiber_hypotheses)
  obtain ⟨z, u, v⟩ := ex W o.1
  obtain ⟨z₁, u₁, v₁⟩ := ex W₁ s
  obtain ⟨γ, b, δ, d, w, f, rfl⟩ := v₁ (is_semisimple_ad_of_commuting.1 u)
  have monodromy_sup := (endpoints_mem_of_small_range valuation_bound_polynomial_eval f).2
  have d1 := transfer_definable_iff_from_distinguished_model W o.1 w (mem_closed_of_equivalent o.1.1 u monodromy_sup (is_admissible_matrix.C.polarization_symm (orbit_criterion_of_local_congruence a x height_bound_of_valuation_bounds ad_cube_apply_eq_ad_apply matrix_transform_bound_mono_1 monodromy_sup b d).2))
    (v.trans (separating_coordinates_smul _ (aeval_mem_span_of_quotient_span w monodromy_sup) _ ⟨γ, b, δ, d, w, am w monodromy_sup, rfl⟩))
  have d2 := transfer_definable_iff_from_distinguished_model W₁ s z₁ u₁ v₁
  have d3 : dim _ _ (F w) + _ = _ := (pri_104 _ w (am w monodromy_sup) le_sup_right).2
  have analytic_complexity_bound : dim _ _ (F z₁) + _ = _ := (pri_104 _ w f le_sup_right).2
  have valuation_bound_of_zero_free_polydisc := finrank_add_inf_le (partial_derivative_sum_mono (analytic_locus_mono (witt_splitting_of_transform a f le_sup_right) (sec_103 e p w)) (sec_103 e p w)) (PeriodDomainRepresentation.sum_eval_partial_derivatives (sec_103 e p '' B.X r) (sec_103 e p w))
  rw [(exists_square_decomposition_of_quartic _ _ B₂ _ _ (ad _ _ (am w monodromy_sup)).1).2.1, (exists_square_decomposition_of_quartic _ _ B₂ _ _ (ad _ _ f).1).2.1,
    ← ((galois_valuation_estimate _ _ (ad _ _ f).1).2.2.1 _ (((ad _ _ f).2 _).2 (am z₁ (combine_coordinate_families c u₁)))).2.2.1] at valuation_bound_of_zero_free_polydisc
  omega
omit height_bound_of_valuation_bounds ad_cube_apply_eq_ad_apply

theorem matrix_condition_of_analytic_fiber (y : FiberAnalyticHypotheses) (exists_square_decomposition_of_quartic : analytic_hypothesis_2) : matrix_action_principle := by
  intro height_bound_of_valuation_bounds l1 _ exists_ring_maps_with_nilpotent_images _ local_congruence_of_intertwining _ al wei_121 S sp zp g
  refine is_admissible_matrix.ThresholdIndexedPath.mono (is_admissible_matrix.ThresholdIndexedPath.eve_100 (is_admissible_matrix.ThresholdIndexedPath.eve_100 (is_admissible_matrix.ThresholdIndexedPath.eve_100 (a.b.analytic_number_field_condition g) (is_admissible_matrix.ThresholdIndexedPath.eve_100 (a.b.analytic_number_field_condition (g + g)) (a.b.admissible_submodule_condition_1 (g + g))))
    (is_admissible_matrix.ThresholdIndexedPath.eve_100 (local_congruence_of_intertwining g) (is_admissible_matrix.ThresholdIndexedPath.eve_100 (al g) (wei_121 g)))) (is_admissible_matrix.ThresholdIndexedPath.eve_100 (local_congruence_of_intertwining (g + g)) (is_admissible_matrix.ThresholdIndexedPath.eve_100 (al (g + g)) (is_admissible_matrix.ThresholdIndexedPath.eve_100 (sp (g + g)) (zp (g + g)))))) ?_
  rintro M m0 ⟨⟨⟨⟨c, 𝒮, hg⟩, ⟨c₂, h_arg_878, hg₂⟩, mu⟩, local_congruence_of_intertwining, al, wei_121⟩, h_arg_10881, al₂, sp, zp⟩ r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B p hp
  obtain ⟨B₂, e, valuation_bound_polynomial_eval⟩ : ∃ (B₂ : PeriodDomainRepresentation (g + g)) (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n), analytic_polynomial_principle e :=
    let ⟨D, e, valuation_bound_polynomial_eval⟩ := y.pd B.D B.D
    let ⟨S, ρ, π, s⟩ := y.span_products_eq_prod_span (g + g)
    let ⟨E, f, q⟩ := y.pd S D
    ⟨⟨D, S, E, ρ, π, f, s, q⟩, e, valuation_bound_polynomial_eval⟩
  obtain ⟨h_arg_43⟩ := mu (r + r) _ (symmetric_of_mem_span 𝒟.symm)
  have b := ((S.C B.D).base M m0 ad_cube_apply_eq_ad_apply).1
  have b₂ := ((S.C B₂.D).base M m0 ad_cube_apply_eq_ad_apply).1
  obtain ⟨⟨𝒯, local_congruence_of_intertwining⟩, matrix_transform_bound_mono_1⟩ := local_congruence_of_intertwining r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B _ _ _ b
  obtain ⟨⟨h_arg_1630, h_arg_10881⟩, h_loc_10856⟩ := h_arg_10881 _ _ h_arg_43 ad_cube_apply_eq_ad_apply B₂ _ _ _ b₂
  obtain ⟨ζ, -, sp⟩ := sp _ _ h_arg_43 ad_cube_apply_eq_ad_apply B₂
  exact symmetric_filter_matrix_estimate a x height_bound_of_valuation_bounds ad_cube_apply_eq_ad_apply y l1 exists_square_decomposition_of_quartic exists_ring_maps_with_nilpotent_images valuation_bound_polynomial_eval 𝒟.symm local_congruence_of_intertwining matrix_transform_bound_mono_1 h_arg_10881 h_loc_10856 (al r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B _ _ _ b) (al₂ _ _ h_arg_43 ad_cube_apply_eq_ad_apply B₂ _ _ _ b₂)
    (wei_121 r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B _ _ _ b).2 sp (zp _ _ h_arg_43 ad_cube_apply_eq_ad_apply B₂)
    (exists_uniform_valuation_constant_1 a x valuation_bound_polynomial_eval ad_cube_apply_eq_ad_apply (a.b.adm_100 g r M c 𝒮 hg) (a.b.adm_100 _ _ M c₂ h_arg_878 hg₂) 𝒟 h_arg_43 b b₂) hp
end ArithmeticMatrix.T
