import P.IsIntegralOfPrimeLocalTests_M63304
import P.UniformMatrixEstimateOfArithmetic_M83979
import P.PairingConditionOfAbsDetLe_M58197

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.G
open finite_scale_index finite_scale_index.L ArithmeticMatrix.L PeriodDomainRepresentation MvPolynomial Matrix
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators Closed_1 complex_point_set)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : PeriodDomainRepresentation g} {l : B.L r}

theorem exists_intermediate_normalizing_lie_algebra (a : EmbeddingWeightHypotheses) {𝔩 : SiegelGeometry.Lie (g + r)} (p : ∀ A ∈ 𝔩, is_admissible_matrix.rational_block_condition A) : ∃ 𝔮 : SiegelGeometry.Lie (g + r), (∀ A ∈ 𝔮, is_admissible_matrix.rational_block_condition A) ∧ 𝔩 ≤ 𝔮 ∧
    𝔮 ≤ 𝔩.normalizer ∧ ∀ T, is_admissible_matrix.lie_subspace_compatible 𝔩 T ↔ is_admissible_matrix.SmallRangeSequence 𝔮 T := by
  obtain ⟨𝔭, p1, p2⟩ := (a.l.module_condition_1 g r).2.1
  exact ⟨𝔭 ⊓ 𝔩.normalizer, fun A h => (p1 A).1 h.1, le_inf (fun A h => (p1 A).2 (p A h)) 𝔩.le_normalizer, inf_le_right, fun T =>
    ⟨fun h => (p2 T h.1).1.small_range_inf_normalizer a.l h, fun h => (((a.l.module_condition_1 g r).2.2 T h.1).2.2.2.1 _ p).2 ((h.transform_subobject_le_lie a.l).trans inf_le_right)⟩⟩
theorem canonical_height_box_estimate (a : EmbeddingWeightHypotheses) (polynomial_bound_of_canonical_heights : form_zero_locus_characterization) {x x₁ : B.P r} (n : lie_subspace_compatible l x) (n₁ : lie_subspace_compatible l x₁) : dyadic_quadratic_valuation_bound l x = dyadic_quadratic_valuation_bound l x₁ := by
  obtain ⟨𝔮, -, bracket_quadratic_form_le, definable_formula_exists_arrays, matrix_relation_of_mem⟩ := exists_intermediate_normalizing_lie_algebra a n.1.2.1
  obtain ⟨h_arg_4013, admissible_subobject, -, s, -⟩ := a.l.special_linear g r _ l.1 ⊥ _ ((matrix_relation_of_mem _).1 n₁.1) bracket_quadratic_form_le definable_formula_exists_arrays (doubled_bot_le a _)
  obtain ⟨T, tez_100, twm_100, -⟩ := s.ex _ ((matrix_relation_of_mem _).1 n.1)
  obtain ⟨T', analytic_tensor_entry, invariant_period_coefficient, -⟩ := s.ex _ ((matrix_relation_of_mem _).1 n₁.1)
  have e2 := (a.l.modular_compatibility_1 g r _ _ _ ⊥ _ _ _ s (doubled_bot_le a _) ((matrix_relation_of_mem _).1 n.1) tez_100 twm_100).2.1
  have finite_prime_condition_of_max_valuation_diff := (a.l.modular_compatibility_1 g r _ _ _ ⊥ _ _ _ s (doubled_bot_le a _) ((matrix_relation_of_mem _).1 n₁.1) analytic_tensor_entry invariant_period_coefficient).2.1
  have integral_polynomial_hypothesis_of_aux_conditions := ((matrix_relation_of_mem _).1 n.1).twice_valuation_bound_eq_lift_add_finrank a.l ((matrix_relation_of_mem _).1 n₁.1)
  have eval_zero_combination_eq_sq := twm_100.twice_valuation_bound_eq_lift_add_finrank a.l invariant_period_coefficient
  obtain ⟨c1, c2, -⟩ := lie_compatibility_and_bound_decomposition (B := B) a polynomial_bound_of_canonical_heights n.1
  obtain ⟨d1, d2, -⟩ := lie_compatibility_and_bound_decomposition (B := B) a polynomial_bound_of_canonical_heights n₁.1
  have curve_point_vanishing_of_fiber_hypotheses := valuation_bound_le_of_compatible c1 d1.1
  have integer_ring_criterion_of_saturation := valuation_bound_le_of_compatible d1 c1.1
  have curve_point_bound_of_auxiliary_bounds := valuation_bound_le_of_compatible (exists_kernel_factorization_preimage a polynomial_bound_of_canonical_heights n).1 n₁.2.1
  have valuation_extension_of_approximation := valuation_bound_le_of_compatible (exists_kernel_factorization_preimage a polynomial_bound_of_canonical_heights n₁).1 n.2.1
  rw [L.twice_valuation_bound_eq_lift_add_finrank a n.1.2.1, L.twice_valuation_bound_eq_lift_add_finrank a n.1.2.1]; omega
theorem mem_residue_iff_ad_vanishes {E E₂ : IsHypersurfacePresentation} {f f' : Fin E.n → Fin E₂.n} (i : L.FiniteRelationWitnesses E₂ E f) (i' : L.FiniteRelationWitnesses E₂ E f') {U : RootCorootAxioms E.n} (s : E.Sub U) :
    ∃ G, E₂.Sub G ∧ ∀ z, z ∈ derivation_residue_set G ↔ (∀ x ∈ U, ad E.L ℝ (z ∘ f) *ᵥ cartier_operator_of_perfect_field x ∈ derivation_residue_set U) ∧ z ∘ f' - z ∘ f ∈ derivation_residue_set U := by
  refine ⟨bilinear_operation_bound f (isi_100 E U U) ⊓ U.comap (LinearMap.funLeft ℚ ℚ f' - LinearMap.funLeft ℚ ℚ f),
    fun a u b v => ⟨i.fg_adjoin_and_is_transcendence_basis (subspace_of_adjoint_constraint le_rfl) a u.1 b v.1, ?_⟩, fun z => ?_⟩
  · have u1 : a ∘ f' - a ∘ f ∈ U := u.2
    have v1 : b ∘ f' - b ∘ f ∈ U := v.2
    show (ad E₂.L ℚ a *ᵥ b) ∘ f' - (ad E₂.L ℚ a *ᵥ b) ∘ f ∈ U
    rw [i, i']
    convert add_mem (s _ u1 _ v1) (sub_mem (u.1 _ v1) (v.1 _ u1)) using 1
    show _ = _ + (ad E.L ℚ (a ∘ f) *ᵥ _ - ad E.L ℚ (b ∘ f) *ᵥ _)
    rw [ad_mul_vec_eq_neg_swap (b ∘ f)]
    simp only [ad_sub_1, sub_mulVec, mulVec_sub]; abel
  · rw [derivation_residue_inf, Submodule.mem_inf, mem_pullback_iff_comp, mem_adjoint_constraint_iff]
    simp only [mem_real_span_of_rational_duals]
    refine and_congr_right fun _ => forall_congr' fun φ => Iff.of_eq (congrArg (· ∈ U) (funext fun k => ?_))
    simp [LinearMap.funLeft_apply]

theorem derivation_comparison_of_transcendence_basis (a : EmbeddingWeightHypotheses) (y₀ : FiberAnalyticHypotheses) (rel : theta_uniformity) : uniform_representation_condition fun g r M _ _ B κ _ θ => ∀ c₀ (l : B.L r),
    ∃ 𝓡 : Finset (MvPolynomial ((is_admissible_matrix.is_admissible_complex_matrix g r M × κ) ⊕ is_admissible_matrix.is_admissible_complex_matrix g r M × κ) ℂ), ∀ p ∈ B.X r, ∀ q ∈ B.X r, exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ p c₀ ≠ 0 →
      exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ q c₀ ≠ 0 → ((∀ f ∈ 𝓡, eval (Sum.elim (exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) c₀ p) (exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) c₀ q)) f = 0) ↔
        ∃ y, lie_subspace_compatible l y ∧ p ∈ mem_of_iterate_smul_relation M {y} ∧ q ∈ mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l y)) := fun g =>
  is_admissible_matrix.ThresholdIndexedPath.mono (is_admissible_matrix.ThresholdIndexedPath.eve_100 (rel g) (a.b.admissible_submodule_condition_1 g)) fun M _ ⟨rel, mu⟩ r _ _ h3 B κ _ θ 𝒯 b c₀ l => by
  by_cases ex : ∃ y, lie_subspace_compatible l y
  swap
  · exact ⟨{1}, fun p _ q _ _ _ => ⟨fun h => (one_ne_zero ((map_one _).symm.trans (h 1 (Finset.mem_singleton_self _)))).elim,
      fun ⟨y, h, _⟩ => (ex ⟨y, h⟩).elim⟩⟩
  obtain ⟨x₁, n₁⟩ := ex
  obtain ⟨𝒟⟩ := mu r ⊥ fun S u => by rw [show S = 0 from u]; exact isSymm_zero
  obtain ⟨𝔮, q0, bracket_quadratic_form_le, definable_formula_exists_arrays, matrix_relation_of_mem⟩ := exists_intermediate_normalizing_lie_algebra a n₁.1.2.1
  obtain ⟨𝔥, h_mem_1809⟩ := (a.l.analytic_continuity_1 g r g r).2.2.2 _ l.1 𝔮 q0 bracket_quadratic_form_le definable_formula_exists_arrays le_rfl
  obtain ⟨E₂, e₂, h₂⟩ := y₀.pd B.E B.E
  obtain ⟨G, g1, g2⟩ := mem_residue_iff_ad_vanishes (finite_witnesses_inl h₂) (finite_witnesses_comp_inr h₂) n₁.2.2.1
  obtain ⟨T, t1, t2⟩ := rel h3 r _ _ 𝒟 𝒟 B B E₂ e₂ 𝔥 G _ _ _ _ _ _ ⊤ h₂ b b le_top (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    fun Y hY => by
      obtain ⟨T, T', e, a1, a2, a3⟩ := (h_mem_1809 Y).1 hY
      refine ⟨T, T', e, fun Z z Z' z' => (h_mem_1809 _).2 ⟨Z, Z', rfl, a1.mem_auxiliary_sequence_of_small_range.1 (is_admissible_matrix.auxiliary_set_mono (doubled_bot_le a _) _ z),
        a2.mem_auxiliary_sequence_of_small_range.1 (is_admissible_matrix.auxiliary_set_mono (doubled_bot_le a _) _ z'), z'.1, ?_⟩⟩
      simpa using sub_mem (add_mem (is_admissible_matrix.mem_complexification_mono (doubled_bot_le a _) z'.2) a3.2) (is_admissible_matrix.mem_complexification_mono (doubled_bot_le a _) z.2)
  have exists_ring_maps_with_nilpotent_images : ∀ z z', LieFactorIsomorphism B B e₂ 𝔥 G z z' ↔ lie_subspace_compatible l z ∧ z' ∈ analytic_sequence_of_auxiliary_hypotheses l z := fun z z' => by
    have eva_104 := g2 (fib_100.thi_100 e₂ (B.image_kernel_factorizations z) (B.image_kernel_factorizations z'))
    rw [block_projection_1, project_tail_blocks] at eva_104
    refine ⟨fun ⟨c1, c2, _, curve_point_vanishing_of_fiber_hypotheses⟩ => ?_, fun w => ⟨(h_mem_1809 _).2 ⟨_, _, rfl, (matrix_relation_of_mem _).1 w.1.1,
      ((matrix_relation_of_mem _).1 w.1.1).mem_auxiliary_sequence_of_small_range.1 (is_admissible_matrix.auxiliary_set_mono bracket_quadratic_form_le _ w.2.1), w.2.1⟩, (h₂.2.1 _ _).2 ⟨w.1.2.1, w.2.2.1⟩, g1, eva_104.2 ⟨w.1.2.2.2, w.2.2.2⟩⟩⟩
    obtain ⟨T, T', e, a1, -, a3⟩ := (h_mem_1809 _).1 c1
    obtain ⟨rfl, rfl⟩ := polynomial_sum_injective e
    obtain ⟨m1, dot_product_singleton_words⟩ := (h₂.2.1 _ _).1 c2
    exact ⟨⟨(matrix_relation_of_mem _).2 a1, m1, n₁.2.2.1, (eva_104.1 curve_point_vanishing_of_fiber_hypotheses).1⟩, a3, dot_product_singleton_words, (eva_104.1 curve_point_vanishing_of_fiber_hypotheses).2⟩
  obtain ⟨d, hd⟩ : ∃ d, ∀ i, (𝒟.α i).degree = d := (isEmpty_or_nonempty _).elim (fun h => ⟨0, h.elim⟩) fun ⟨i⟩ => ⟨_, fun k => (𝒟.hom k i).1⟩
  let dependent_pair_germ_bound := fun i : Fin 𝒟.n × κ => rename (·, c₀.2) (monomial (𝒟.α i.1) (1 : ℂ)) * .X (c₀.1, i.2)
  have specialize_integer_variables : ∀ p, exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ p c₀ ≠ 0 → ∃ s, s ≠ 0 ∧ ∀ i, eval (exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) c₀ p) (dependent_pair_germ_bound i) = s * exists_generators_with_coordinate_ratios 𝒟.θ θ p i := fun p n =>
    have n := mul_ne_zero_iff.1 n
    ⟨_, mul_ne_zero (pow_ne_zero d (inv_ne_zero n.1)) (inv_ne_zero n.2), fun i => by
      rw [map_mul, eval_rename, eval_X, show exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) c₀ p ∘ (·, c₀.2) = (is_admissible_matrix.co M p.1 c₀.1)⁻¹ • is_admissible_matrix.co M p.1 from
        funext fun k => (mul_div_mul_right _ _ n.2).trans (div_eq_inv_mul _ _), finite_scale_index.G.hom (isHomogeneous_monomial _ (hd _)), eval_monomial,
        one_mul, show exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) c₀ p (c₀.1, i.2) = _ from (mul_div_mul_left _ _ n.1).trans (div_eq_inv_mul _ _),
        mul_mul_mul_comm]
      rfl⟩
  choose! k P hP using t1
  obtain ⟨𝓡, h_arg_4529⟩ := finite_scale_index.G.exists_finite_vanishing_test_1 ((fun F => bind₁ (fun i => rename Sum.inl (dependent_pair_germ_bound i.1) * rename Sum.inr (dependent_pair_germ_bound i.2)) (@P F)) '' T)
  refine ⟨𝓡, fun p hp q hq p0 q0 => (h_arg_4529 _).trans (Iff.trans ?_ ((Set.ext_iff.1 t2 (p, q)).symm.trans ?_))⟩
  · obtain ⟨s, s0, e⟩ := specialize_integer_variables p p0
    obtain ⟨s', s1, e'⟩ := specialize_integer_variables q q0
    refine Set.forall_mem_image.trans ((forall₂_congr fun F u => ?_).trans (and_iff_right ⟨hp, hq⟩).symm)
    simp only [is_admissible_matrix.eval_bind_2, map_mul, finite_scale_index.G.flat_step_of_bounded_projectors, finite_scale_index.G.eval_eval_rename, e, e', mul_mul_mul_comm s]
    rw [congrFun (hP u).2.2 (p, q)]
    exact (iff_of_eq (congrArg (· = 0) (finite_scale_index.G.hom (hP u).1 (s * s') _))).trans (mul_eq_zero.trans
      (or_iff_right (pow_ne_zero _ (mul_ne_zero s0 s1))))
  · simp only [Set.mem_setOf_eq, exists_ring_maps_with_nilpotent_images]
    refine ⟨fun ⟨_, z, c1, z', c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ => ?_, fun ⟨y, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ => ?_⟩
    · obtain ⟨_, rfl, d1, -⟩ := exists_mutual_orbit_representative a (Set.singleton_subset_iff.2 hp) c1
      obtain ⟨_, rfl, d2, -⟩ := exists_mutual_orbit_representative a (Set.singleton_subset_iff.2 hq) c2
      exact ⟨z, curve_point_vanishing_of_fiber_hypotheses, d1, orbit_locus_mono (Set.singleton_subset_iff.2 integer_ring_criterion_of_saturation) d2⟩
    · obtain ⟨_, rfl, d1, -⟩ := exists_mutual_orbit_representative a (Set.singleton_subset_iff.2 (mem_of_image_kernel c1.1.1 c1.2.1)) c2
      obtain ⟨z', d2, d3, -⟩ := exists_mutual_orbit_representative a (fun z u => mem_of_image_kernel u.1.1 u.2.1) curve_point_vanishing_of_fiber_hypotheses
      exact ⟨⟨hp, hq⟩, _, d1, z', d3, c1, d2⟩
end ArithmeticMatrix.G
