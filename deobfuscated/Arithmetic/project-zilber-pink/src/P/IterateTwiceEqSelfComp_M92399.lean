import P.ExistsNonzeroMinorAndLargerVanish_M81994
import P.EmbeddingWeightHypotheses_M35156
import P.NaturalScalarFamilyCondition_M31695

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.matrix_analytic_at.Eq
open Matrix Complex finite_scale_index
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift GermExpressionBound exists_derivation_over_algebraic_extension PlaceSpecialization)
open is_admissible_matrix (theta_coordinate_value_pow_four_transform bounded_aeval_of_common_denominator exists_uniform_bound_of_small_sq_integral toC bounded_doubled_coordinates is_projective_tensor_power IteratedIdealBounds spe_100 eval_sum_elim_eq_algebra_map_mul)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r : ℕ} {𝔲 : is_admissible_matrix.Sub r} {D : ApproximateRootTranslations n} {ρ : complex_coordinate_condition n ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ} {T : WittCoordinateLift (g + r)} {μ μ' : complex_coordinate_condition n ℂ}

theorem representation_rat_cast (K : Type) [Field K] [CharZero K] (x : complex_coordinate_condition n ℚ) : exi_111 ρ K (fun i => (x i : K)) = (ρ x).map Rat.cast := by
  rw [show ρ x = ∑ i, x i • ρ (Pi.single i 1) from (congrArg ρ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul])]
  ext i j
  simp [exi_111, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem to_complex_mul (A B : upper_half_plane_relation (g + r) ℚ) : toC (A * B) = toC A * toC B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem intertwine_transformed_weight {p} {γ : transform_compatible n ℤ} (h : period_map_absolute_value_bound ρ ℚ p (γ.map Int.cast)) (μ : complex_coordinate_condition n ℂ) :
    exi_111 ρ ℂ (γ.map Int.cast *ᵥ μ) * toC p = toC p * exi_111 ρ ℂ μ := by
  have q : ∀ x, exi_111 ρ ℚ x = ρ x := fun x => representation_rat_cast ℚ x
  have k : ∀ x : complex_coordinate_condition n ℚ, exi_111 ρ ℂ (γ.map Int.cast *ᵥ fun i => (x i : ℂ)) * toC p = toC p * exi_111 ρ ℂ fun i => (x i : ℂ) := fun x => by
    rw [show (γ.map Int.cast *ᵥ fun i => (x i : ℂ)) = fun i => (((γ.map (Int.cast : ℤ → ℚ) *ᵥ x) i : ℚ) : ℂ) from
      funext fun i => by simp [mulVec, dotProduct], representation_rat_cast, representation_rat_cast]
    have := congrArg toC (h.2.2 x)
    rwa [q, q, to_complex_mul, to_complex_mul] at this
  rw [pi_eq_sum_univ' μ]
  simp only [mulVec_sum, map_sum, Matrix.sum_mul, Matrix.mul_sum, mulVec_smul, map_smul, Matrix.smul_mul, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [show (Pi.single i 1 : complex_coordinate_condition n ℂ) = fun j => (((Pi.single i 1 : complex_coordinate_condition n ℚ) j : ℚ) : ℂ) from funext fun j => by
    simp only [Pi.single_apply]; split_ifs <;> simp]
  exact k _
theorem scalar_extension_image_eq_map {U : Set (complex_coordinate_condition n ℚ)} {𝔥 : SiegelGeometry.Lie (g + r)} (h : (𝔥 : Set (upper_half_plane_relation (g + r) ℚ)) = ρ '' U) :
    exists_uniform_bound_of_small_sq_integral 𝔥 = (is_admissible_matrix.rational_span ℂ U).map (exi_111 ρ ℂ) := by
  rw [is_admissible_matrix.rational_span, Submodule.map_span, is_admissible_matrix.exists_uniform_bound_of_small_sq_integral, h, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun x _ => (representation_rat_cast ℂ x).symm)
theorem ite_101 : (2 * I : ℂ) ≠ 0 := by simp
variable (a : EmbeddingWeightHypotheses)
include a
theorem etale_solution_arithmetic_action {β : GermExpressionBound (g + r)} (i : is_admissible_matrix.laurent_series_compatible β) {γ : transform_compatible n ℤ} (h : period_map_absolute_value_bound ρ ℚ (exists_derivation_over_algebraic_extension β.1) (γ.map Int.cast)) (u : EtaleSolution ρ T μ) :
    EtaleSolution ρ (SiegelGeometry.arithmeticAction_1 β.1 T) (γ.map Int.cast *ᵥ μ) := by
  have d : IsUnit (toC (exists_derivation_over_algebraic_extension β.1)).det := isUnit_det_of_right_inverse (B := toC (exists_derivation_over_algebraic_extension β⁻¹.1)) (by
    rw [← to_complex_mul, ← is_admissible_matrix.germ_value_mul, mul_inv_cancel]; simp [toC, exists_derivation_over_algebraic_extension])
  refine ⟨is_admissible_matrix.matrix_action_mem_of_maps_le a.G a.l i u.1, ?_⟩
  rw [(a.G.f.matrix_nondegenerate (g + r)).1, ((a.l.analytic_matrix_condition_20 g r T u.1).2.2.2 _ ((a.l.group_field_condition g r).2.2.1 β i).1).2.1, u.2, Matrix.mul_smul, Matrix.smul_mul,
    ← intertwine_transformed_weight h, mul_nonsing_inv_cancel_right _ _ d]
theorem valuation_operator_matrix_identity (auxiliary_polynomial_substitution_1 : ∀ S ∈ 𝔲, S.IsSymm) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (sp : PlaceSpecialization (is_admissible_matrix.exists_nonzero_twisted_power_sum (SiegelGeometry.complex_of_rooted_direction_system (is_admissible_matrix.local_component_lifting T)))) {Y} (y : Y ∈ exists_uniform_bound_of_small_sq_integral (bounded_doubled_coordinates g 𝔲)) :
    Y * is_admissible_matrix.transfer_invariant_valuation_predicate T - is_admissible_matrix.transfer_invariant_valuation_predicate T * Y = (2 * I) • Y ∧ ∃ T' ∈ theta_coordinate_value_pow_four_transform g r, is_admissible_matrix.transfer_invariant_valuation_predicate T' = is_admissible_matrix.transfer_invariant_valuation_predicate T + Y := by
  obtain ⟨a1, -, a3, -⟩ := a.l.scalar_field_condition g r
  have z : ∀ t (S S' : IteratedIdealBounds r ℂ), bounded_aeval_of_common_denominator 0 0 (0 : is_projective_tensor_power g r ℂ) S + t • bounded_aeval_of_common_denominator 0 0 (0 : is_projective_tensor_power g r ℂ) S' = bounded_aeval_of_common_denominator 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using (a1 ℂ 0 0 t 0 0 0 0 S S').1
  have z0 : bounded_aeval_of_common_denominator 0 0 (0 : is_projective_tensor_power g r ℂ) 0 = 0 := by simpa using z 1 0 0
  obtain ⟨S, evr_100, rfl⟩ : ∃ S : IteratedIdealBounds r ℂ, S.IsSymm ∧ Y = bounded_aeval_of_common_denominator 0 0 0 S := by
    induction y using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := (a3 𝔲 A).1 hA
      refine ⟨_, (auxiliary_polynomial_substitution_1 S hS).map Rat.cast, Matrix.ext fun i j => ?_⟩
      obtain ⟨i | i | i, rfl⟩ := (spe_100 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (spe_100 g r).surjective j <;>
        simp [toC, bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul]
    | zero => exact ⟨0, isSymm_zero, z0.symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨S, a, rfl⟩, S', b, rfl⟩ := And.intro hx hy
      exact ⟨_, a.add b, by simpa using z 1 S S'⟩
    | smul t x _ hx =>
      obtain ⟨S, a, rfl⟩ := hx
      exact ⟨_, a.smul t, by simpa [z0] using z t 0 S⟩
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, -⟩ := (a.l.continuous_group_condition g r).2.1 (is_admissible_matrix.local_component_lifting T) hT.2 (is_admissible_matrix.elliptic_quotient_parameter T) _ (((a.l.continuous_group_condition g r).1 T hT).2.1.add (evr_100.smul (-I / 2)))
  have k := fun c a v S' => (a1 ℂ c 0 1 a 0 v 0 S' S).1
  simp only [one_smul, mul_zero, smul_zero, add_zero] at k
  refine ⟨?_, _, c1, ?_⟩
  · have := z (2 * I) 0 S
    rw [z0, zero_add, zero_add] at this
    rw [(a.l.analytic_matrix_condition_20 g r T hT).2.2.1, (a1 ℂ 0 I 0 0 _ 0 _ S _).2.2.2.2 (by simp [PlaceSpecialization]) sp, this]
    simp only [is_admissible_matrix.bilinear_operation_bound, Matrix.zero_mul, Matrix.mul_zero, mul_zero, sub_self, smul_zero, zero_smul, add_zero, sub_zero, zero_add, transpose_zero]
  · rw [(a.l.analytic_matrix_condition_20 g r _ c1).2.2.1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, (a.l.analytic_matrix_condition_20 g r T hT).2.2.1, k, smul_add, smul_smul,
      show 2 * I * (-I / 2) = 1 by linear_combination (-1 : ℂ) * I_sq, one_smul, add_sub_right_comm]

theorem exists_polynomial_relations_of_integral (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (pt : etale_solution_specialization_lift) : valuation_restriction_neighborhood_condition := fun n g r 𝔲 D ρ T₀ μ₀ P h₀ M _ _ Γ _ im => by
  obtain ⟨inj, weierstrass_invariants_and_torsion_mem, exists_integral_commutator_expansion, -⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep n g r 𝔲 D ρ P ℂ
  have im_star_dot_mul_vec : ∀ 𝔥 : SiegelGeometry.Lie (g + r), (∀ A ∈ 𝔥, is_admissible_matrix.rational_block_condition A) → ∀ U : RootCorootAxioms n, (∀ x, x ∈ U ↔ ρ x ∈ 𝔥) → (𝔥 : Set (upper_half_plane_relation (g + r) ℚ)) = ρ '' U :=
    fun 𝔥 p U e => Set.ext fun A => ⟨fun m => let ⟨x, u⟩ := (P.mem_adjoin_iff_exists_preimage A).1 (p A m); ⟨x, (e x).2 (u ▸ m), u⟩, fun ⟨x, u, v⟩ => v ▸ (e x).1 u⟩
  have u0 := im_star_dot_mul_vec _ (((a.l.module_condition_1 g r).2.2 _ h₀.1).2.2.2.2.2 𝔲 P.u.1).2.1.2.1 _ P.u.2
  have unit_of_sub_mem_nonunits := fun T μ (h : EtaleSolution ρ T μ) Y => valuation_operator_matrix_identity (Y := Y) a P.u.1 h.1 (by
    obtain ⟨c, b, v, S, u, -, e⟩ := (weierstrass_invariants_and_torsion_mem _).1 ⟨_, (map_smul _ _ _).trans h.2.symm⟩
    rw [(a.l.analytic_matrix_condition_20 g r T h.1).2.2.1] at e
    rwa [((((a.l.scalar_field_condition g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1).1 e).2.1])
  have st : ∀ T μ, EtaleSolution ρ T μ → ∀ s ∈ is_admissible_matrix.rational_span ℂ (D.u : Set (complex_coordinate_condition n ℚ)), ∀ γ : transform_compatible n ℂ, (γ * (1 + ad D.L ℂ s)) *ᵥ μ = γ *ᵥ (μ + s) :=
    fun T μ h s m γ => by
      rw [← mulVec_mulVec, add_mulVec, one_mulVec, show ad D.L ℂ s *ᵥ μ = s from inj (smul_right_injective _ ite_101 (by
        show (2 * I) • _ = (2 * I) • _
        rw [exists_integral_commutator_expansion, smul_sub, ← Matrix.mul_smul, ← Matrix.smul_mul, ← h.2]
        exact (unit_of_sub_mem_nonunits T μ h _ ((scalar_extension_image_eq_map u0).ge ⟨s, m, rfl⟩)).1))]
  have e1 : ∀ T μ μ', EtaleSolution ρ T μ → (Eqv D Γ μ μ' ↔ ∃ T' ∈ SiegelGeometry.mem_of_iterate_smul_relation (is_admissible_matrix.iterated_ratio_analytic_criterion g r M) (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲) T), EtaleSolution ρ T' μ') := fun T μ μ' h => by
    constructor
    · rintro ⟨γ, m, s, m', rfl⟩
      obtain ⟨β, evr_100, blm_100⟩ := im.1 γ m
      have y := Submodule.smul_mem _ (2 * I) ((scalar_extension_image_eq_map u0).ge ⟨s, m', rfl⟩)
      obtain ⟨T₁, t1, t2⟩ := (unit_of_sub_mem_nonunits T μ h _ y).2
      rw [st T μ h s m']
      exact ⟨_, ⟨β, evr_100, T₁, ⟨t1, by rwa [t2, add_sub_cancel_left]⟩, rfl⟩,
        etale_solution_arithmetic_action a (is_admissible_matrix.germ_computable_of_mem a.l evr_100) blm_100 ⟨t1, by rw [t2, h.2, map_add, smul_add]⟩⟩
    · rintro ⟨_, ⟨β, m, T₁, w, rfl⟩, h'⟩
      obtain ⟨γ, evr_100, blm_100⟩ := im.2 β m
      obtain ⟨s, m', e⟩ := (scalar_extension_image_eq_map u0).le (Submodule.smul_mem _ (2 * I)⁻¹ w.2)
      refine ⟨γ, evr_100, s, m', ?_⟩
      rw [st T μ h s m']
      exact inj (smul_right_injective _ ite_101 (h'.2.symm.trans (etale_solution_arithmetic_action a (is_admissible_matrix.germ_computable_of_mem a.l m) blm_100
        ⟨w.1, by rw [map_add, smul_add, ← h.2, e, smul_inv_smul₀ ite_101, add_sub_cancel]⟩).2))
  have mollify_support_and_fderiv : ∀ (𝔥 : SiegelGeometry.Lie (g + r)) (U : RootCorootAxioms n), (𝔥 : Set (upper_half_plane_relation (g + r) ℚ)) = ρ '' U → (∀ μ ∈ exists_uniform_specialization_bounds D μ₀ U, ∃ T, EtaleSolution ρ T μ ∧ is_admissible_matrix.SmallRangeSequence 𝔥 T) ∧
      ∀ T, is_admissible_matrix.SmallRangeSequence 𝔥 T → ∃ μ ∈ exists_uniform_specialization_bounds D μ₀ U, EtaleSolution ρ T μ := fun 𝔥 U e => ⟨fun μ m =>
    (((pt n g r 𝔲 D ρ T₀ μ₀ P h₀).2 μ).1 m.1).imp fun T h => ⟨h, h.1, fun A u => (P.mem_adjoin_iff_exists_preimage A).2 ((e.le u).imp fun _ v => v.2),
      h.2 ▸ Submodule.smul_mem _ _ ((scalar_extension_image_eq_map e).ge ⟨μ, m.2, rfl⟩)⟩, fun T h => by
    obtain ⟨μ, m, v⟩ := (scalar_extension_image_eq_map e).le (Submodule.smul_mem _ (2 * I)⁻¹ h.2.2)
    have : EtaleSolution ρ T μ := ⟨h.1, by rw [v, smul_inv_smul₀ ite_101]⟩
    exact ⟨μ, ⟨((pt n g r 𝔲 D ρ T₀ μ₀ P h₀).2 μ).2 ⟨T, this⟩, m⟩, this⟩⟩
  have e2 : ∀ (𝔥 : SiegelGeometry.Lie (g + r)) (U : RootCorootAxioms n), (𝔥 : Set (upper_half_plane_relation (g + r) ℚ)) = ρ '' U → ∀ T, is_admissible_matrix.SmallRangeSequence 𝔥 T → bounded_doubled_coordinates g 𝔲 ≤ 𝔥 →
      is_admissible_matrix.exists_bounded_galois_extension (Eqv D Γ) (exists_uniform_specialization_bounds D μ₀ U) = {μ | ∃ T' ∈ SiegelGeometry.mem_of_iterate_smul_relation (is_admissible_matrix.iterated_ratio_analytic_criterion g r M) (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔥 T), EtaleSolution ρ T' μ} := fun 𝔥 U e T h u =>
    Set.ext fun μ' => ⟨fun ⟨μ, m, v⟩ => let ⟨T₁, t1, t2⟩ := (mollify_support_and_fderiv 𝔥 U e).1 μ m
      ((e1 T₁ μ μ' t1).1 v).imp fun _ w => ⟨is_admissible_matrix.orbit_locus_mono _ ((is_admissible_matrix.auxiliary_set_mono u _).trans (h.chart_fiber_eq t2).le) w.1, w.2⟩,
      fun ⟨T', ⟨β, m, T₁, w, v⟩, h'⟩ => let ⟨μ, t1, t2⟩ := (mollify_support_and_fderiv 𝔥 U e).2 T₁ (h.mem_auxiliary_sequence_of_small_range.1 w)
        ⟨μ, t1, (e1 T₁ μ μ' t2).2 ⟨T', ⟨β, m, T₁, is_admissible_matrix.mem_analytic_sequence_of_transform _ w.1, v⟩, h'⟩⟩⟩
  refine ⟨e1, fun S' => ⟨?_, ?_⟩⟩
  · rintro ⟨U, s, u, ⟨μ, m⟩, rfl⟩
    obtain ⟨𝔥, e⟩ : ∃ 𝔥 : SiegelGeometry.Lie (g + r), (𝔥 : Set (upper_half_plane_relation (g + r) ℚ)) = ρ '' U := ⟨⟨U.map ρ, by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨_, s x hx y hy, P.exists_integral_commutator_expansion x y⟩⟩, rfl⟩
    obtain ⟨T, -, h⟩ := (mollify_support_and_fderiv 𝔥 U e).1 μ m
    have le : bounded_doubled_coordinates g 𝔲 ≤ 𝔥 := fun A v => e.ge (Set.image_mono u (u0.le v))
    exact ⟨𝔥, T, h, le, e2 𝔥 U e T h le⟩
  · rintro ⟨𝔥, T, h, u, rfl⟩
    have e := im_star_dot_mul_vec 𝔥 h.2.1 (𝔥.toSubmodule.comap ρ) fun _ => Iff.rfl
    exact ⟨_, fun x m y m' => show ρ _ ∈ 𝔥 from P.exists_integral_commutator_expansion x y ▸ 𝔥.lie_mem m m', fun x m => u ((P.u.2 x).1 m),
      ((mollify_support_and_fderiv 𝔥 _ e).2 T h).imp fun _ v => v.1, (e2 𝔥 _ e T h u).symm⟩

end ArithmeticMatrix.matrix_analytic_at.Eq
