import P.ValuationExtensionCondition_M48103
import P.ExistsBoundedAnnihilatorOfAeval_M13361
import P.ArithmeticAction_M57438
import P.SemilinearDegreeTransfer_M63646
import P.TrdegOfIndependentCoordinatePolynomial_M99357

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArithmeticMatrix.D
open Matrix Module finite_scale_index finite_scale_index.L ArithmeticMatrix.L
open finite_scale_index.fib_100.coordinate_neighborhood (commute_or_bounded_common_multiple exists_differential_span_certificate_1 PadicComplexRealization IntegralLieBracketBasis CompatibleLevelOperators rational_common_multiple_cast rational_coordinate_cast projective_line_zero_count congruent_iff_reduction_eq)
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal GermExpressionBound PlaceSpecialization upper_half_plane_condition_1 exi_130 complex_of_rooted_direction_system exists_derivation_over_algebraic_extension toR congruent_at_prime RationalAndLocalMatrixData DifferentialHeightData)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem embedding_comparison_of_general_type (y : FiberAnalyticHypotheses) : valued_extension_condition_7 := fun g D =>
  let ⟨LieDirectSumDecomposition, ρ, π, s⟩ := y.span_products_eq_prod_span g
  let ⟨E, e, p⟩ := y.pd LieDirectSumDecomposition D
  ⟨⟨D, LieDirectSumDecomposition, E, ρ, π, e, s, p⟩, rfl⟩

theorem polynomial_bound_of_canonical_heights (a : EmbeddingWeightHypotheses) : form_zero_locus_characterization := by
  rintro g D _ π s
  obtain ⟨b, rfl, h⟩ := exists_differential_span_certificate_1 s
  have i : Function.Injective (commute_or_bounded_common_multiple ℝ b) := h.common_multiple_map_injective
  have ex : ∀ U, D.Sub U → ∃ 𝔥 : SiegelGeometry.Lie g, upper_half_plane_condition_1 𝔥 ∧ U = 𝔥.toSubmodule.comap (commute_or_bounded_common_multiple ℚ b) := fun U u =>
    ⟨⟨U.map (commute_or_bounded_common_multiple ℚ b), by rintro _ _ ⟨x, p, rfl⟩ ⟨x', p', rfl⟩; exact ⟨_, u x p x' p', h.exists_integral_commutator_expansion x x'⟩⟩,
      by rintro _ ⟨x, -, rfl⟩; exact h.integral_matrix_over_ring x, (Submodule.comap_map_eq_of_injective h.common_multiple_map_injective U).symm⟩
  have sub : ∀ 𝔥 : SiegelGeometry.Lie g, D.Sub (𝔥.toSubmodule.comap (commute_or_bounded_common_multiple ℚ b)) := fun 𝔥 x p x' p' => by
    show commute_or_bounded_common_multiple ℚ b _ ∈ 𝔥
    rw [h.exists_integral_commutator_expansion]; exact 𝔥.lie_mem p p'
  have mp : ∀ 𝔥 : SiegelGeometry.Lie g, upper_half_plane_condition_1 𝔥 → (derivation_residue_set (𝔥.toSubmodule.comap (commute_or_bounded_common_multiple ℚ b))).map (commute_or_bounded_common_multiple ℝ b) = SiegelGeometry.derivation_residue_set 𝔥 := fun 𝔥 q => by
    rw [derivation_residue_set, Submodule.map_span, Set.image_image]
    refine congrArg _ (Set.ext fun Y => ⟨?_, ?_⟩)
    · rintro ⟨x, p, rfl⟩; exact ⟨_, p, rational_common_multiple_cast x⟩
    · rintro ⟨A, p, rfl⟩
      obtain ⟨x, rfl⟩ := h.exists_specialization_preimage (q A p)
      exact ⟨x, p, (rational_common_multiple_cast x).symm⟩
  have m : ∀ 𝔥 : SiegelGeometry.Lie g, upper_half_plane_condition_1 𝔥 → ∀ y, (2 : ℝ) • commute_or_bounded_common_multiple ℝ b y ∈ SiegelGeometry.derivation_residue_set 𝔥 ↔ y ∈ derivation_residue_set (𝔥.toSubmodule.comap (commute_or_bounded_common_multiple ℚ b)) := fun 𝔥 q y => by
    rw [Submodule.smul_mem_iff _ two_ne_zero, ← mp 𝔥 q]
    exact ⟨fun ⟨z, p, e⟩ => i e ▸ p, fun p => ⟨y, p, rfl⟩⟩
  refine ⟨ex, fun τ t => ⟨?_, fun 𝔥 q => ⟨?_, Set.ext fun y => ⟨?_, fun u => ?_⟩, ?_⟩⟩⟩
  · obtain ⟨l, l'⟩ := (a.G.f.exponential_coordinates_2 g).2.2.2.2 τ t
    refine le_antisymm (sInf_le ⟨sub _, (m _ l.2.1 _).1 (h.complex_of_rooted_direction_system τ t ▸ l.2.2)⟩) ?_
    obtain ⟨-, u, v⟩ := small_range_sequence_of_det (h.bij.1 t)
    obtain ⟨𝔥, q, e⟩ := ex _ u
    rw [e] at v ⊢
    exact Submodule.comap_mono (l' 𝔥 (h.complex_of_rooted_direction_system τ t ▸ (m _ q _).2 v))
  · have e : ∀ x, complex_of_rooted_direction_system τ * toR (commute_or_bounded_common_multiple ℚ b x) - toR (commute_or_bounded_common_multiple ℚ b x) * complex_of_rooted_direction_system τ = (2 : ℝ) • commute_or_bounded_common_multiple ℝ b (ad D.L ℝ (π τ) *ᵥ cartier_operator_of_perfect_field x) := fun x => by
      rw [h.exists_integral_commutator_expansion, rational_common_multiple_cast, h.complex_of_rooted_direction_system τ t, smul_sub, smul_mul_assoc, mul_smul_comm]
    refine ⟨fun n => ⟨h.bij.1 t, sub _, fun x p => (m _ q _).1 (e x ▸ n.2.2 _ p)⟩, fun n => ⟨t, q, fun A p => ?_⟩⟩
    obtain ⟨x, rfl⟩ := h.exists_specialization_preimage (q A p)
    exact e x ▸ (m _ q _).2 (n.2.2 x p)
  · rintro ⟨τ', u, rfl⟩
    exact ⟨h.bij.1 u.1, (m _ q _).1 (by rw [map_sub, smul_sub, ← h.complex_of_rooted_direction_system τ t, ← h.complex_of_rooted_direction_system τ' u.1]; exact u.2)⟩
  · obtain ⟨τ', t', rfl⟩ := h.bij.2.2 u.1
    exact ⟨τ', ⟨t', by rw [h.complex_of_rooted_direction_system τ t, h.complex_of_rooted_direction_system τ' t', ← smul_sub, ← map_sub]; exact (m _ q _).2 u.2⟩, rfl⟩
  · have j := (((a.G.f.coefficient_norm_1 g).1 τ t).1)
    have ana_103 : ∀ w, commute_or_bounded_common_multiple ℝ b w ∈ SiegelGeometry.dist_le_of_approximates_linear τ ↔ w ∈ D.pp (π τ) := fun w => by
      show complex_of_rooted_direction_system τ * commute_or_bounded_common_multiple ℝ b w + commute_or_bounded_common_multiple ℝ b w * complex_of_rooted_direction_system τ = 0 ↔ _
      rw [h.complex_of_rooted_direction_system τ t] at j ⊢
      refine ⟨fun k => ⟨-(ad D.L ℝ (π τ) *ᵥ w), i ?_⟩, ?_⟩
      · have shifted_commutator_sandwich_eq_zero := congrArg (commute_or_bounded_common_multiple ℝ b (π τ) * ·) k
        have mul_106 := congrArg (· * commute_or_bounded_common_multiple ℝ b (π τ)) k
        have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := congrArg (· * commute_or_bounded_common_multiple ℝ b w) j
        simp only [mulVecLin_apply, h.exists_integral_commutator_expansion, map_neg, mul_add, add_mul, mul_sub, sub_mul, neg_mul, smul_mul_assoc, mul_smul_comm,
          mul_assoc, mul_zero, zero_mul, one_mul] at shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection ⊢
        linear_combination (norm := module) (3 / 2 : ℝ) • shifted_commutator_sandwich_eq_zero - (1 / 2 : ℝ) • mul_106 - ad_mul_vec_eq_inclusion_mul_ad_mul_projection
      · rintro ⟨z, rfl⟩
        have shifted_commutator_sandwich_eq_zero := congrArg (commute_or_bounded_common_multiple ℝ b z * ·) j
        have mul_106 := congrArg (· * commute_or_bounded_common_multiple ℝ b z) j
        simp only [mulVecLin_apply, h.exists_integral_commutator_expansion, mul_sub, sub_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm,
          mul_assoc, one_mul, mul_one] at shifted_commutator_sandwich_eq_zero mul_106 ⊢
        linear_combination (norm := module) (1 / 2 : ℝ) • mul_106 - (1 / 2 : ℝ) • shifted_commutator_sandwich_eq_zero
    rw [SiegelGeometry.dyadic_quadratic_valuation_bound, IsHypersurfacePresentation.dyadic_quadratic_valuation_bound, (Submodule.equivMapOfInjective _ i _).finrank_eq, ← mp 𝔥 q,
      show D.pp (π τ) = (SiegelGeometry.dist_le_of_approximates_linear τ).comap (commute_or_bounded_common_multiple ℝ b) from Submodule.ext fun w => (ana_103 w).symm, Submodule.map_inf_eq_map_inf_comap]

section
variable {g r : ℕ} (a : EmbeddingWeightHypotheses)
theorem lie_target_unique {G : ℕ} (γ : GermExpressionBound G) {𝔩 𝔨 h_loc_10035 : SiegelGeometry.Lie G} (c : RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔩 𝔨) (c' : RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔩 h_loc_10035) : 𝔨 = h_loc_10035 :=
  LieSubalgebra.ext _ _ fun A => (is_admissible_matrix.rational_and_local_matrix_data_symm γ c A).trans (is_admissible_matrix.rational_and_local_matrix_data_symm γ c' A).symm
theorem eq_zero_of_left_inverse_action {n : ℕ} (η : matrix_transformation_group n) : Function.Injective (arithmeticAction_1 η) := fun u v e => by
  have := congrArg (exists_congruent_lift_of_small_coordinates ℝ η⁻¹ *ᵥ ·) (show exists_congruent_lift_of_small_coordinates ℝ η *ᵥ u = exists_congruent_lift_of_small_coordinates ℝ η *ᵥ v from e)
  simpa only [mulVec_mulVec, (lift_mul_inv_and_inv_mul η).2, one_mulVec] using this
theorem action_matrix_mul_vec {n : ℕ} (η : matrix_transformation_group n) : (exists_positive_trace_ratio (inv_height_bound_iff_mul_mem η)).mulVec = arithmeticAction_1 η := funext fun y =>
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
include a
theorem siegel_action_compatible {γ : GermExpressionBound (g + r)} (h : is_admissible_matrix.laurent_series_compatible γ) {β : GermExpressionBound g} {v c} (e : exists_derivation_over_algebraic_extension γ.1 = is_admissible_matrix.rel_index_bound_and_finite_cover (exists_derivation_over_algebraic_extension β.1) v c) :
    (∀ T ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r, is_admissible_matrix.local_component_lifting (SiegelGeometry.arithmeticAction_1 γ.1 T) = SiegelGeometry.arithmeticAction_1 β.1 (is_admissible_matrix.local_component_lifting T)) ∧
      ∀ A, is_admissible_matrix.rational_block_condition A → is_admissible_matrix.algebraic_descent_of_valuation_tests (exists_derivation_over_algebraic_extension γ.1 * A * (exists_derivation_over_algebraic_extension γ.1)⁻¹) = exists_derivation_over_algebraic_extension β.1 * is_admissible_matrix.algebraic_descent_of_valuation_tests A * (exists_derivation_over_algebraic_extension β.1)⁻¹ := by
  obtain ⟨g1, -, g2⟩ := (a.l.group_field_condition g r).1 ℚ
  obtain ⟨c1, c2, -⟩ := a.l.continuous_group_condition g r
  have q := ((a.l.group_field_condition g r).2.2.1 γ h).1
  obtain ⟨β', s, v', c', auxiliary_polynomial_substitution_1, e'⟩ := (g1 _).1 q
  obtain rfl : β' = exists_derivation_over_algebraic_extension β.1 := by rw [← (g2 _ s v' c').1, ← e', e, (g2 _ ((a.G.f.matrix_nondegenerate g).2.1 β).1 v c).1]
  refine ⟨fun T u => ?_, fun A u => ?_⟩
  · have k := (c2 (is_admissible_matrix.local_component_lifting T) u.2 (is_admissible_matrix.elliptic_quotient_parameter T) _ (c1 T u).2.1).2.2.2.2 _ s v' c' auxiliary_polynomial_substitution_1
    rw [(c1 T u).1, ← e', ← (a.G.f.matrix_nondegenerate _).1, ← (a.G.f.matrix_nondegenerate _).1] at k
    rw [k]
    ext i j
    simp [is_admissible_matrix.local_component_lifting, is_admissible_matrix.field_range_le_of_ratios_generate]
  · obtain ⟨t, b, w, S, u', -, rfl⟩ := (theta_elimination_iff a).1 u
    have d := SymplecticGroup.symplectic_det q.1
    rw [e'] at d ⊢
    rw [(g2 _ s v' c').2.2 t b w S u', mul_nonsing_inv_cancel_right _ _ d, recover_common_denominator_parameter a, recover_common_denominator_parameter a]
end
open PeriodDomainRepresentation

theorem height_bound_of_valuation_bounds (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (y : FiberAnalyticHypotheses) (d : form_zero_locus_characterization) : hypersurface_action_compatibility := by
  rintro g r ⟨D, LieDirectSumDecomposition, E, _, π, e, s, p⟩
  obtain ⟨b, rfl, h⟩ := exists_differential_span_certificate_1 s
  obtain ⟨l1, exists_square_decomposition_of_quartic, -⟩ := y.lp LieDirectSumDecomposition D E e p
  have h_loc_14838 := a.G.f.matrix_nondegenerate
  have fa : ∀ (γ : GermExpressionBound (g + r)) (β : GermExpressionBound g) v c (u : matrix_transformation_group LieDirectSumDecomposition.n) δ (η : matrix_transformation_group E.n), is_admissible_matrix.laurent_series_compatible γ → exists_derivation_over_algebraic_extension γ.1 = is_admissible_matrix.rel_index_bound_and_finite_cover (exists_derivation_over_algebraic_extension β.1) v c → CompatibleLevelOperators b β.1 u.1 →
      η.1 = fib_100.block_diagonal_adjoint e u.1 δ.1 → ∀ T ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r, ∀ z, fib_100.thi_100 e (π (is_admissible_matrix.local_component_lifting (SiegelGeometry.arithmeticAction_1 γ.1 T))) (arithmeticAction_1 δ z) = arithmeticAction_1 η (fib_100.thi_100 e (π (is_admissible_matrix.local_component_lifting T)) z) :=
    fun γ β v c u δ η i q t k T m z => by rw [(siegel_action_compatible a i q).1 T m, h.arithmeticAction_1 h_loc_14838 t (τ := is_admissible_matrix.local_component_lifting T) m.2, fib_100.int_102.frame_action_compatibility k]
  refine ⟨fun γ i δ o => ?_, fun η o => ?_⟩
  swap
  · obtain ⟨u, def_101, δ, ist_100, k⟩ := (l1 3 η dvd_rfl).1 o
    obtain ⟨β, t⟩ := h.quadratic_form_le_of_weight_bound h_loc_14838 a.G.f.coefficient_norm_1 (((x.lv LieDirectSumDecomposition 3).1 u).1 def_101).1
    obtain ⟨γ, i, c, q, -⟩ := (a.l.group_field_condition g r).2.2.2 β 0 0 isSymm_zero
    exact ⟨γ, i, δ, ist_100, fun z m => fa γ β _ _ u δ η i q t k _ m.1 _⟩
  obtain ⟨-, β, v, c, q', q⟩ := (a.l.group_field_condition g r).2.2.1 γ i
  obtain ⟨u, weighted_projectors_mul_inverse, t⟩ := h.exists_derivative_preimage_of_closed h_loc_14838 β
  obtain ⟨η, k⟩ := exists_square_decomposition_of_quartic u δ
  have h_loc_2269 := (((x.lv D 3).1 δ).1 o).1
  have h_loc_2224 : finite_scale_index.real_matrix_condition E.L E.y₀ η := ⟨fun z => by
    obtain ⟨z, z', rfl⟩ := exists_frame_coordinates e z
    rw [k, block_diagonal_mul_vec_1, p.1, p.1, fib_100.int_102.block_diagonal_adjoint_mul, fib_100.int_102.block_diagonal_adjoint_mul, weighted_projectors_mul_inverse.1, h_loc_2269.1], Set.ext fun z => by
    constructor
    · rintro ⟨w, m, rfl⟩
      obtain ⟨w, w', rfl⟩ := exists_frame_coordinates e w
      rw [fib_100.int_102.frame_action_compatibility k]
      exact (p.2.1 _ _).2 ⟨weighted_projectors_mul_inverse.2.le ⟨w, ((p.2.1 _ _).1 m).1, rfl⟩, h_loc_2269.2.le ⟨w', ((p.2.1 _ _).1 m).2, rfl⟩⟩
    · intro m
      obtain ⟨z, z', rfl⟩ := exists_frame_coordinates e z
      obtain ⟨w, m1, rfl⟩ := weighted_projectors_mul_inverse.2.ge ((p.2.1 _ _).1 m).1
      obtain ⟨w', dot_product_singleton_words, rfl⟩ := h_loc_2269.2.ge ((p.2.1 _ _).1 m).2
      exact ⟨_, (p.2.1 _ _).2 ⟨m1, dot_product_singleton_words⟩, fib_100.int_102.frame_action_compatibility k⟩⟩
  have f := fa γ β _ _ u δ η i q t k
  refine ⟨η, h_loc_2224, fun cg => (l1 3 η dvd_rfl).2 ⟨u, ((x.lv LieDirectSumDecomposition 3).1 u).2 ⟨weighted_projectors_mul_inverse, congruent_iff_reduction_eq.2 ?_⟩, δ, o, k⟩,
    fun z m => ⟨⟨is_admissible_matrix.matrix_action_mem_of_maps_le a.G a.l i m.1, h_loc_2269.2.le ⟨_, m.2, rfl⟩⟩, f _ m.1 _⟩, fun l => ?_⟩
  · have t' := t.dist_le_of_rare_residue_error 3
    rw [q'] at t'
    rw [map_one]
    refine CompatibleLevelOperators.lift_unique_of_jacobian (h.modular_map_injective_of_pos three_pos) (mul_one 1) (fun z => ?_) .tendsto_of_flat_valuation_transfer
    rcases cg with cg | cg <;> simpa [SiegelGeometry.scaled_corrections_mem_valuation_subring.congruent_iff_eq_add_smul.1 cg] using t' z
  obtain ⟨𝔩, exists_alg_equiv_of_fixed_values⟩ := is_admissible_matrix.exists_rational_local_matrix_data a.G γ l.1
  obtain ⟨t1, -, t2⟩ := is_admissible_matrix.transfer_lie_bounds a.G a.l i exists_alg_equiv_of_fixed_values
  refine ⟨(𝔩, l.2.map (inv_height_bound_iff_mul_mem η).mulVecLin), exists_alg_equiv_of_fixed_values, rfl, fun N ⟨map_zeta_ratio_inv_action, N', determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ => ⟨t1 N map_zeta_ratio_inv_action, N', determinant_product_equations_of_fintype, local_approximation_bound.matrix_condition_map h_loc_2224 unit_equation_ratio_height_le⟩, fun z n => ?_⟩
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := t2 z.1 n.1.1
  have L := fun U => x.lie_compatible_arithmetic_action E E _ U (fib_100.thi_100 e (π (is_admissible_matrix.local_component_lifting z.1)) z.2) ((x.lv E 3).2 η h_loc_2224)
  simp only [action_matrix_mul_vec, ← f _ n.1.1] at L
  obtain ⟨m1, dot_product_singleton_words, -, ad_cube_apply_eq_ad_apply, -⟩ := L _ n.2
  refine ⟨⟨n1 n.1, m1⟩, fun w => ⟨power_growth_estimate_of_le_pow w.1, m1.1, m1.2.1, (map_mem_of_generators_mem _).ge ⟨_, w.2.2.2, (congrFun (action_matrix_mul_vec η) _).trans (f _ n.1.1 _).symm⟩⟩,
    Set.ext fun w => ⟨?_, fun m => ?_⟩, ?_, ?_⟩
  · rintro ⟨w, m, rfl⟩
    exact ⟨polynomial_bound_by_sixth_power.le ⟨_, m.1, rfl⟩, dot_product_singleton_words.le ⟨_, m.2, (f _ m.1.1 _).symm⟩⟩
  · obtain ⟨T, w⟩ := w
    obtain ⟨T, def_101, rfl⟩ := polynomial_bound_by_sixth_power.ge m.1
    obtain ⟨w, -, rfl⟩ := h_loc_2269.2.ge ((p.2.1 _ _).1 m.2.1).2
    obtain ⟨w', ist_100, matrix_criterion_of_valuation_reduction⟩ := dot_product_singleton_words.ge m.2
    obtain rfl := eq_zero_of_left_inverse_action η (matrix_criterion_of_valuation_reduction.trans (f _ def_101.1 _))
    exact ⟨(T, w), ⟨def_101, ist_100⟩, rfl⟩
  · have n' := n1 n.1
    have sβ := ((h_loc_14838 g).2.1 β).1
    have h_loc_12375 := SymplecticGroup.symplectic_det sβ
    have cp : RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension β.1) (exi_101 l.1) (exi_101 𝔩) := fun A => by
      rw [common_denominator_congruence a n.1.2.1, common_denominator_congruence a n'.2.1]
      refine ⟨?_, fun ⟨A', def_101, ist_100⟩ => ?_⟩
      · rintro ⟨A, def_101, rfl⟩
        exact ⟨_, (exists_alg_equiv_of_fixed_values A).1 def_101, (siegel_action_compatible a i q).2 A (n.1.2.1 A def_101)⟩
      · have matrix_criterion_of_valuation_reduction := (is_admissible_matrix.rational_and_local_matrix_data_symm γ exists_alg_equiv_of_fixed_values A').1 def_101
        have h_loc_20501 := SymplecticGroup.symplectic_det ((h_loc_14838 _).2.1 γ).1
        have := (siegel_action_compatible a i q).2 _ (n.1.2.1 _ matrix_criterion_of_valuation_reduction)
        rw [is_admissible_matrix.inverse_matrix_mul_self, nonsing_inv_nonsing_inv _ h_loc_20501] at matrix_criterion_of_valuation_reduction this
        rw [← mul_assoc, mul_nonsing_inv_cancel_left _ _ h_loc_20501, mul_nonsing_inv_cancel_right _ _ h_loc_20501, ist_100] at this
        refine ⟨_, matrix_criterion_of_valuation_reduction, ?_⟩
        have := congrArg (fun X => (exists_derivation_over_algebraic_extension β.1)⁻¹ * (X * exists_derivation_over_algebraic_extension β.1)) this
        simpa only [nonsing_inv_mul_cancel_right _ _ h_loc_12375, nonsing_inv_mul_cancel_left _ _ h_loc_12375] using this.symm
    have e1 := (((a.G.f.siegel_group_condition g _ sβ).2.2 _ _ cp).2.2 (is_admissible_matrix.local_component_lifting z.1) n.1.1.2).2.2.2.2
    rw [← (h_loc_14838 g).1, ← (siegel_action_compatible a i q).1 _ n.1.1] at e1
    have e2 := (lie_subspace_compatible_lift a n.1).2.1
    have spe_100 := (lie_subspace_compatible_lift a n').2.1
    have finite_prime_condition_of_max_valuation_diff := (L _ (exists_kernel_factorization_preimage a d n).1).2.2.1
    rw [twice_valuation_bound_eq_lift_add_finrank a n.1.2.1, twice_valuation_bound_eq_lift_add_finrank a (by exact n'.2.1)]
    refine congrArg₂ _ (show is_admissible_matrix.dyadic_quadratic_valuation_bound (𝔩 ⊓ o153732 g r) (SiegelGeometry.arithmeticAction_1 γ.1 z.1) = _ by omega) (Eq.trans (congrArg (E.dyadic_quadratic_valuation_bound · _) ?_) finite_prime_condition_of_max_valuation_diff)
    rw [affine_lie_morphism_of_torsion_fixed, affine_lie_morphism_of_torsion_fixed, Submodule.map_inf_eq_map_inf_comap]
    refine congrArg (fun V => Submodule.map _ (_ ⊓ V)) (Submodule.ext fun w => ?_)
    obtain ⟨w, w', rfl⟩ := exists_frame_coordinates e w
    show commute_or_bounded_common_multiple ℚ b ((inv_height_bound_iff_mul_mem η *ᵥ fib_100.thi_100 e w w') ∘ (e ∘ .inl)) ∈ exi_101 𝔩 ↔ commute_or_bounded_common_multiple ℚ b (fib_100.thi_100 e w w' ∘ (e ∘ .inl)) ∈ exi_101 l.1
    rw [inv_height_bound_iff_mul_mem, k, fib_100.int_102.map_block_diagonal_adjoint _ Int.cast_zero, block_diagonal_mul_vec_1, block_projection_1, block_projection_1, cp,
      show exists_derivation_over_algebraic_extension β.1 * _ = _ * exists_derivation_over_algebraic_extension β.1 from t.map (Int.castRingHom ℚ) w, mul_nonsing_inv_cancel_right _ _ h_loc_12375]
    rfl
  · rintro 𝔲 rfl
    exact Prod.ext (lie_target_unique γ exists_alg_equiv_of_fixed_values (is_admissible_matrix.witt_lift_action_compatible a.G a.l i 𝔲 n.1.1)) ad_cube_apply_eq_ad_apply.symm

theorem exists_height_bound_of_surjective (κ κ' : Type) [Fintype κ] [Fintype κ'] [DecidableEq κ] {c t : ℝ} (hc : 0 < c) (ht : 1 ≤ t) : ∃ c' : ℝ, 0 < c' ∧
    ∀ (f : κ' → κ) (Q : Matrix κ' κ' ℝ) (R : Matrix κ κ ℝ) χ, f.Surjective → DifferentialHeightData c Q (χ ∘ f) →
      (∀ m m', m ⬝ᵥ R *ᵥ m' = t * ((m ∘ f) ⬝ᵥ Q *ᵥ (m' ∘ f))) → DifferentialHeightData c' R χ := by
  have shifted_commutator_sandwich_eq_zero : (1 : ℝ) ≤ t * ((Fintype.card κ' : ℝ) ^ 2 + 1) := one_le_mul_of_one_le_of_one_le ht (le_add_of_nonneg_left (by positivity))
  refine ⟨c / (t * ((Fintype.card κ' : ℝ) ^ 2 + 1)), by positivity, fun f Q R χ s ⟨tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient⟩ e => ?_⟩
  have p : ∀ i, 0 < χ i := s.forall.2 twm_100
  refine ⟨exists_endomorphism_of_transcendence_basis fun u v => ?_, p, fun i j => ?_, fun m => ?_⟩
  · rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, e, e, dotProduct_mulVec, ← mulVec_transpose, tez_100, dotProduct_comm]
  · have : c * |(Pi.single i 1 ∘ f) ⬝ᵥ Q *ᵥ (Pi.single j 1 ∘ f)| ≤ ∑ _p : κ', ∑ _q : κ', χ i := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)) hc.le).trans ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      by_cases u : f a = i <;> by_cases v : f b = j <;> simp [u, v, (p i).le]
      exact u ▸ analytic_tensor_entry a b
    rw [show R i j = Pi.single i 1 ⬝ᵥ R *ᵥ Pi.single j 1 by simp, e, abs_mul, abs_of_pos (one_pos.trans_le ht), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    nlinarith [mul_le_mul_of_nonneg_left this (zero_le_one.trans ht), p i]
  · obtain ⟨σ, r⟩ := s.hasRightInverse
    have n : ∀ i, 0 ≤ χ i * m i ^ 2 := fun i => mul_nonneg (p i).le (sq_nonneg _)
    have a1 : ∑ i, χ i * m i ^ 2 ≤ ∑ a, χ (f a) * m (f a) ^ 2 := by
      refine le_trans (le_of_eq ?_) (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.map ⟨σ, r.injective⟩) fun a => n (f a))
      simp only [Finset.sum_map, Function.Embedding.coeFn_mk, r _]
    have a2 := (mul_le_mul_of_nonneg_left a1 hc.le).trans (invariant_period_coefficient (m ∘ f))
    have a3 := Finset.sum_nonneg (s := Finset.univ) fun i _ => n i
    rw [e]
    exact (mul_le_mul_of_nonneg_right (div_le_self hc.le shifted_commutator_sandwich_eq_zero) a3).trans
      (a2.trans (le_mul_of_one_le_left ((mul_nonneg hc.le a3).trans a2) ht))
theorem smooth_bilinear_compact_bound {n : ℕ} (P Q : transform_compatible n ℝ) (u v : complex_coordinate_condition n ℝ) : u ⬝ᵥ (Pᵀ * Q * P) *ᵥ v = (P *ᵥ u) ⬝ᵥ Q *ᵥ P *ᵥ v := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem bilinear_form_eq_trace (D : IsHypersurfacePresentation) (y u v : complex_coordinate_condition D.n ℝ) : u ⬝ᵥ D.exists_exponential_summability y *ᵥ v =
    -(ad D.L ℝ u * ad D.L ℝ v).trace - 2 * (ad D.L ℝ u * ad D.L ℝ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v)).trace := by
  rw [← dot_killing_mul_vec_eq_trace_2, ← dot_killing_mul_vec_eq_trace_2, IsHypersurfacePresentation.exists_exponential_summability, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_add,
    mulVec_smul, dotProduct_neg, dotProduct_add, dotProduct_smul, smul_eq_mul, neg_add']
theorem block_adjoint_compatibility_1 (mul_vec_eq_zero_of_det_ne_zero : SiegelGeometry.TypeARootRelations) {D D' E : IsHypersurfacePresentation} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : fib_100.analytic_polynomial_principle e) {c : ℝ} (hc : 0 < c) : ∃ c' : ℝ, 0 < c' ∧
    ∀ P P' (η : matrix_transformation_group E.n) y y', η.1 = fib_100.block_diagonal_adjoint e P.1 P'.1 → D.CompatibleValuationFamily P c y → D'.CompatibleValuationFamily P' c y' → E.CompatibleValuationFamily η c' (fib_100.thi_100 e y y') := by
  obtain ⟨c', p, k⟩ := exists_height_bound_of_surjective (Fin E.n) (Fin D.n ⊕ Fin D'.n) hc le_rfl
  refine ⟨c', p, fun P P' η y y' q ⟨m, χ, w⟩ ⟨m', χ', w'⟩ => ⟨(h.2.1 _ _).2 ⟨m, m'⟩, fib_100.thi_100 e χ χ', k e _ _ _ e.surjective
    ((funext projection_eq_sub_sum : fib_100.thi_100 e χ χ' ∘ e = _).symm ▸ ((mul_vec_eq_zero_of_det_ne_zero _ _ c _ χ hc w).2 _ χ' w').2) fun u v => ?_⟩⟩
  obtain ⟨u, u', rfl⟩ := exists_frame_coordinates e u
  obtain ⟨v, v', rfl⟩ := exists_frame_coordinates e v
  have t : ∀ (A : transform_compatible D.n ℝ) B, (fib_100.block_diagonal_adjoint e A B).trace = A.trace + B.trace := fun A B => by
    simp [trace, ← e.sum_comp, block_diagonal_adjoint_apply]
  rw [(funext projection_eq_sub_sum : fib_100.thi_100 e u u' ∘ e = _), (funext projection_eq_sub_sum : fib_100.thi_100 e v v' ∘ e = _), fromBlocks_mulVec, smooth_bilinear_compact_bound, q,
    fib_100.int_102.map_block_diagonal_adjoint _ Int.cast_zero]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add, sumElim_dotProduct_sumElim, smooth_bilinear_compact_bound, bilinear_form_eq_trace, h.1, block_diagonal_mul_vec_1,
    fib_100.int_102.block_diagonal_adjoint_mul, t]
  ring
section
variable {κ : Type} [Fintype κ] [DecidableEq κ]
theorem symplectic_transform_formula (F : Matrix κ κ ℝ →ₗ[ℝ] Matrix κ κ ℝ) : LinearMap.trace ℝ _ F = ∑ p, ∑ q, F (single p q 1) p q := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (stdBasis ℝ κ κ), trace, Fintype.sum_prod_type]
  simp only [diag, LinearMap.toMatrix_apply, stdBasis_eq_single]
  simp [stdBasis]
theorem exists_combined_theta_data (A B : Matrix κ κ ℝ) (i j p q) : (A * (single i j (1 : ℝ) * B)) p q = A p i * B j q := by
  simp [mul_apply, single, ite_and]
omit [DecidableEq κ] in
theorem exists_bounded_integer_kernel_generators (S S' Q : Matrix κ κ ℝ) :
    (fun p : κ × κ => S p.1 p.2) ⬝ᵥ kroneckerMap (· * ·) Q Q *ᵥ (fun p => S' p.1 p.2) = (Sᵀ * (Q * S' * Qᵀ)).trace := by
  rw [show kroneckerMap (· * ·) Q Q *ᵥ (fun p => S' p.1 p.2) = fun p => (Q * S' * Qᵀ) p.1 p.2 from funext fun p => by
    simp only [mulVec, dotProduct, mul_apply, Fintype.sum_prod_type_right, Finset.sum_mul, kroneckerMap_apply, transpose_apply,
      mul_right_comm], dotProduct, Fintype.sum_prod_type_right]
  rfl
end
section
variable {g n : ℕ} {L : IntegralLieBracket n} {b : Fin n → upper_half_plane_relation g ℤ}
theorem transpose_eq_symplectic_mul {R : Type} [CommRing R] {A : upper_half_plane_relation g R} (h : PlaceSpecialization A) : Aᵀ = J (Fin g) R * A * J (Fin g) R := by
  have j := J_squared (Fin g) R
  unfold PlaceSpecialization at h
  have := congrArg (· * J (Fin g) R) h
  simp only [add_mul, mul_assoc, j, mul_neg, mul_one, zero_mul] at this
  rw [mul_assoc, neg_add_eq_zero.1 this]
theorem trace_pairing_of_idempotents (h : IntegralLieBracketBasis L b) (u v : complex_coordinate_condition n ℝ) : (ad L ℝ u * ad L ℝ v).trace = (2 * g + 2) * (commute_or_bounded_common_multiple ℝ b u * commute_or_bounded_common_multiple ℝ b v).trace := by
  obtain ⟨l, hl⟩ := (commute_or_bounded_common_multiple ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.common_multiple_map_injective)
  have j := J_squared (Fin g) ℝ
  have j' : ∀ X : upper_half_plane_relation g ℝ, J (Fin g) ℝ * (J (Fin g) ℝ * X) = -X := fun X => by rw [← mul_assoc, j, neg_one_mul]
  let pj : upper_half_plane_relation g ℝ →ₗ[ℝ] upper_half_plane_relation g ℝ := (2 : ℝ)⁻¹ • (LinearMap.id + LinearMap.mulLeft ℝ (J (Fin g) ℝ) ∘ₗ
    LinearMap.mulRight ℝ (J (Fin g) ℝ) ∘ₗ (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap)
  have p : ∀ X, pj X = (2 : ℝ)⁻¹ • (X + J (Fin g) ℝ * (Xᵀ * J (Fin g) ℝ)) := fun _ => rfl
  have p1 : ∀ x, l (pj (commute_or_bounded_common_multiple ℝ b x)) = x := fun x => by
    rw [p, transpose_eq_symplectic_mul (h.integral_matrix_over_ring x), mul_assoc, mul_assoc, j', j, mul_neg, neg_neg, mul_one, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]
    exact LinearMap.congr_fun hl x
  have p2 : ∀ X, commute_or_bounded_common_multiple ℝ b (l (pj X)) = pj X := fun X => by
    obtain ⟨x, e⟩ := h.exists_specialization_preimage (A := pj X) (by
      simp only [PlaceSpecialization, p, transpose_smul, transpose_add, transpose_mul, J_transpose, transpose_transpose, smul_mul_assoc, mul_smul_comm,
        add_mul, mul_add, mul_assoc, j', j, neg_mul, mul_neg, mul_one, neg_neg]
      module)
    rw [← e]; exact congrArg _ (LinearMap.congr_fun hl x)
  have e : toLin' (ad L ℝ u * ad L ℝ v) = (toLin' (ad L ℝ u * ad L ℝ v) ∘ₗ l ∘ₗ pj) ∘ₗ commute_or_bounded_common_multiple ℝ b := LinearMap.ext fun x => congrArg _ (p1 x).symm
  have is_term_binary_apply := transpose_eq_symplectic_mul (h.integral_matrix_over_ring u)
  have span_pow_le_derivation_filtration := transpose_eq_symplectic_mul (h.integral_matrix_over_ring v)
  have z : (commute_or_bounded_common_multiple ℝ b u).trace = 0 := by
    have := trace_transpose (commute_or_bounded_common_multiple ℝ b u)
    rw [is_term_binary_apply, trace_mul_comm, j', trace_neg] at this
    linarith
  rw [← trace_toLin'_eq, e, LinearMap.trace_comp_comm', symplectic_transform_formula]
  simp only [LinearMap.comp_apply, toLin'_apply, ← mulVec_mulVec, h.exists_integral_commutator_expansion, p2]
  generalize commute_or_bounded_common_multiple ℝ b u = A at *
  generalize commute_or_bounded_common_multiple ℝ b v = B at *
  have t1 : ∀ A B : upper_half_plane_relation g ℝ, ∑ p : power_series_order_ideal g, ∑ q : power_series_order_ideal g, (A * (single p q (1 : ℝ) * B)) p q = A.trace * B.trace := fun A B => by
    simp only [exists_combined_theta_data, trace, diag, Finset.sum_mul_sum]
  have t2 : ∀ A B : upper_half_plane_relation g ℝ, ∑ p : power_series_order_ideal g, ∑ q : power_series_order_ideal g, (A * (single q p (1 : ℝ) * B)) p q = (A * Bᵀ).trace := fun A B => by
    simp only [exists_combined_theta_data]; rfl
  have k : ∀ X, A * (B * pj X - pj X * B) - (B * pj X - pj X * B) * A = (2 : ℝ)⁻¹ • (A * B * (X * 1) - A * (X * B) - B * (X * A) +
      1 * (X * (B * A)) + (A * B * J _ ℝ * (Xᵀ * J _ ℝ) - A * J _ ℝ * (Xᵀ * (J _ ℝ * B)) - B * J _ ℝ * (Xᵀ * (J _ ℝ * A)) +
        J _ ℝ * (Xᵀ * (J _ ℝ * B * A)))) := fun X => by
    simp only [p, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_sub, sub_mul, mul_assoc, mul_one, one_mul]
    module
  simp only [k]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, transpose_single, t1, t2, z]
  simp only [transpose_mul, J_transpose, is_term_binary_apply, span_pow_le_derivation_filtration, mul_assoc, j', j, neg_mul, mul_neg, neg_neg, mul_one, trace_neg, trace_mul_comm B A,
    trace_one, Fintype.card_sum, Fintype.card_fin]
  push_cast
  ring
theorem exists_integral_symplectic_presentation (h : IntegralLieBracketBasis L b) : ∃ (f : power_series_order_ideal g × power_series_order_ideal g → Fin n) (P : matrix_transformation_group n), f.Surjective ∧ (∀ χ : power_series_order_ideal g → ℝ, ∃ χ' : Fin n → ℝ,
    χ' ∘ f = fun p => χ p.1 * χ p.2) ∧ ∀ m, commute_or_bounded_common_multiple ℝ b (P.1.map Int.cast *ᵥ m) * J (Fin g) ℝ = of fun p q => m (f (p, q)) := by
  have j := J_squared (Fin g) ℤ
  have auxiliary_polynomial_substitution_1 : ∀ i, (b i * J (Fin g) ℤ)ᵀ = b i * J (Fin g) ℤ := fun i => by
    rw [transpose_mul, J_transpose, transpose_eq_symplectic_mul (h.sp i), ← mul_assoc, ← mul_assoc, neg_mul, j, neg_neg, one_mul]
  let B : Matrix (Sym2 (power_series_order_ideal g)) (Fin n) ℤ := of fun k i => Sym2.lift ⟨b i * J (Fin g) ℤ, fun p q => congrFun₂ (auxiliary_polynomial_substitution_1 i) q p⟩ k
  have hB : ∀ (R : Type) [CommRing R] x p q, (B.map Int.cast *ᵥ x) s(p, q) = (commute_or_bounded_common_multiple R b x * J (Fin g) R) p q := fun R _ x p q => by
    have e : (J (Fin g) ℤ).map (Int.castRingHom R) = J (Fin g) R := by ext (i | i) (j | j) <;> simp [J, one_apply]
    rw [fib_100.coordinate_neighborhood.fixed_pair_count, Finset.sum_mul, Matrix.sum_apply, ← e, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, mul_comm]
    exact congrArg (x i * ·) (congrFun₂ (Matrix.map_mul (L := b i) (M := J (Fin g) ℤ) (f := Int.castRingHom R)) p q)
  have ex : ∀ k : Sym2 (power_series_order_ideal g), ∃ c, B *ᵥ c = Pi.single k 1 := fun k => by
    obtain ⟨S, s, e⟩ : ∃ S : upper_half_plane_relation g ℤ, Sᵀ = S ∧ ∀ p q, S p q = (Pi.single k 1 : _ → ℤ) s(p, q) :=
      ⟨of fun p q => (Pi.single k 1 : _ → ℤ) s(p, q), Matrix.ext fun p q => congrArg (Pi.single k 1 : _ → ℤ) Sym2.eq_swap, fun _ _ => rfl⟩
    obtain ⟨c, hc⟩ := h.lie_bracket_intertwining (-(S * J (Fin g) ℤ)) (by simp [PlaceSpecialization, s, J_transpose, mul_assoc])
    refine ⟨c, funext (Sym2.ind fun p q => (hB ℤ c p q).trans ?_)⟩
    rw [hc, neg_mul, mul_assoc, j, mul_neg, neg_neg, mul_one, e]
  choose c hc using ex
  have eval_eq_zero_of_aeval_eq_zero_of_indep : B * (of fun i k => c k i) = 1 := Matrix.ext fun k k' => (congrFun (hc k') k).trans (by rw [Pi.single_apply, one_apply])
  have valuation_det_le_of_span : (of fun i k => c k i) * B = 1 := fib_100.coordinate_neighborhood.exists_complex_absolute_value fun x => h.inj (fib_100.coordinate_neighborhood.analytic_growth_of_local_bounds (w' := -J (Fin g) ℤ) (by rw [mul_neg, j, neg_neg])
    (Matrix.ext fun p q => by
      rw [← hB, ← hB]
      show (B *ᵥ _) _ = (B *ᵥ _) _
      rw [mulVec_mulVec, ← Matrix.mul_assoc, eval_eq_zero_of_aeval_eq_zero_of_indep, Matrix.one_mul, one_mulVec]))
  generalize (of fun i k => c k i) = C at eval_eq_zero_of_aeval_eq_zero_of_indep valuation_det_le_of_span
  let e := indexEquivOfInv valuation_det_le_of_span eval_eq_zero_of_aeval_eq_zero_of_indep
  refine ⟨fun p => e.symm s(p.1, p.2), ⟨C.submatrix id e, B.submatrix e id, by rw [submatrix_mul_equiv, valuation_det_le_of_span, submatrix_id_id],
    by rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, eval_eq_zero_of_aeval_eq_zero_of_indep, submatrix_one_equiv]⟩,
    e.symm.surjective.forall.2 (Sym2.ind fun p q => ⟨(p, q), rfl⟩),
    fun χ => ⟨fun i => Sym2.lift ⟨fun p q => χ p * χ q, fun _ _ => mul_comm _ _⟩ (e i), funext fun p => by simp⟩,
    fun m => Matrix.ext fun p q => ?_⟩
  have : B.map (Int.cast : ℤ → ℝ) * C.map (Int.cast : ℤ → ℝ) = 1 :=
    (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans (by rw [eval_eq_zero_of_aeval_eq_zero_of_indep]; exact Matrix.map_one _ Int.cast_zero Int.cast_one)
  rw [← hB, Units.val_mk, ← submatrix_map, submatrix_mulVec_equiv, Function.comp_id, mulVec_mulVec, this, one_mulVec]
  rfl
end
theorem exists_uniform_reduced_period_bound (a : EmbeddingWeightHypotheses) {g : ℕ} {D : IsHypersurfacePresentation} {b : Fin D.n → upper_half_plane_relation g ℤ} {π} (h : PadicComplexRealization D b π) {c : ℝ} (hc : 0 < c) :
    ∃ (c' : ℝ) (P : matrix_transformation_group D.n), 0 < c' ∧ ∀ τ, SiegelGeometry.Med_100 c τ → D.CompatibleValuationFamily P c' (π τ) := by
  obtain ⟨c₁, p₁, k₁⟩ := a.G.f.integral_polynomials g c hc
  obtain ⟨c₂, p₂, k₂⟩ := exists_height_bound_of_surjective (Fin D.n) (power_series_order_ideal g × power_series_order_ideal g) (t := 2 * g + 2) (pow_pos p₁ 2) (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])
  obtain ⟨f, P, s, ch, e⟩ := exists_integral_symplectic_presentation h.toIntegralLieBracketBasis
  refine ⟨c₂, P, p₂, fun τ t => ⟨h.bij.1 t.1, ?_⟩⟩
  have w := (k₁ τ t).1
  obtain ⟨χ, q⟩ := ch (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im)
  refine ⟨χ, k₂ f _ _ χ s (q.symm ▸ ((a.G.f.type_a_root_relations _ _ _ _ _ p₁ w).2 _ _ w).1) fun u v => ?_⟩
  have j := (((a.G.f.coefficient_norm_1 g).1 τ t.1).1)
  have j' : ∀ X : upper_half_plane_relation g ℝ, J (Fin g) ℝ * (J (Fin g) ℝ * X) = -X := fun X => by rw [← mul_assoc, J_squared, neg_one_mul]
  rw [smooth_bilinear_compact_bound, bilinear_form_eq_trace, trace_pairing_of_idempotents h.toIntegralLieBracketBasis, trace_pairing_of_idempotents h.toIntegralLieBracketBasis, h.exists_integral_commutator_expansion, h.exists_integral_commutator_expansion, show (u ∘ f) ⬝ᵥ _ *ᵥ (v ∘ f) = _ from exists_bounded_integer_kernel_generators (of fun p q => u (f (p, q)))
    (of fun p q => v (f (p, q))) _, ← e, ← e, w.1, transpose_mul, transpose_eq_symplectic_mul (h.integral_matrix_over_ring _), J_transpose, SiegelGeometry.finite_type_of_open_fiber_point, h.complex_of_rooted_direction_system τ t.1]
  rw [h.complex_of_rooted_direction_system τ t.1] at j
  generalize commute_or_bounded_common_multiple ℝ b (π τ) = Y at *
  generalize commute_or_bounded_common_multiple ℝ b (_ *ᵥ u) = A
  generalize commute_or_bounded_common_multiple ℝ b (_ *ᵥ v) = B
  have shifted_commutator_sandwich_eq_zero := congrArg (fun X => (A * (X * B)).trace) j
  have mul_106 := congrArg (fun X => (A * (B * X)).trace) j
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, j', neg_mul, mul_neg, neg_neg, trace_sub, trace_neg, trace_smul,
    smul_neg, smul_eq_mul, one_mul, mul_one] at shifted_commutator_sandwich_eq_zero mul_106 ⊢
  linear_combination (-(g : ℝ) - 1) * (shifted_commutator_sandwich_eq_zero + mul_106)

theorem valuation_family_coefficient_transfer (a : EmbeddingWeightHypotheses) {D : IsHypersurfacePresentation} {P c c' z} (u : 0 < c') (v : c' ≤ c) : D.CompatibleValuationFamily P c z → D.CompatibleValuationFamily P c' z := fun ⟨m, χ, w⟩ =>
  ⟨m, χ, (a.G.f.type_a_root_relations _ Unit _ _ χ (u.trans_le v) w).1 _ u v⟩
theorem period_matrix_bound_mono (a : EmbeddingWeightHypotheses) {g r : ℕ} {c c' : ℝ} {T : WittCoordinateLift (g + r)} (u : 0 < c') (v : c' ≤ c) (h : is_admissible_matrix.period_matrix_bound_3 c T) : is_admissible_matrix.period_matrix_bound_3 c' T :=
  ⟨h.1, (a.G.f.siegel_integral_data g).2.1 _ _ _ u v h.2.1, h.2.2⟩

theorem matrix_condition_of_embedding_and_fiber (a : EmbeddingWeightHypotheses) (y : FiberAnalyticHypotheses) : valuation_extension_finite_matrix_condition := fun D D' E e h P P' _ hc =>
  let ⟨η, k⟩ := (y.lp D D' E e h).2.1 P P'
  let ⟨c', p, q⟩ := block_adjoint_compatibility_1 a.G.f.type_a_root_relations h hc
  ⟨η, c', p, fun z z' => q P P' η z z' k⟩

theorem matrix_condition_of_fiber_hypotheses (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (y : FiberAnalyticHypotheses) : finite_cover_by_compatible_pairs := by
  rintro g r ⟨D, LieDirectSumDecomposition, E, _, π, e, s, p⟩ P c hc
  obtain ⟨b, rfl, h⟩ := exists_differential_span_certificate_1 s
  obtain ⟨c₁, P₁, p₁, k₁⟩ := exists_uniform_reduced_period_bound a h hc
  obtain ⟨η, c₂, p₂, k₂⟩ := matrix_condition_of_embedding_and_fiber a y LieDirectSumDecomposition D E e p P₁ P _ (lt_min p₁ hc)
  obtain ⟨𝒞, f, k₃⟩ := x.exists_polynomial_relation_of_periodic D P c hc
  refine ⟨min c c₂, Prod.mk η '' 𝒞, lt_min hc p₂, f.image _, fun z m q => ?_⟩
  obtain ⟨t, u, v⟩ := k₃ _ q
  exact ⟨(η, t), ⟨t, u, rfl⟩, period_matrix_bound_mono a (lt_min hc p₂) (min_le_left _ _) m, v, valuation_family_coefficient_transfer a (lt_min hc p₂) (min_le_right _ _)
    (k₂ _ _ (valuation_family_coefficient_transfer a (lt_min p₁ hc) (min_le_left _ _) (k₁ _ m.2.1)) (valuation_family_coefficient_transfer a (lt_min p₁ hc) (min_le_right _ _) q))⟩

theorem level_product_equiv (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (y : FiberAnalyticHypotheses) : uniform_finite_valuation_pair_cover := fun g r B => by
  obtain ⟨c₀, p₀, k₀⟩ := a.G.red g
  obtain ⟨c₂, PP, p₂, k₂⟩ := x.red B.D
  have p := lt_min p₀ p₂
  choose c F p' f k using fun P => matrix_condition_of_fiber_hypotheses a x y g r B P _ p
  obtain ⟨c', p₃, k₃⟩ : ∃ c' : ℝ, 0 < c' ∧ ∀ P ∈ PP, c' ≤ c P := PP.eq_empty_or_nonempty.elim
    (fun e => ⟨1, one_pos, by simp [e]⟩) fun e => let ⟨P, _, u⟩ := PP.exists_min_image c e; ⟨c P, p' P, u⟩
  refine ⟨c', ⋃ P ∈ PP, F P, p₃, PP.finite_toSet.biUnion fun P _ => f P, fun z m => ?_⟩
  obtain ⟨γ, i, m'⟩ := (a.l.continuous_group_condition g r).2.2.2.2.2.2 c₀ k₀ _ m.1
  obtain ⟨δ, o, P, o', q⟩ := k₂ _ m.2
  obtain ⟨t, u, v1, v2, v3⟩ := k P (aeval_preserves_congruence γ δ z) (period_matrix_bound_mono a p (min_le_left _ _) m') (valuation_family_coefficient_transfer a p (min_le_right _ _) q)
  exact ⟨γ, i, δ, o, t, Set.mem_biUnion o' u, period_matrix_bound_mono a p₃ (k₃ P o') v1, v2, valuation_family_coefficient_transfer a p₃ (k₃ P o') v3⟩
end ArithmeticMatrix.D
