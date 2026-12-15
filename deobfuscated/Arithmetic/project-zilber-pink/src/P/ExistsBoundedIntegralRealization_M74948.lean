import P.WittLieLiftBot_M83407
import P.ThetaEliminationIff_M60021

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.complex_span_of_rational_vectors
open Matrix Complex NumberField SiegelGeometry SiegelGeometry.finite_place_chordal_distance_properties
open is_admissible_matrix.galois_equivariant_correspondence_growth (arithmetic_lie_lift OrthogonalMatrixSplitting)
open MatrixSubmoduleGeometry (period_endomorphism_algebra pairing_condition_of_abs_det_le)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem approx {ι : Type} [Fintype ι] [DecidableEq ι] (X : ℕ → Matrix ι ι ℤ) (U : Set (Matrix ι ι ℚ))
    (h : ∀ x, (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (φ : Matrix ι ι ℚ →ₗ[ℚ] Matrix κ κ ℚ) (W : Submodule ℚ _) (e : ℕ), 0 < e →
      (∀ L : ℕ, 0 < L → ∃ w ∈ W, ∃ z, (e : ℚ) • φ (pairing_condition_of_abs_det_le (X L)) = w + pairing_condition_of_abs_det_le ((L : ℤ) • z)) → φ x ∈ W) → x ∈ U) :
    ∃ e : ℕ, 0 < e ∧ ∀ L : ℕ, 0 < L → ∃ y, pairing_condition_of_abs_det_le y ∈ U ∧ MatrixSubmoduleGeometry.congruent_at_prime L (X (e * L)) y := by
  obtain ⟨S, hS, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℤ)
    {B : Matrix ι ι ℤ | ∀ L : ℕ, 0 < L → (L : ℤ) ∣ (B * X L).trace}).1 (IsNoetherian.noetherian _)
  obtain ⟨n, n0, k⟩ := (MatrixSubmoduleGeometry.com_109 ι).1 S
  refine ⟨n, n0, fun L h_loc_19327 => ?_⟩
  obtain ⟨y, h1, h2⟩ := k L (X (n * L)) fun B hB => by exact_mod_cast hS hB (n * L) (by positivity)
  refine ⟨y, h _ fun κ _ _ φ W m m0 H => (MatrixSubmoduleGeometry.double_annihilator W).le fun b hb => ?_, h2⟩
  obtain ⟨d, c, d0, hc⟩ := MatrixSubmoduleGeometry.exists_common_denominator_of_transcendental b
  let f := traceLinearMap κ ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ (pairing_condition_of_abs_det_le c) ∘ₗ ((m : ℚ) • φ)
  obtain ⟨a, B, a0, hB⟩ := MatrixSubmoduleGeometry.exists_common_denominator_of_transcendental (of fun j i => f (single i j 1))
  have t : ∀ x, ((B * x).trace : ℚ) = a * (pairing_condition_of_abs_det_le c * (m : ℚ) • φ (pairing_condition_of_abs_det_le x)).trace := fun x => by
    rw [← MatrixSubmoduleGeometry.matrix_action_eq_arithmetic_action_2, MatrixSubmoduleGeometry.coordinate_map_mul_vec, ← hB, Matrix.smul_mul, trace_smul]
    exact congrArg _ ((MatrixSubmoduleGeometry.sum_assignment_terms (RingHom.id ℚ) _ _).trans (MatrixSubmoduleGeometry.expand_linear_polynomial_difference f _).symm)
  have := t y
  rw [show (B * y).trace = 0 from (Submodule.span_le (p := LinearMap.ker (traceLinearMap ι ℤ ℤ ∘ₗ
    LinearMap.mulRight ℤ y))).2 h1 (e ▸ Submodule.subset_span fun L h_loc_19327 => by
      obtain ⟨w, hw, z, hz⟩ := H L h_loc_19327
      refine ⟨a * (c * z).trace, Int.cast_injective (α := ℚ) ?_⟩
      rw [t, hz, mul_add, trace_add, ← MatrixSubmoduleGeometry.coordinate_map_mul_vec, MatrixSubmoduleGeometry.matrix_action_eq_arithmetic_action_2, ← hc, Matrix.smul_mul, trace_smul, hb w hw,
        Matrix.mul_smul, trace_smul]
      simp [mul_left_comm]), ← hc, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, trace_mul_comm] at this
  simpa [a0.ne', d0.ne', m0.ne'] using this

abbrev exists_bounded_integral_realization (g r : ℕ) : Lie (g + r) := LieSubalgebra.lieSpan ℚ _ {A | rational_block_condition A}

theorem mem_realization_iff_block (core_condition_22 : analytic_continuity_condition_1) (A : upper_half_plane_relation (g + r) ℚ) : A ∈ exists_bounded_integral_realization g r ↔ rational_block_condition A := by
  obtain ⟨𝔭, h, -⟩ := (core_condition_22 g r).2.1
  rw [exists_bounded_integral_realization, show {A : upper_half_plane_relation (g + r) ℚ | rational_block_condition A} = 𝔭 from Set.ext fun A => (h A).symm, LieSubalgebra.lieSpan_eq, h]

theorem homogeneous_elimination_prod_1 {α A : upper_half_plane_relation (g + r) ℚ} (h : map_matrix_projector_formulas α) (hA : rational_block_condition A) : rational_block_condition (α * A * α⁻¹) := by
  have u := SymplecticGroup.symplectic_det h.1
  obtain ⟨sp, c, hc⟩ := hA
  refine ⟨?_, c, fun j => ?_⟩
  · have s := SymplecticGroup.mem_iff'.1 h.1
    have e1 : αᵀ * J _ ℚ = J _ ℚ * α⁻¹ := by rw [← mul_nonsing_inv_cancel_right α (αᵀ * _) u, s]
    have e2 : J _ ℚ * α = α⁻¹ᵀ * J _ ℚ := by
      conv_rhs => rw [← s, mul_assoc, ← mul_assoc, ← transpose_mul, mul_nonsing_inv _ u, transpose_one, one_mul]
    rw [PlaceSpecialization, transpose_mul, transpose_mul, mul_assoc, mul_assoc, e1, ← mul_assoc (J _ ℚ), ← mul_assoc (J _ ℚ), e2,
      mul_assoc α⁻¹ᵀ, mul_assoc α⁻¹ᵀ, ← mul_assoc Aᵀ, ← mul_add, ← add_mul, show Aᵀ * J _ ℚ + J _ ℚ * A = 0 from sp, zero_mul, mul_zero]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, show α⁻¹ *ᵥ low ℚ g j = low ℚ g j by
      conv_lhs => rw [← h.2 j, mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec], hc, mulVec_smul, h.2]

theorem normalizer_inter_integral_realization (core_condition_22 : analytic_continuity_condition_1) (linear_independence_eq : analytic_continuity_condition_11) {α : upper_half_plane_relation (g + r) ℚ} (h : map_matrix_projector_formulas α) {𝔪 h_arg_1812 : Lie (g + r)} (c : RationalAndLocalMatrixData α 𝔪 h_arg_1812) :
    RationalAndLocalMatrixData α (𝔪.normalizer ⊓ exists_bounded_integral_realization g r) (h_arg_1812.normalizer ⊓ exists_bounded_integral_realization g r) := fun A => by
  have u := SymplecticGroup.symplectic_det h.1
  have e : ∀ B, α * A * α⁻¹ * (α * B * α⁻¹) - α * B * α⁻¹ * (α * A * α⁻¹) = α * (A * B - B * A) * α⁻¹ := fun B => by
    simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ u, mul_sub, sub_mul]
  simp only [LieSubalgebra.mem_inf, mem_normalizer_iff_1, mem_realization_iff_block core_condition_22]
  refine and_congr ⟨fun H B hB => ?_, fun H B hB => (c _).2 (e B ▸ H _ ((c B).1 hB))⟩ ⟨homogeneous_elimination_prod_1 h, fun H => ?_⟩
  · obtain ⟨B, rfl⟩ : ∃ B', α * B' * α⁻¹ = B := ⟨α⁻¹ * B * α, by
      simp only [mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv _ u, mul_one]⟩
    exact e B ▸ (c _).1 (H B ((c B).2 hB))
  · simpa only [mul_assoc, nonsing_inv_nonsing_inv _ u, nonsing_inv_mul_cancel_left _ _ u, nonsing_inv_mul _ u, mul_one]
      using homogeneous_elimination_prod_1 (linear_independence_eq g r α h).1 H

theorem exists_basis_with_residue_control (x : Ext) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) {𝔲 : Sub r} (auxiliary_polynomial_substitution_1 : OrthogonalMatrixSplitting 𝔲) : ∃ v s U L, s.IsSymm ∧
    IndicatorDecomposition (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T)) U L ∧ RationalAndLocalMatrixData (rel_index_bound_and_finite_cover 1 v s) (witt_lie_lift 𝔲 T) (mk true (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T)) U L) := by
  obtain ⟨f, -, -, ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, core_condition_22, linear_independence_eq, analytic_compatibility⟩, -⟩ := x
  obtain ⟨v, s, hs, hw⟩ := (analytic_compatibility g r T hT).1
  have h1 := ((number_field_polynomial_data_2 g r T hT).2.2.2 _ (analytic_projector_formula dot_product_singleton_words v hs)).1
  have c := (linear_independence_eq g r _ (analytic_projector_formula dot_product_singleton_words v hs)).2.2.1 𝔲 T hT
  rw [← (siegel_action_compatible ad_cube_apply_eq_ad_apply f.hL2 hT v hs h1).1]
  generalize upper_half_plane_action (rel_index_bound_and_finite_cover 1 v s) T = T₁ at h1 c hw
  obtain ⟨t, -, q, -⟩ := (analytic_compatibility g r T₁ h1).2.2.1 _ ((core_condition_22 g r).2.2 T₁ h1).1.2.1 (LieSubalgebra.le_normalizer _ hw)
  replace q := q hw
  rw [(analytic_compatibility g r T₁ h1).2.2.2 hw] at t q
  generalize analytic_composition_bound (is_admissible_matrix.subobject_of_weighted_submodule T₁) = U at t q
  generalize ana_101 (is_admissible_matrix.subobject_of_weighted_submodule T₁) = L at t q
  have t' : IndicatorDecomposition (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T₁)) U (L ⊔ 𝔲) := ⟨t.1, fun S hS => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hS
    exact (t.2.1 a ha).add (auxiliary_polynomial_substitution_1 b hb), t.2.2.1, fun v wed_100 w hw => Submodule.mem_sup_left (t.2.2.2 v wed_100 w hw)⟩
  have a := ((m1 g r).2.2.2 true _ _ _ t).1
  have b := ((m1 g r).2.2.2 true _ _ _ t').1
  suffices e : witt_lie_lift 𝔲 T₁ = mk true (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T₁)) U (L ⊔ 𝔲) from ⟨v, s, U, _, hs, t', e ▸ c⟩
  refine le_antisymm (sup_le (q.trans_le fun A hA => ?_) fun A hA => ?_) fun A hA => ?_
  · obtain ⟨c, h, m, hm, w, hw, S, hS, e⟩ := (a A).1 hA
    exact (b A).2 ⟨c, h, m, hm, w, hw, S, Submodule.mem_sup_left hS, e⟩
  · obtain ⟨S, hS, e⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    exact (b A).2 ⟨0, by simp, 0, zero_mem _, 0, zero_mem _, S, Submodule.mem_sup_right hS, e⟩
  · obtain ⟨c, h, m, hm, w, hw, S, hS, rfl⟩ := (b A).1 hA
    obtain ⟨R, hR, S', hS', rfl⟩ := Submodule.mem_sup.1 hS
    have := ((m1 g r).1 ℚ c 0 1 m 0 w 0 R S').1
    simp only [one_smul, add_zero, mul_zero] at this
    exact this ▸ add_mem (le_sup_left (a := is_admissible_matrix.subobject_of_weighted_submodule T₁) (q.ge ((a _).2 ⟨c, h, m, hm, w, hw, R, hR, rfl⟩)))
      (le_sup_right (b := bounded_doubled_coordinates g 𝔲) (((m1 g r).2.2.1 𝔲 _).2 ⟨S', hS', rfl⟩))

theorem commutator_stability_of_lift (x : Ext) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) {𝔲 : Sub r} (auxiliary_polynomial_substitution_1 : OrthogonalMatrixSplitting 𝔲) {𝔩} (hl : LieWeightReduction 𝔩 (local_component_lifting T)) (A) :
    (A ∈ arithmetic_lie_lift 𝔲 T → rational_block_condition A ∧ (∀ Y ∈ exists_quartic_duplication_matrix (witt_lie_lift 𝔲 T), A * Y - Y * A ∈ exists_quartic_duplication_matrix (witt_lie_lift 𝔲 T)) ∧ ∃ b ∈ 𝔩, algebraic_descent_of_valuation_tests A - b ∈ period_endomorphism_algebra (-complex_of_rooted_direction_system (local_component_lifting T))) ∧
    (rational_block_condition A → (∀ Y ∈ exists_quartic_duplication_matrix (witt_lie_lift 𝔲 T), A * Y - Y * A ∈ witt_lie_lift 𝔲 T) → (∃ b ∈ 𝔩, algebraic_descent_of_valuation_tests A - b ∈ period_endomorphism_algebra (-complex_of_rooted_direction_system (local_component_lifting T))) → A ∈ arithmetic_lie_lift 𝔲 T) := by
  obtain ⟨v, s, U, L, hs, t, c⟩ := exists_basis_with_residue_control x hT auxiliary_polynomial_substitution_1
  have exists_square_decomposition_of_quartic := extension_submodule_condition x g r _ 𝔩 U L hl t
  obtain ⟨f, -, -, ⟨m1, dot_product_singleton_words, -, -, core_condition_22, linear_independence_eq, -⟩, -⟩ := x
  have exists_coordinate_slice_degree_lt_three := analytic_projector_formula dot_product_singleton_words v hs
  have u := SymplecticGroup.symplectic_det exists_coordinate_slice_degree_lt_three.1
  have valuation_bound_polynomial_eval := fun c a v S => ((m1 g r).1 ℚ c 0 0 a 0 v 0 S 0).2.2.1
  have exists_integral_commutator_expansion := fun c c' a a' v v' S S' => ((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.2.2.2
  have mem := ((m1 g r).2.2.2 true _ _ _ t).1
  have dec : ∀ A, rational_block_condition A → ∃ c w S, PlaceSpecialization (algebraic_descent_of_valuation_tests A) ∧ rel_index_bound_and_finite_cover 1 v s * A * (rel_index_bound_and_finite_cover 1 v s)⁻¹ = bounded_aeval_of_common_denominator c (algebraic_descent_of_valuation_tests A) w S := fun A h => by
    obtain ⟨c, a, w, S, sp, -, rfl⟩ := (theta_elimination_iff m1 core_condition_22 A).1 ((mem_realization_iff_block core_condition_22 A).2 h)
    rw [valuation_bound_polynomial_eval]
    exact ⟨_, _, _, sp, common_denominator_sub_add dot_product_singleton_words v hs c w S sp⟩
  have pm := (((core_condition_22 g r).2.2 T hT).2.2.2.2.2 𝔲 auxiliary_polynomial_substitution_1).1.2.1
  have pb : ∀ A B : upper_half_plane_relation (g + r) ℚ, rational_block_condition A → rational_block_condition B → algebraic_descent_of_valuation_tests (A * B - B * A) = algebraic_descent_of_valuation_tests A * algebraic_descent_of_valuation_tests B - algebraic_descent_of_valuation_tests B * algebraic_descent_of_valuation_tests A := fun A B a b => by
    obtain ⟨c, a, w, S, sp, -, rfl⟩ := (theta_elimination_iff m1 core_condition_22 A).1 ((mem_realization_iff_block core_condition_22 A).2 a)
    obtain ⟨c, a, w, S, h_exists_141, -, rfl⟩ := (theta_elimination_iff m1 core_condition_22 B).1 ((mem_realization_iff_block core_condition_22 B).2 b)
    rw [exists_integral_commutator_expansion _ _ _ _ _ _ _ _ sp h_exists_141, valuation_bound_polynomial_eval, valuation_bound_polynomial_eval, valuation_bound_polynomial_eval]
  have lift : ∀ c, ∀ a ∈ SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T), ∀ w ∈ U, ∃ B ∈ witt_lie_lift 𝔲 T, algebraic_descent_of_valuation_tests B = a ∧ rel_index_bound_and_finite_cover 1 v s * B * (rel_index_bound_and_finite_cover 1 v s)⁻¹ = bounded_aeval_of_common_denominator c a w 0 := by
    intro d a ha w hw
    have e : rel_index_bound_and_finite_cover 1 v s * ((rel_index_bound_and_finite_cover 1 v s)⁻¹ * bounded_aeval_of_common_denominator d a w 0 * rel_index_bound_and_finite_cover 1 v s) * (rel_index_bound_and_finite_cover 1 v s)⁻¹ = bounded_aeval_of_common_denominator d a w 0 := by
      simp only [mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv _ u, mul_one]
    have h := (c _).2 (e.symm ▸ (mem _).2 ⟨d, by simp, a, ha, w, hw, 0, zero_mem _, rfl⟩)
    obtain ⟨_, _, _, -, e'⟩ := dec _ (pm _ h)
    exact ⟨_, h, (valuation_bound_polynomial_eval _ _ _ _).symm.trans ((congrArg algebraic_descent_of_valuation_tests (e'.symm.trans e)).trans (valuation_bound_polynomial_eval _ _ _ _)), e⟩
  refine ⟨fun h => ?_, fun p H no => (normalizer_inter_integral_realization core_condition_22 linear_independence_eq exists_coordinate_slice_degree_lt_three c A).2 ((exists_square_decomposition_of_quartic _).2 ?_)⟩
  · have p := (mem_realization_iff_block core_condition_22 A).1 h.2
    obtain ⟨_, a, _, -, _, -, e, -, ⟨b, hb, no⟩, -⟩ := (exists_square_decomposition_of_quartic _).1 ((normalizer_inter_integral_realization core_condition_22 linear_independence_eq exists_coordinate_slice_degree_lt_three c A).1 h)
    obtain ⟨_, _, _, -, e'⟩ := dec A p
    obtain rfl : algebraic_descent_of_valuation_tests A = a := (valuation_bound_polynomial_eval _ _ _ _).symm.trans ((congrArg algebraic_descent_of_valuation_tests (e'.symm.trans e)).trans (valuation_bound_polynomial_eval _ _ _ _))
    refine ⟨p, fun Y hY => ⟨(mem_normalizer_iff_1 _ _).1 h.1 Y hY.1, Submodule.subset_span ?_⟩, b, hb, no⟩
    obtain ⟨B, hB, rfl, -⟩ := lift 0 b (hl.2.1 hb) 0 (zero_mem _)
    refine ⟨B, hB, Y, hY.1, ?_⟩
    obtain ⟨_, _, _, -, e⟩ := dec Y (pm Y hY.1)
    obtain ⟨_, -, y, hy, _, -, _, -, e'⟩ := (mem _).1 ((c Y).1 hY.1)
    obtain rfl : algebraic_descent_of_valuation_tests Y = y := (valuation_bound_polynomial_eval _ _ _ _).symm.trans ((congrArg algebraic_descent_of_valuation_tests (e.symm.trans e')).trans (valuation_bound_polynomial_eval _ _ _ _))
    rw [pb _ _ p (pm Y hY.1), pb _ _ (pm B hB) (pm Y hY.1)]
    linear_combination (norm := noncomm_ring) -(mem_period_algebra_iff_commutes f (τ := local_component_lifting T) hT.2 _).1 no _ hy
  · obtain ⟨d, w, S, sp, e⟩ := dec A p
    replace H : ∀ c' : ℚ, ∀ w' ∈ U, algebraic_descent_of_valuation_tests A * w' - (0 : upper_half_plane_relation g ℚ) * w + c' • w - d • w' ∈ U ∧ bilinear_operation_bound w w' + (2 * c') • S - (2 * d) • 0 ∈ L := by
      intro c' w' hw'
      obtain ⟨Y, hY, p0, e'⟩ := lift c' 0 (zero_mem _) w' hw'
      have := (c _).1 (H Y ⟨hY, p0 ▸ zero_mem _⟩)
      rw [show rel_index_bound_and_finite_cover 1 v s * (A * Y - Y * A) * (rel_index_bound_and_finite_cover 1 v s)⁻¹ = bounded_aeval_of_common_denominator d (algebraic_descent_of_valuation_tests A) w S * bounded_aeval_of_common_denominator c' 0 w' 0 - bounded_aeval_of_common_denominator c' 0 w' 0 * bounded_aeval_of_common_denominator d (algebraic_descent_of_valuation_tests A) w S by
        simp only [← e, ← e', mul_assoc, nonsing_inv_mul_cancel_left _ _ u, mul_sub, sub_mul],
        exists_integral_commutator_expansion _ _ _ _ _ _ _ _ sp (t.1 0 (zero_mem _))] at this
      obtain ⟨_, -, _, -, _, h2, _, h3, e⟩ := (mem _).1 this
      obtain ⟨-, -, e2, spe_100⟩ := ((m1 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 e
      exact ⟨e2 ▸ h2, spe_100 ▸ h3⟩
    obtain ⟨h1, h2⟩ := H 1 0 (zero_mem _)
    refine ⟨d, _, w, by simpa using h1, S, (L.smul_mem_iff (two_ne_zero' ℚ)).1 (by simpa [bilinear_operation_bound] using h2), e, sp, no, fun w' hw => ?_⟩
    simpa using add_mem (H 0 w' hw).1 (U.smul_mem d hw)

end is_admissible_matrix.complex_span_of_rational_vectors
