import Mathlib
import P.ThetaLevelHypotheses_M67464
import P.TrdegOfIndependentCoordinatePolynomial_M92900
import P.CardLeOfLocalFamilyGrowth_M82588
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem pairing_sub_self_right {g r : ℕ} {R : Type} [Field R] (x y : is_projective_tensor_power g r R) : bilinear_operation_bound x (y - x) = bilinear_operation_bound x y := by
  simp only [bilinear_operation_bound, transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
  abel

theorem mem_extended_matrix_subspace {m n : Type} {L : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℝ} (h : x ∈ extend_matrix_subspace ℝ L) : exists_nonzero_twisted_power_sum x ∈ extend_matrix_subspace ℂ L := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    exact Submodule.subset_span ⟨a, ha, by ext i j; simp [exists_nonzero_twisted_power_sum]⟩
  | zero => exact (show exists_nonzero_twisted_power_sum (0 : Matrix m n ℝ) = 0 by ext i j; simp [exists_nonzero_twisted_power_sum]) ▸ Submodule.zero_mem _
  | add y z _ _ hy hz => exact (show exists_nonzero_twisted_power_sum y + exists_nonzero_twisted_power_sum z = exists_nonzero_twisted_power_sum (y + z) by ext i j; simp [exists_nonzero_twisted_power_sum]) ▸ Submodule.add_mem _ hy hz
  | smul t y _ hy => exact (show (t : ℂ) • exists_nonzero_twisted_power_sum y = exists_nonzero_twisted_power_sum (t • y) by ext i j; simp [exists_nonzero_twisted_power_sum]) ▸ Submodule.smul_mem _ _ hy

theorem representation_mul_inv_1 {G : ℕ} (γ : GermExpressionBound G) : exists_derivation_over_algebraic_extension γ.1 * exists_derivation_over_algebraic_extension γ⁻¹.1 = 1 := by
  have : (γ.1 * γ⁻¹.1).map (Int.castRingHom ℚ) = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [Matrix.map_mul] at this
  exact this
theorem inverse_matrix_mul_self {G : ℕ} (γ : GermExpressionBound G) : (exists_derivation_over_algebraic_extension γ.1)⁻¹ = exists_derivation_over_algebraic_extension γ⁻¹.1 := Matrix.inv_eq_right_inv (representation_mul_inv_1 γ)

theorem rational_block_conjugate {g r : ℕ} {β β' Y : upper_half_plane_relation (g + r) ℚ} (h : map_matrix_projector_formulas β) (h' : map_matrix_projector_formulas β') (hb : β * β' = 1) (hY : rational_block_condition Y) :
    rational_block_condition (β * Y * β') := by
  obtain ⟨h1, c, h2⟩ := hY
  refine ⟨?_, c, fun j => by rw [← mulVec_mulVec, ← mulVec_mulVec, h'.2, h2, mulVec_smul, h.2]⟩
  have blo_104 := SymplecticGroup.mem_iff'.1 h.1
  have e1 : βᵀ * J (Fin (g + r)) ℚ = J (Fin (g + r)) ℚ * β' := by
    conv_rhs => rw [← blo_104, Matrix.mul_assoc, hb, Matrix.mul_one]
  have e2 : J (Fin (g + r)) ℚ * β = β'ᵀ * J (Fin (g + r)) ℚ := by
    conv_rhs => rw [← blo_104, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hb, transpose_one, Matrix.one_mul]
  unfold PlaceSpecialization at h1 ⊢
  calc _ = β'ᵀ * Yᵀ * (βᵀ * J _ ℚ) + J _ ℚ * β * Y * β' := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = β'ᵀ * (Yᵀ * J _ ℚ + J _ ℚ * Y) * β' := by
        rw [e1, e2]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [h1, Matrix.mul_zero, Matrix.zero_mul]

section
variable {g r : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (conjugate_point_condition (g + r) d e)}
  {Γ : Subgroup (GermExpressionBound (g + r))}
def LocalConjugateCompatibility (X : InvariantTensorData_1 h S Γ g r) (x : invariant_forms_submodule (g + r)) : WittCoordinateLift (g + r) := field_range_le_of_ratios_generate (sym (X.pr x)) (X.v x) (exists_nonzero_twisted_power_sum (X.s₁ x) + I • exists_nonzero_twisted_power_sum (X.s₂ x))
def EmbeddingParameters (X : InvariantTensorData_1 h S Γ g r) (v : is_projective_tensor_power g r ℚ) (s : IteratedIdealBounds r ℚ) : Prop := s.IsSymm ∧
  (∀ p ∈ S, sym p.2.1 = upper_half_plane_action (rel_index_bound_and_finite_cover 1 v s) (LocalConjugateCompatibility X p.2.1)) ∧
    ∀ γ : Γ, exists_derivation_over_algebraic_extension γ.1.1 * rel_index_bound_and_finite_cover 1 v s = rel_index_bound_and_finite_cover 1 v s * rel_index_bound_and_finite_cover (integral_matrix_over_ring ℚ (X.π γ)) (X.b γ) (X.c γ)
theorem complex_combination_is_symm (X : InvariantTensorData_1 h S Γ g r) {p : conjugate_point_condition (g + r) d e} (hp : p ∈ S) :
    (exists_nonzero_twisted_power_sum (X.s₁ p.2.1) + I • exists_nonzero_twisted_power_sum (X.s₂ p.2.1)).IsSymm :=
  ((X.ran p hp).2.2.2.1.map _).add (((X.ran p hp).2.2.2.2.map _).smul I)
theorem group_condition_of_symmetric (analytic_map_condition_holds : matrix_translation_half_bound) (v : is_projective_tensor_power g r ℚ) {s : IteratedIdealBounds r ℚ} (hs : s.IsSymm) : map_matrix_projector_formulas (rel_index_bound_and_finite_cover 1 v s) :=
  (((analytic_map_condition_holds g r).1 ℚ).1 _).2 ⟨1, one_mem _, v, s, hs, rfl⟩

theorem exists_transported_embedding (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (h_arg_3539 : block_coordinate_linearity_and_recovery) (analytic_map_condition_holds : matrix_translation_half_bound) (h_arg_11318 : exists_action_period_matrix_bound) (analytic_continuation_of_nondegenerate_matrix : upper_half_plane_action_laws) {X Y : InvariantTensorData_1 h S Γ g r} {v v₀ : is_projective_tensor_power g r ℚ}
    {s : IteratedIdealBounds r ℚ} (hT : PeriodUniformization X Y v₀) (hF : EmbeddingParameters X v s) : ∃ v' s', EmbeddingParameters Y v' s' := by
  have hmul := ((analytic_map_condition_holds g r).1 ℚ).2.2
  have e0 := (hmul 1 (one_mem _) v s).2.1 1 v₀ 0
  rw [Matrix.mul_one] at e0
  have hpr : Y.pr = X.pr := congrArg EquivariantAnalyticProjection.pr hT.1
  have hπ : Y.π = X.π := congrArg EquivariantAnalyticProjection.π hT.1
  refine ⟨v + (1 : upper_half_plane_relation g ℚ) * v₀, s + 0 + (2 : ℚ)⁻¹ • bilinear_operation_bound v ((1 : upper_half_plane_relation g ℚ) * v₀),
    (hF.1.add isSymm_zero).add (((h_arg_3539 g r).1 ℚ 0 0 0 0 0 v ((1 : upper_half_plane_relation g ℚ) * v₀) 0 0).2.2.2.1.smul _),
    fun p hp => ?_, fun γ => ?_⟩
  · obtain ⟨hm, -, -, -, hact⟩ := (h_arg_11318 g r).2.1 _ (Y.ana_103 p hp).2 (Y.v p.2.1) _ (complex_combination_is_symm Y hp)
    rw [← e0, LocalConjugateCompatibility, ((analytic_continuation_of_nondegenerate_matrix g r _ hm).2.2.2 _ (group_condition_of_symmetric analytic_map_condition_holds v₀ isSymm_zero)).2.2 _ (group_condition_of_symmetric analytic_map_condition_holds v hF.1),
      hact 1 (one_mem _) v₀ 0 isSymm_zero, hF.2.1 p hp, LocalConjugateCompatibility, ((exists_square_decomposition_of_quartic g).2.2.1 _).1, hpr,
      show toR (1 : upper_half_plane_relation g ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mul,
      (hT.2.1 _).1, (hT.2.1 _).2.1, (hT.2.1 _).2.2, sub_add_cancel, pairing_sub_self_right]
    congr 2
    ext i j
    simp [exists_nonzero_twisted_power_sum, exists_positive_trace_ratio]
    ring
  · rw [← e0, ← Matrix.mul_assoc, hF.2.2, Matrix.mul_assoc, Matrix.mul_assoc,
      (hmul (integral_matrix_over_ring ℚ (X.π γ)) ((exists_square_decomposition_of_quartic g).2.1 (X.π γ)).1 _ _).2.1, (hmul 1 (one_mem _) _ _).2.1 (integral_matrix_over_ring ℚ (Y.π γ)), hπ, (hT.2.2 γ).1,
      (hT.2.2 γ).2]
    simp only [Matrix.one_mul, Matrix.mul_one, pairing_sub_self_right]
    congr 2 <;> abel
end

theorem polynomial_analytic_continuity : analytic_orbit_condition_1 := by
  intro exists_square_decomposition_of_quartic lie_compatible_arithmetic_action h_arg_3539 analytic_map_condition_holds h_arg_11318 analytic_continuation_of_nondegenerate_matrix h_arg_10100 analytic_continuation_of_linear_independence analytic_criterion mon eq_zero_of_mem_kernel span_mul_mono eq_zero_of_orthogonal_brackets coordinate_measure tez_100 twm_100 span g r d e _ _ h S Γ hM
  obtain ⟨X, hX1, hX2⟩ := coordinate_measure g r d e h S Γ hM
  obtain ⟨v₀, Y, B, y, hT, hW⟩ := tez_100 _ g r d e h S Γ hM.local_orbit_comparison hM.conn X
  obtain ⟨𝔫, form_nonneg_of_mem⟩ := mon _ d e h S Γ hM.local_orbit_comparison hM.conn g Y.toEquivariantAnalyticProjection
  obtain ⟨v₁, Z, L, hT', int_109, -⟩ := twm_100 _ g r d e h S Γ hM.local_orbit_comparison hM.conn Y B y hW 𝔫 form_nonneg_of_mem
  have h_loc_22393 : ∀ p ∈ S, sym (X.pr p.2.1) = local_component_lifting (sym p.2.1) := fun p hp => by
    rw [(hX1 _).1]; exact sym_of_symmetric (hM.mem p hp).2.1
  have hF0 : EmbeddingParameters X 0 0 := by
    refine ⟨isSymm_zero, fun p hp => ?_, fun γ => ?_⟩
    · rw [((analytic_map_condition_holds g r).1 ℚ).2.1, ((exists_square_decomposition_of_quartic _).2.2.1 _).1, LocalConjugateCompatibility, h_loc_22393 p hp, (hX1 _).2.1, (hX1 _).2.2.1, (hX1 _).2.2.2]
      conv_lhs => rw [← ((h_arg_11318 g r).1 _ (hM.mem p hp)).1]
      congr 1
      ext i j
      simp [exists_nonzero_twisted_power_sum, mul_comm I]
    · rw [((analytic_map_condition_holds g r).1 ℚ).2.1, Matrix.mul_one, Matrix.one_mul]
      exact (hX2 γ).2
  obtain ⟨_, _, dimension_eq⟩ := exists_transported_embedding exists_square_decomposition_of_quartic h_arg_3539 analytic_map_condition_holds h_arg_11318 analytic_continuation_of_nondegenerate_matrix hT hF0
  obtain ⟨v, s, hs, exists_ad_nilpotent_eigenvector_of_row_pairings, h_mem_1815⟩ := exists_transported_embedding exists_square_decomposition_of_quartic h_arg_3539 analytic_map_condition_holds h_arg_11318 analytic_continuation_of_nondegenerate_matrix hT' dimension_eq
  have hper : Z.toEquivariantAnalyticProjection = X.toEquivariantAnalyticProjection := hT'.1.trans hT.1
  have hτ : ∀ p ∈ S, local_component_lifting (sym p.2.1) = sym (Z.pr p.2.1) := fun p hp => by
    rw [show Z.pr = X.pr from congrArg EquivariantAnalyticProjection.pr hper, h_loc_22393 p hp]
  have hα := group_condition_of_symmetric analytic_map_condition_holds v hs
  set α := rel_index_bound_and_finite_cover 1 v s with h_loc_24502
  have hu : IsUnit α.det := SymplecticGroup.symplectic_det hα.1
  obtain ⟨𝔩, h_mem_803⟩ := (lie_compatible_arithmetic_action _ α hα.1).1 (mk false 𝔫 B L)
  obtain ⟨uniform_intermediate_valuation_condition_1, e0, e1, e2⟩ := (h_arg_3539 g r).2.2.2 false 𝔫 B L int_109.exi_200
  have hn := int_109.mon
  have h_mem_759 : ∀ p ∈ S, SiegelGeometry.lie_subspace_compatible 𝔫 (sym (Z.pr p.2.1)) := fun p hp => ⟨(Z.ana_103 p hp).2, hn.sp, fun A hA =>
    hn.normal _ ⟨p, hp, rfl⟩ _ (Submodule.subset_span ⟨A, hA, rfl⟩)⟩
  have h_le_1086 : ∀ p ∈ S, ∀ q ∈ S, sym (Z.pr q.2.1) ∈ SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses 𝔫 (sym (Z.pr p.2.1)) := fun p hp q hq =>
    ⟨(Z.ana_103 q hq).2, hn.diff _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩⟩
  have hc : ∀ p ∈ S, LocalConjugateCompatibility Z p.2.1 ∈ theta_coordinate_value_pow_four_transform g r ∧ local_component_lifting (LocalConjugateCompatibility Z p.2.1) = sym (Z.pr p.2.1) ∧ elliptic_quotient_parameter (LocalConjugateCompatibility Z p.2.1) = Z.v p.2.1 ∧
      is_semisimple_ad_of_commuting (LocalConjugateCompatibility Z p.2.1) = exists_nonzero_twisted_power_sum (Z.s₁ p.2.1) + I • exists_nonzero_twisted_power_sum (Z.s₂ p.2.1) := fun p hp => by
    obtain ⟨a, b, c, d, -⟩ := (h_arg_11318 g r).2.1 _ (Z.ana_103 p hp).2 (Z.v p.2.1) _ (complex_combination_is_symm Z hp)
    exact ⟨a, b, c, d⟩
  have h_loc_12790 : ∀ p ∈ S, is_admissible_matrix.lie_subspace_compatible (mk false 𝔫 B L) (LocalConjugateCompatibility Z p.2.1) := fun p hp => by
    rw [((analytic_continuation_of_linear_independence g r _ (hc p hp).1).2.1 𝔫 B L int_109.exi_200).2, (hc p hp).2.1, (hc p hp).2.2.1]
    exact ⟨h_mem_759 p hp, int_109.exists_spanning_field_generators p hp⟩
  have hww : quotient_curve_label g r ∈ (mk false 𝔫 B L).normalizer := by
    rw [LieSubalgebra.mem_normalizer_iff]
    intro A hA
    obtain ⟨c, hc0, a, ha, x, hx, T, hT, rfl⟩ := (uniform_intermediate_valuation_condition_1 A).1 hA
    rw [hc0 rfl, Ring.lie_def, quotient_curve_label, ((h_arg_3539 g r).1 ℚ 1 0 0 0 a 0 x 0 T).2.2.2.2 (by simp [PlaceSpecialization]) (int_109.exi_200.1 a ha), uniform_intermediate_valuation_condition_1]
    refine ⟨0, fun _ => rfl, _, ?_, _, ?_, _, ?_, rfl⟩
    · simp
    · simpa using hx
    · simpa [bilinear_operation_bound] using L.smul_mem 2 hT
  have hws : ∀ p ∈ S, ∀ q ∈ S, LocalConjugateCompatibility Z q.2.1 ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (mk false 𝔫 B L) (LocalConjugateCompatibility Z p.2.1) := fun p hp q hq => by
    rw [(((analytic_continuation_of_linear_independence g r _ (hc p hp).1).2.2.1 _ (h_loc_12790 p hp).2.1 hww).2.2.2 (h_loc_12790 p hp)).2.1, e0, e1, e2]
    obtain ⟨a1, a2, a3, le_one_sub_inv_mul⟩ := hc q hq
    obtain ⟨-, blm_100, def_100, par_102⟩ := hc p hp
    obtain ⟨d1, d2, d3⟩ := int_109.abs_val_form_le q hq p hp
    refine ⟨a1, by rw [a2, blm_100]; exact h_le_1086 p hp q hq, by rw [a3, def_100]; exact d1, ?_⟩
    rw [le_one_sub_inv_mul, par_102]
    convert Submodule.add_mem _ (mem_extended_matrix_subspace d2) (Submodule.smul_mem _ I (mem_extended_matrix_subspace d3)) using 1
    ext i j
    simp [exists_nonzero_twisted_power_sum]
    ring
  obtain ⟨h_loc_14232, valuation_test_element⟩ := eq_zero_of_orthogonal_brackets _ d e h S Γ hM.local_orbit_comparison hM.conn g Z.toEquivariantAnalyticProjection 𝔫 hn
  refine ⟨𝔩, 𝔫, ?_, fun A hA => ?_, ⟨v, s, B, L, hs, int_109.exi_200, h_mem_803⟩, h_loc_14232, fun γ hγ => ⟨hM.admissible_on_group γ hγ, ?_, fun A => ?_⟩,
    fun 𝔪 hm => hn.least 𝔪 ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨shifted_commutator_sandwich_eq_zero, -, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, -⟩ := ((h_arg_10100 g r α hα).2.2.2 _ _ h_mem_803).2.2 _ (hc p hp).1
    rw [← exists_ad_nilpotent_eigenvector_of_row_pairings p hp] at shifted_commutator_sandwich_eq_zero ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    refine ⟨shifted_commutator_sandwich_eq_zero (h_loc_12790 p hp), ?_, ?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ad_mul_vec_eq_inclusion_mul_ad_mul_projection ▸ ⟨_, hws p hp q hq, (exists_ad_nilpotent_eigenvector_of_row_pairings q hq).symm⟩
    · rw [hτ p hp]
      exact ⟨h_mem_759 p hp, fun 𝔪 hm => eq_zero_of_mem_kernel _ d e h S Γ hM.local_orbit_comparison hM.conn g Z.toEquivariantAnalyticProjection 𝔫 hn p hp 𝔪
        (by rw [coordinate_composition_expansion] at hm; exact hm)⟩
    · rintro _ ⟨q, hq, rfl⟩
      rw [hτ p hp, hτ q hq]
      exact h_le_1086 p hp q hq
  · have h1 : α * α⁻¹ = 1 := mul_nonsing_inv _ hu
    have h2 : α⁻¹ * α = 1 := nonsing_inv_mul _ hu
    have hk : ∀ Y : upper_half_plane_relation (g + r) ℚ, α * (α⁻¹ * Y * α) * α⁻¹ = Y := fun Y => by
      simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
      rw [Matrix.mul_assoc, h1, Matrix.mul_one]
    obtain ⟨c, hc0, a, ha, x, hx, T, hT, h_ne_zero_861⟩ := (uniform_intermediate_valuation_condition_1 _).1 ((h_mem_803 (α⁻¹ * A * α)).2 (by rwa [hk]))
    rw [hc0 rfl] at h_ne_zero_861
    obtain ⟨s', t, hst⟩ := span g r Γ Z.π Z.b Z.c B L int_109.canonical_height_estimate a (int_109.exi_200.1 a ha)
      ((span_mul_mono _ d e h S Γ hM.local_orbit_comparison hM.conn g Z.toEquivariantAnalyticProjection).2 𝔫 hn a ha) x hx T hT
    refine ⟨s'.card, fun j => t (s'.equivFin.symm j), fun j => (s'.equivFin.symm j).1.1,
      fun j => (s'.equivFin.symm j).1.2, fun Y hY => ?_⟩
    have h3 := congrArg (fun W => α * W * α⁻¹) (hst _ (rational_block_conjugate (h_arg_10100 g r α hα).1 hα h2 hY))
    have h4 : ∀ γ : Γ, rel_index_bound_and_finite_cover (integral_matrix_over_ring ℚ (Z.π γ)) (Z.b γ) (Z.c γ) = α⁻¹ * exists_derivation_over_algebraic_extension γ.1.1 * α := fun γ => by
      rw [Matrix.mul_assoc, h_mem_1815, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    have h5 : ∀ P Q : upper_half_plane_relation (g + r) ℚ, α⁻¹ * P * α * (α⁻¹ * Q * α) = α⁻¹ * (P * Q) * α := fun P Q => by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc α, h1, Matrix.one_mul]
    have abv_100 : ∀ γ : Γ, (α⁻¹ * exists_derivation_over_algebraic_extension γ.1.1 * α)⁻¹ = α⁻¹ * exists_derivation_over_algebraic_extension γ.1⁻¹.1 * α := fun γ =>
      Matrix.inv_eq_right_inv (by rw [h5, representation_mul_inv_1, Matrix.mul_one, h2])
    simp only [← h_ne_zero_861, h4, abv_100, h5, Matrix.mul_sub, Matrix.sub_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, hk] at h3
    rw [h3, ← Finset.sum_coe_sort, ← s'.equivFin.symm.sum_comp]
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hM.local_orbit_comparison.der_100 _ hγ p hp, ((analytic_criterion _ _).2 _ ((hM.local_orbit_comparison.mem p hp).2 _ hγ)).2.1⟩
  · have h1 : algebraic_descent_of_valuation_tests γ.1 = (Z.π ⟨γ, hγ⟩).1 := by
      rw [show Z.π = X.π from congrArg EquivariantAnalyticProjection.π hper]; exact (hX2 ⟨γ, hγ⟩).1.symm
    rw [h1, inverse_matrix_mul_self]
    refine ⟨valuation_test_element ⟨γ, hγ⟩ A, fun hA => ?_⟩
    have h2 := valuation_test_element (⟨γ, hγ⟩ : Γ)⁻¹ _ hA
    have h3 := representation_mul_inv_1 (Z.π ⟨γ, hγ⟩)⁻¹
    rw [inv_inv] at h3
    rw [map_inv, period_relation_action, inv_inv] at h2
    change exists_derivation_over_algebraic_extension _ * _ * exists_derivation_over_algebraic_extension _ ∈ 𝔫 at h2
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, h3, Matrix.one_mul, Matrix.mul_assoc, h3, Matrix.mul_one] at h2
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have := hm _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩
    rwa [hτ p hp, hτ q hq] at this

end is_admissible_matrix.holds_for_admissible_forms
