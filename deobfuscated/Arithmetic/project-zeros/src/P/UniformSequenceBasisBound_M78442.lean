module

public import P.ExistsPolynomialLiftWithSupport_M87576
public import P.EvaluationConditionSmul_M42866
public import P.CartanMatrixAPosDef_M25634

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures.LocalMeasureComparison
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem uniform_sequence_basis_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : characteristic_locus → mem_of_coordinate_extension E.w.D F.q,
      siegel_uniformization_1 (fun ω => (X₀ ω, fun k => F.sequence_index_bound k ω)) →
      (E.ℛ.pow_100 F.y F.q X₀, E.ℛ.pow_100 F.residue_factors_through_zmod F.q X₀) ∈ finite_ball_pairs E.ℛ E.g ∧
        quadruple_pair_condition E.w.toExt {E.ℛ.pow_100 F.y F.q X₀, E.ℛ.pow_100 F.residue_factors_through_zmod F.q X₀} {F.distinguished_filtration, distinguished_measure_vector F} := by
  intro κ
  obtain ⟨c2, h2⟩ := NumberFieldMeasure_15.encoding_size_of_differential_data (L := L)
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, h3⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.exists_uniform_differential_point_bound_1 (L := L)
  refine ⟨max c2 curve_point_vanishing_of_fiber_hypotheses, fun E hE F _ X₀ hU => ?_⟩
  have double_block_equiv_1 : E.AffineRelationSystem c2 := hE.mono (le_max_left _ _)
  have specialize_rename_eq_aeval : E.AffineRelationSystem curve_point_vanishing_of_fiber_hypotheses := hE.mono (le_max_right _ _)
  have h_lt_49 : E.EncodingSizeBounds F.m F.residue_factors_through_zmod F.q := (h3 E specialize_rename_eq_aeval F).1 F.residue_factors_through_zmod (by simp) F.q (by simp)
  have hy₁ : E.EncodingSizeBounds F.m F.y F.q₁ := h2 E double_block_equiv_1 F.m 0 F.q F.q₁ F.y F.encoding_size_bounds_2 F.relative_differential_double F.first_modulus_le_top
  have hs₁ : E.EncodingSizeBounds F.m F.s F.q₁ := h2 E double_block_equiv_1 F.m 0 F.q F.q₁ F.s F.encoding_size_bounds_self F.relative_differential_double F.first_modulus_le_top
  obtain ⟨hX, hXs, -⟩ := (uniform_pair_iff (E := X₀) (E' := fun ω k => F.sequence_index_bound k ω)).1 hU
  obtain ⟨h_loc_3096, -⟩ := (joint_iff_marginals_and_independence (E := F.sequence_index_bound)).1 hXs
  have inertia_action_of_finite_order : ∀ {a : galois_weight_type L} {q : ℕ}, E.EncodingSizeBounds F.m a q → SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h.2.2.2.1⟩
  have hfix : ∀ a : galois_weight_type L, E.EncodingSizeBounds F.m a F.q₁ →
      bou_100 (fun ω j => F.sequence_index_bound j ω) (prime_power_fiber_scaling_finset_sum Finset.univ fun j => E.ℛ.pow_100 a F.q₁ (F.sequence_index_bound j)) := fun a ha =>
    EquivariantArithmeticFamily.bounded_parameter_set_family hXs _ (fun j => E.ℛ.preserved_under_nonneg_shift (F.sequence_index_bound j) (inertia_action_of_finite_order ha) ha.2.2.2.2 (h_loc_3096 j))
      (fun j => E.ℛ.fix (F.sequence_index_bound j) (inertia_action_of_finite_order ha) ha.2.2.2.2 (h_loc_3096 j))
  refine ⟨⟨F.m, F.q, inferInstance, F.y, F.residue_factors_through_zmod, X₀, F.one_le_m, F.m_le_n, F.encoding_size_bounds_2.2.2.2.1, h_lt_49.2.2.2.1, F.adm, hX,
    rfl⟩, ?_⟩
  refine EquivariantResidueModel.quadruple_pair_of_bounded hU ?_ ?_
  · intro y hy
    rcases hy with rfl | hy
    · exact E.ℛ.fix X₀ (inertia_action_of_finite_order F.encoding_size_bounds_2) F.adm hX
    · rw [Set.mem_singleton_iff.1 hy]; exact E.ℛ.fix X₀ (inertia_action_of_finite_order h_lt_49) F.adm hX
  · intro z hz
    rcases hz with rfl | hz
    · exact hfix F.y hy₁
    · rw [Set.mem_singleton_iff.1 hz]; exact hfix F.s hs₁

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures.LocalMeasureComparison

end
