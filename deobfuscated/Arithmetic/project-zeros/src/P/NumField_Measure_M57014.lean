module
public import P.EvaluationConditionSmul_M42866
public import P.SizeSumLeSumSize_M22994
public import P.TendstoNormalizedResidueValue_M97659

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisDistribution_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (a₀ a₁ : galois_weight_type L), galois_weight_type.power_series_evaluation_condition E.g F.m a₀ → galois_weight_type.power_series_evaluation_condition E.g F.m a₁ →
      (∀ τ j μ, a₀ τ j μ ≤ F.s τ j μ) → (∀ τ j μ, a₁ τ j μ ≤ F.s τ j μ) →
      isi_100 (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 a₀ F.q F.X ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun k => E.ℛ.pow_100 a₁ F.q₁ (F.sequence_index_bound k))) ≤
        E.Z ^ (κ + 3) := by
  intro κ
  obtain ⟨c₁, h₁⟩ := NumberFieldIntegration_1.sq_common_multiple_le_pairing_add (L := L)
  obtain ⟨c₂, h₂⟩ := NumberFieldIntegration_1.galois_self_pairing_le_cube (L := L)
  obtain ⟨c₃, h₃⟩ := exists_uniform_differential_point_bound_1 (L := L)
  refine ⟨c₁ + c₂ + c₃, fun E hE F hM a₀ a₁ ha₀ ha₁ _ _ => ?_⟩
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have hT : (E.sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [E.sc.hundred_le_thirtieth_power])
  have hi : ∀ (a : galois_weight_type L) (q : ℕ) [NeZero q] (X : characteristic_locus → mem_of_coordinate_extension E.w.D q), E.EncodingSizeBounds F.m a q → siegel_uniformization_1 X →
      isi_100 (E.ℛ.pow_100 a q X) ≤ 2 * E.Z ^ 2 := by
    intro a q _ X ha hX
    rw [← ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value E.S]
    have hsq := h₁ E (hE.mono (by omega)) F.m q a X ha hX
    have hg := h₂ E (hE.mono (by omega)) F.m a ha.2.2.2.1 ha.2.2.1
    have h0 := matrix_norm_nonneg (E.commute_or_bounded_common_multiple a q X)
    have h_loc_478 : E.Z ^ 3 + 1 ≤ (2 * E.Z ^ 2) ^ 2 := by nlinarith
    nlinarith
  have h_loc_15316 := (h₃ E (hE.mono (by omega)) F).1 F.y (by simp) F.q₁ (by simp)
  have hU := arithmetic_indices_spec F
  have hx := hi a₀ F.q F.X ⟨F.one_le_m, F.m_le_n, F.m_le_z, ha₀, F.adm⟩ hU.1
  have hk : ∀ k, isi_100 (E.ℛ.pow_100 a₁ F.q₁ (F.sequence_index_bound k)) ≤ 2 * E.Z ^ 2 := fun k =>
    hi a₁ F.q₁ (F.sequence_index_bound k) ⟨F.one_le_m, F.m_le_n, F.m_le_z, ha₁, h_loc_15316.2.2.2.2⟩
      (ArithmeticFieldMeasure.coordinate_extension_uniformization_1 E hU.2.1 k)
  rw [ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value E.S]
  have h1 := com_125.FinitePrimeSets_1.cone_sum_le_add (E.ℛ.pow_100 a₀ F.q F.X) (prime_power_fiber_scaling_finset_sum Finset.univ fun k => E.ℛ.pow_100 a₁ F.q₁ (F.sequence_index_bound k))
  have h2 := (LocalFieldMeasure_1.size_sum_le_sum_size Finset.univ fun k => E.ℛ.pow_100 a₁ F.q₁ (F.sequence_index_bound k)).trans
    (Finset.sum_le_card_nsmul _ _ _ fun k _ => hk k)
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at h2
  have h_lt_1098 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have hQ : (0 : ℝ) ≤ E.Z ^ 2 := by positivity
  have e1 : (F.M : ℝ) * (2 * E.Z ^ 2) ≤ E.Z ^ κ * (2 * E.Z ^ 2) :=
    mul_le_mul_of_nonneg_right hM (by positivity)
  have e2 : 2 * E.Z ^ 2 ≤ E.Z ^ κ * (2 * E.Z ^ 2) := le_mul_of_one_le_left (by positivity) h_lt_1098
  have spe_100 : E.Z ^ κ * (4 * E.Z ^ 2) ≤ E.Z ^ κ * E.Z ^ 2 * E.Z := by
    have : 0 ≤ E.Z ^ κ * E.Z ^ 2 := by positivity
    nlinarith
  have finite_prime_condition_of_max_valuation_diff : E.Z ^ (κ + 3) = E.Z ^ κ * E.Z ^ 2 * E.Z := by ring
  rw [finite_prime_condition_of_max_valuation_diff]
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisDistribution_1

end
