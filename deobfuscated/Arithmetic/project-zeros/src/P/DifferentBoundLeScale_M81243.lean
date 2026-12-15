module
public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.BilinearFormLowerBound_M42036
public import P.ExistsUniformEncodingBounds_M40757

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_1.WittRootBounds
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem different_bound_le_scale : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m q : ℕ) [NeZero q] (a : galois_weight_type L) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q), E.EncodingSizeBounds m a q → siegel_uniformization_1 X →
      isi_100 (E.ℛ.pow_100 a q X) ≤ E.Z ^ 2 := by
  obtain ⟨cG, hG⟩ := galois_self_pairing_le_cube (L := L)
  refine ⟨cG + 2, ?_⟩
  intro E hE m q _ a X hF hX
  have nor_101 : 2 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have global_bound_of_local_estimates : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m a := ⟨hF.1, hF.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, hF.2.2.2.1⟩
  have h1 := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.siegel_coordinate_bound E.ℛ (by omega) nor_101 global_bound_of_local_estimates global_bound_of_local_estimates hF.2.2.2.2 hX
  rw [MetricCone.pairing_self_eq_norm_sq] at h1
  have h_loc_21736 := (abs_le.mp h1).2
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have h_loc_6344 : E.sc.e * E.sc.T ^ 2 ≤ 1 := by
    have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
    have hp : E.sc.T ^ 2 ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ pol_110 nor_101
    have hpos : 0 < E.sc.T ^ E.nat_matrix_to_real := by positivity
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ E.nat_matrix_to_real :=
          mul_le_mul he hp (by positivity) (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hg := hG E (BlowupSequenceOpenCover.AffineRelationSystem.mono (by omega) hE) m a hF.2.2.2.1 hF.2.2.1
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_loc_23581 : (1 : ℝ) ≤ E.Z ^ 3 := one_le_pow₀ (by linarith)
  have h_loc_478 : E.Z ^ 3 * 100 ≤ E.Z ^ 3 * E.Z :=
    mul_le_mul_of_nonneg_left int_109 (pow_nonneg (by linarith) 3)
  have hsq : isi_100 (E.ℛ.pow_100 a q X) ^ 2 ≤ (E.Z ^ 2) ^ 2 := by
    have h4 : (E.Z ^ 2) ^ 2 = E.Z ^ 3 * E.Z := by ring
    rw [h4]
    nlinarith
  exact (pow_le_pow_iff_left₀ (MetricCone.matrix_norm_nonneg _) (by positivity) two_ne_zero).1 hsq

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_1.WittRootBounds

end
