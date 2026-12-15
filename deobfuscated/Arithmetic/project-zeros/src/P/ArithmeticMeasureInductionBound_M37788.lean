module

public import P.JointUniformizationOfIndices_M00549
public import P.PolynomialLiftMeasureLowerBound_M79263
public import P.ResidueApproximationErrorLe_M15028
public import P.SequenceObservableMeasureBound_M94593
public import P.ResidueSequenceMeasureBound_M79630
public import P.DistinguishedPairingLowerBound_M24056

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem arithmetic_measure_induction_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ j : Fin F.M, E.S.b F.distinguished_field_element_1 (E.field_to_space (E.ℛ.pow_100 F.residue_factors_through_zmod F.q F.X)) + (E.A : ℝ) * isi_100 F.distinguished_filtration ^ 2 -
          E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.Y (F.exp_ad_of_small_fixed_vector j) := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := GlobalFieldMeasures.polynomial_lift_measure_lower_bound hH κ (k + 1)
  obtain ⟨c₂, h₂⟩ := GlobalFieldMeasures.residue_approximation_error_le hH κ (k + 1)
  obtain ⟨c₃, h₃⟩ := GlobalFieldMeasures.sequence_observable_measure_bound hH κ (k + 1)
  obtain ⟨c₄, h₄⟩ := GlobalFieldMeasures.residue_sequence_measure_bound hH κ (k + 1)
  obtain ⟨h_loc_8047, h₅⟩ := GlobalFieldMeasures.distinguished_pairing_lower_bound_1 hH κ (k + 1)
  refine ⟨max c₁ (max c₂ (max c₃ (max c₄ h_loc_8047))), ?_⟩
  intro E hE F hM j
  have hU := GlobalFieldMeasures.joint_uniformization_of_indices F j
  have e₁ := h₁ E (hE.mono (by omega)) F hM j
  have e₂ := h₂ E (hE.mono (by omega)) F hM j
  have e₃ := h₃ E (hE.mono (by omega)) F hM _ hU
  have e₄ := h₄ E (hE.mono (by omega)) F hM _ hU
  have e₅ := h₅ E (hE.mono (by omega)) F hM
  have int_109 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos int_109
  have hlo_102 : 5 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have h_lt_1098 : (0 : ℝ) < E.Z ^ k := pow_pos h_diff k
    rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 5, mul_assoc]
    have h5 : 5 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_diff]
      linarith [E.number_field_measure_eq]
    calc (E.Z ^ k)⁻¹ * (5 * E.Z⁻¹) ≤ (E.Z ^ k)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left h5 (inv_nonneg.mpr h_lt_1098.le)
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have hβ : E.g.β * (5 * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    mul_le_mul_of_nonneg_left hlo_102 E.g.beta_condition.le
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
