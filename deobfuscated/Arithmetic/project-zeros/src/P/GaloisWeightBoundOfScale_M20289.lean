module

public import P.ExistsWittPairingBound_M06919
public import P.BoundedPolarFinsetSum_M97234
public import P.AdjointResidualEstimate_M30636
public import P.GaloisWeightBoundMono_M57754
public import P.TensorParameterPairingBound_M01985

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem galois_weight_bound_of_scale {E : BlowupSequenceOpenCover L} {m r : ℕ} {δ δ' : ℝ} {a : galois_weight_type L} (h : E.galois_weight_bound_1 m r δ a) (hδ : δ ≤ δ') :
    E.galois_weight_bound_1 m r δ' a := by
  intro q q' _ _ X X' h1 h2 h3 h4 h5
  exact (h q q' X X' h1 h2 h3 h4 h5).trans hδ

theorem tensor_pairing_lower_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.WeightSequenceData, E.galois_weight_bound_1 F.m F.r (E.Z ^ k')⁻¹ (E.frame_vanishing_and_independence F.v) →
      E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.tensor_parameter_relations (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure F.σ F.r F.X.indexed_characteristic_locus)) := by
  intro k
  obtain ⟨k₁, c₁, h₁⟩ := NumberFieldIntegration_6.exists_witt_pairing_bound hH (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := NumberFieldIntegration_6.valuation_pairing_lower_bound hH (k + 1)
  obtain ⟨k₃, c₃, h₃⟩ := NumberFieldIntegration_6.coordinate_pairing_upper_bound hH (k + 1)
  obtain ⟨k₄, c₄, h₄⟩ := NumberFieldIntegration_6.coordinate_pairing_lower_bound hH (k + 1)
  obtain ⟨hle_110, h_loc_8047, h₅⟩ := NumberFieldIntegration_6.tensor_parameter_pairing_bound hH (k + 1)
  refine ⟨max k₁ (max k₂ (max k₃ (max k₄ hle_110))), max c₁ (max c₂ (max c₃ (max c₄ h_loc_8047))), ?_⟩
  intro E hE F hR
  have int_109 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos int_109
  have h_loc_13445 : ∀ j, j ≤ max k₁ (max k₂ (max k₃ (max k₄ hle_110))) → E.galois_weight_bound_1 F.m F.r (E.Z ^ j)⁻¹ (E.frame_vanishing_and_independence F.v) :=
    fun j hj => galois_weight_bound_of_scale hR (inv_anti₀ (pow_pos h_diff _) (pow_le_pow_right₀ int_109 hj))
  have e₁ := h₁ E (hE.mono (by omega)) F (h_loc_13445 k₁ (by omega))
  have e₂ := h₂ E (hE.mono (by omega)) F (h_loc_13445 k₂ (by omega))
  have e₃ := h₃ E (hE.mono (by omega)) F (h_loc_13445 k₃ (by omega))
  have e₄ := h₄ E (hE.mono (by omega)) F (h_loc_13445 k₄ (by omega))
  have e₅ := h₅ E (hE.mono (by omega)) F (h_loc_13445 hle_110 (by omega))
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
