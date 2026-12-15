module

public import P.PairingLowerBoundSubError_M02292
public import P.UniformizationWeightedBound_M49267
public import P.WeightSequenceSumPairingBound_M90828
public import P.FiltrationEstimateOfIndep_M97787
public import P.ComapTrivialOrDiscrete_M02788
public import P.DistinguishedSumPairingBound_M90095

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ArithmeticDistribution.galois_weight_bound_of_scale {E : BlowupSequenceOpenCover L} {m r : ℕ} {δ δ' : ℝ} {a : galois_weight_type L} (h : E.galois_weight_bound_1 m r δ a)
    (hδ : δ ≤ δ') : E.galois_weight_bound_1 m r δ' a := by
  intro q q' _ _ X X' hq hq' hX hX' hpr
  exact le_trans (h q q' X X' hq hq' hX hX' hpr) hδ

theorem pairing_iterate_lower_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.WeightSequenceData, E.galois_weight_bound_1 F.m F.r (E.Z ^ k')⁻¹ (E.frame_vanishing_and_independence F.v) →
      E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent F.u) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent F.weight_sequence_field_element) := by
  intro k
  obtain ⟨k₁, c₁, h₁⟩ := ArithmeticDistribution.pairing_lower_bound_sub_error hH (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := ArithmeticDistribution.distribution_error_lower_bound hH (k + 1)
  obtain ⟨k₃, c₃, h₃⟩ := ArithmeticDistribution.weight_sequence_sum_pairing_bound hH (k + 1)
  obtain ⟨k₄, c₄, h₄⟩ := ArithmeticDistribution.residue_parameter_le_bilinear_bound hH (k + 1)
  obtain ⟨hle_110, h_loc_8047, h₅⟩ := ArithmeticDistribution.exists_galois_weight_pairing_bound hH (k + 1)
  obtain ⟨h_loc_502, c₆, h₆⟩ := ArithmeticDistribution.distinguished_sum_pairing_bound hH (k + 1)
  refine ⟨k₁ + k₂ + k₃ + k₄ + hle_110 + h_loc_502, c₁ + c₂ + c₃ + c₄ + h_loc_8047 + c₆, ?_⟩
  intro E hE F hR
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_loc_13445 : ∀ k₀ : ℕ, k₀ ≤ k₁ + k₂ + k₃ + k₄ + hle_110 + h_loc_502 → E.galois_weight_bound_1 F.m F.r (E.Z ^ k₀)⁻¹ (E.frame_vanishing_and_independence F.v) := by
    intro k₀ hk₀
    refine ArithmeticDistribution.galois_weight_bound_of_scale hR ?_
    exact inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ (by linarith) hk₀)
  have s₁ := h₁ E (hE.mono (by omega)) F (h_loc_13445 k₁ (by omega))
  have s₂ := h₂ E (hE.mono (by omega)) F (h_loc_13445 k₂ (by omega))
  have s₃ := h₃ E (hE.mono (by omega)) F (h_loc_13445 k₃ (by omega))
  have s₄ := h₄ E (hE.mono (by omega)) F (h_loc_13445 k₄ (by omega))
  have s₅ := h₅ E (hE.mono (by omega)) F (h_loc_13445 hle_110 (by omega))
  have s₆ := h₆ E (hE.mono (by omega)) F (h_loc_13445 h_loc_502 (by omega))
  have hb : 0 < E.g.β := E.g.beta_condition
  have hi : 0 < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos (by linarith) k)
  have h_loc_5685 : E.Z⁻¹ * 6 ≤ 1 := by
    calc E.Z⁻¹ * 6 = 6 / E.Z := by ring
      _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hlo_101 : E.g.β * (E.Z ^ (k + 1))⁻¹ * 6 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc E.g.β * (E.Z ^ (k + 1))⁻¹ * 6 = (E.g.β * (E.Z ^ k)⁻¹) * (E.Z⁻¹ * 6) := by
          rw [pow_succ, mul_inv]; ring
      _ ≤ (E.g.β * (E.Z ^ k)⁻¹) * 1 := mul_le_mul_of_nonneg_left h_loc_5685 (mul_pos hb hi).le
      _ = E.g.β * (E.Z ^ k)⁻¹ := mul_one _
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
