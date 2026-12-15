module

public import P.WeightedSequenceElement_M13559
public import P.PairingPolynomialEqConstMul_M84403

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem difference_eq_sum_self_pairings (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.WeightSequenceData, E.galois_weight_bound_1 F.m F.r (E.Z ^ k')⁻¹ (E.frame_vanishing_and_independence F.v) →
      E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent (weight_sequence_element F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) := by
  intro k
  refine ⟨0, 0, fun E _ F _ => ?_⟩
  have int_109 : 0 < E.Z := lt_of_lt_of_le (by norm_num) E.number_field_measure_eq
  have hβ : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg E.g.beta_condition.le (inv_nonneg.2 (pow_pos int_109 k).le)
  rw [pairing_polynomial_eq_const_mul E F]
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1

end
