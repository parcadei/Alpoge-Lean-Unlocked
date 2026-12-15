module

public import P.ScaledCoordinateMeasure_M95856
public import P.GaloisFieldMeasureCondition_M09036
public import P.PrimeSpecializationOfUniformizer_M14906

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDensity
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_aut_mul_degree_le_sq (E : BlowupSequenceOpenCover L) : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.preserves_product_and_polynomial ≤ E.Z ^ 2 := by
  have hD : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z := by
    rw [ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.PlaceMeasure_9.card_aut_eq_card_places E.w]
    have h5 := E.five_le_of_matrix_bound
    have h1 : Fintype.card E.w.D < (E.p.1.P : ℕ) ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) < ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      exact_mod_cast h1
    linarith [E.pow_le]
  have hK : (E.preserves_product_and_polynomial : ℝ) ≤ E.Z := by
    have h2 := E.two_le_threshold
    have : E.preserves_product_and_polynomial ≤ E.g.K := by
      rw [E.canonical_order_change_frame]
      exact Nat.le_mul_of_pos_left _ (by omega)
    exact le_trans (by exact_mod_cast this) E.filtration_mono
  have h_diff : 0 ≤ E.Z := by linarith [E.number_field_measure_eq]
  calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.preserves_product_and_polynomial ≤ E.Z * E.Z := mul_le_mul hD hK (Nat.cast_nonneg _) h_diff
    _ = E.Z ^ 2 := by ring

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDensity

end

