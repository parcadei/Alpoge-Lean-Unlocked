module

public import P.ScaledCoordinateMeasure_M95856
public import P.GaloisFieldMeasureCondition_M09036
public import P.HeightLeOfSumBounds_M94022

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDistributions
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem arithmetic_parameter_double : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q),
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) → SmallRangeSequence E.w E.sc m q → E.arithmetic_parameter_condition_1 m (2 * r) q →
      siegel_uniformization_1 X →
      isi_100 (E.scaled_coordinate_measure σ r X) ^ 2 ≤
        Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 + E.g.β ^ 2 * (E.Z ^ k)⁻¹ :=
  small_range_parameter_bound

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDistributions

end
