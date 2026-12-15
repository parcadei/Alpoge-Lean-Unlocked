module

public import P.FiniteUnionLeSum_M19182

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L)

def scaled_measure_bound {σ : Type} [Fintype σ] [DecidableEq σ] {sc : RationalUltrascale} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.scaled_measure_family sc (q α) (a α)) (R D ε : ℝ) : Prop :=
  ∀ X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α), siegel_uniformization_1 (fun o α => X α o) →
    w.WeightedFiberEstimate (w.joint_coordinate_element J X) R D (ε * Real.sqrt (Fintype.card σ))

end ExtendedRiemannHypothesis_1
