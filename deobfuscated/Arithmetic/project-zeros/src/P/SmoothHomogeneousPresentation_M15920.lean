module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.GaloisFieldMeasureCondition_M09036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_10
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def SmoothHomogeneousPresentation (E : BlowupSequenceOpenCover L) (m r₁ r₂ : ℕ) (F F' : ℕ → PolynomialListBounds L) : Prop :=
  1 ≤ m ∧ (m : ℝ) ≤ E.Z ∧ m ≤ E.sc.n ∧ ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 ∧ E.filtered_submodule_condition m r₁ F ∧ E.filtered_submodule_condition m r₂ F' ∧
    E.compatible_polynomial_bounds (F r₁) (F' r₂)

def MarkedSubalgebraFamily (E : BlowupSequenceOpenCover L) (m r₁ r₂ : ℕ) {ι : Type} (t : ι → ℕ × ℕ) (q : ι → ℕ) : Prop :=
  (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) ∧ (∀ z, E.RelativeDifferentialPointData m (r₁ + r₂) (q z)) ∧ ∀ z, SmallRangeSequence E.w E.sc m (q z)

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_10

end
