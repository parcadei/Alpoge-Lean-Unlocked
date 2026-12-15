module

public import P.ExistsResidueSpecialization_M80458

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ExtendedRiemannHypothesis_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace BlowupSequenceOpenCover

variable (E : BlowupSequenceOpenCover L)

def PairedCoordinateIndices (f : PolynomialListBounds L) : ℝ :=
  ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.preserves_product_and_polynomial,
    ∑ k ∈ (Finset.Icc 1 E.preserves_product_and_polynomial).filter (fun k => j + k * E.m₁ < E.preserves_product_and_polynomial),
      E.arithmetic_measure_constant * E.measure_scale_2 j * (f (E.DifferentialGeneratingSystem ^ k * τ) j : ℝ) * f τ (j + k * E.m₁)

end BlowupSequenceOpenCover

end ExtendedRiemannHypothesis_1
