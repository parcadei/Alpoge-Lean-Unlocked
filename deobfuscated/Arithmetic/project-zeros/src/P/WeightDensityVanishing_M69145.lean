module

public import P.AlgebraicIndependentOfAdjoinEqTop_M87742
public import P.LinearIndependentPowersOfLeMinpolyDegr_M52477
public import P.SizeLeOfBoundedFiltration_M79283

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem weight_density_vanishing (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ →
      dist F.disjoint_average_norm_dist_bounds F.x' ≤ E.g.β * (E.Z ^ k)⁻¹ ∧ E.S.compact_chart_density_gluing F.disjoint_average_norm_dist_bounds = 0 :=
  ArithmeticIntegration_1.chart_density_eq_zero_1 hH

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
