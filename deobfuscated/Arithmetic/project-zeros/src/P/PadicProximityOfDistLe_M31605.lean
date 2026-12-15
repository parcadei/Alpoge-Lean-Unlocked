module

public import P.SquareCornerBounds_M67794
public import P.EventuallyAndOfFieldExtensions_M51302

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.DiscreteFieldScales

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem padic_proximity_of_dist_le {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {y : w.W.M.F} {x x' : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ η ε : ℝ} (hc : PadicPointProximity w ω y x e δ) (hx : ∀ P ∈ ω.S, dist (x P) (x' P) ≤ η) (hη : 0 ≤ η)
    (hle : δ + η ≤ ε) : PadicPointProximity w ω y x' e ε := by
  obtain ⟨g, hg0, has_independent_restrictions, hm⟩ := hc
  refine ⟨g, hg0, has_independent_restrictions, indexed_polynomial_family_parameter_condition.hol_101.mono (ω := ω) hm (by linarith) fun P hP hd => ?_⟩
  have := dist_triangle (w.dist_le_of_rare_residue_error P y) (x P) (x' P)
  linarith [hx P hP]

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.DiscreteFieldScales
