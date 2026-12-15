module

public import P.InvariantSiegelFamily_M68732

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable (w : com_125.FlatUltrafilterModel)

structure ResidueCellEstimate (sc : RationalUltrascale) (q : ℕ) [NeZero q] (a : ℕ → ℝ → ℝ≥0) extends Inv_100 w (ZMod q) where
  cell : ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T / 2 → ∀ J : w.InvariantPairApproximation sc Q a,
    ∀ (B : characteristic_locus → ZMod Q) (X : characteristic_locus → ZMod q), siegel_uniformization_1 (fun o => (B o, X o)) →
      dist (J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) (Y X ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤ 1 / sc.T

end ExtendedRiemannHypothesis_1
