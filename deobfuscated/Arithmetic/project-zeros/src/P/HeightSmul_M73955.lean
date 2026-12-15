module

public import P.SquareCornerBounds_M08298

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FinitePrimeWeights

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ]

theorem height_smul (c : ℝ≥0) (y : Inv_100 w Γ) : specialized_height_data (y.smul c) = c * specialized_height_data y := by
  unfold specialized_height_data
  split_ifs with h
  · exact MetricCone.gauss_valuation_smul c (y.Y h.choose)
  · simp

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FinitePrimeWeights
