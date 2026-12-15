module

public import P.SquareCornerBounds_M08298
public import P.IntegralBoundLeOne_M09622

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.NonnegativeAverage

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem norm_le_of_rational (w : com_125.FlatUltrafilterModel) {y : w.A.M.F} {R B : ℝ} (hR : 0 ≤ R) (hy : IsRat w.d y R B) :
    isi_100 y ≤ R :=
  AverageEstimates.height_le_of_filtration w.A.mass hR hy.range

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.NonnegativeAverage
