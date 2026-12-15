module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.NormalizedWeightCoordinates_M68843

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ExceptionalIntervals

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

def finite_ball_region (g : FiniteSetWithZeroAndFinset) (i₀ kl linear_approximation_filter : ℕ) : Set ℝ := ⋃ i ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter), g.tendsto_centered_value_log i

variable {w : com_125.FlatUltrafilterModel}

def invariant_family_of_indicator {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {i₀ kl linear_approximation_filter κ m : ℕ} {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (SiegelAnalyticHypotheses : ∀ i, w.InvariantPairApproximation sc (Q' i) (Cone.pri_103 m ((finite_ball_region g i₀ kl linear_approximation_filter).indicator 1))) (ϖ : ℝ≥0) (R' : ℕ) :
    Inv_100 w (has_bounded_valuation_representation (κ := κ) Q') :=
  FiniteIndexData.global_bound_of_projective_image (5 * m) (siegel_family_average ϖ R' (siegel_family_of_pair_approximations (κ := κ) SiegelAnalyticHypotheses))

end ExtendedRiemannHypothesis_1.Filter.ExceptionalIntervals
