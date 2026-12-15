module
public import P.CombineResidueCoordinatesSpec_M58629
public import P.FiltrationLevelOfBoundedIntegral_M00348
public import P.PrimeWeightBoundOfUniformEstimate_M26905
public import P.ExistsMaximalIdealOfValuation_M89781

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.LocalIntegration_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem eventually_dist_filtration_le (w : com_125.FlatUltrafilterModel) (y : w.A.M.F) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → dist y (weighted_atlas_transform.filtration_eq_self_of_bounded R y) ≤ 2 := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (PrimeLocalAnalysis.tendsto_filtration_approx y) 1 one_pos
  refine ⟨N, fun R hR => ?_⟩
  have h1 := hN R hR
  have h2 := WeightFiltrationSplitting.dist_filtration_le (paired_integrals_unit w.A) R y
  rw [dist_comm] at h1
  linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.LocalIntegration_1
