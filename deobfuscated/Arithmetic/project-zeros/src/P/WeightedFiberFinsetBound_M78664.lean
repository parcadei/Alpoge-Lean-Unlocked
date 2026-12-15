module

public import P.AdjointInvariantProjector_M93831
public import P.ExistsWeightedFiberApproximation_M11466

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ResidueIntegral

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem weighted_fiber_finset_bound (w : FlatUltrafilterModel) {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (p : ι → w.A.M.F)
    (hp0 : ∀ i ∈ s, (p i).mul_volume_ball_le_lintegral_of_circle_average = 0) {R δ : ℝ} (B e : ι → ℝ) (hp : ∀ i ∈ s, w.WeightedFiberEstimate (p i) R (B i) (e i))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (ν : DenseRationalPlaceSystem.LocalDivisorSpaces w.A) :
    ∑ i ∈ s, polynomial_sum_bound ν (p i) - ∑ i ∈ s, B i - N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ) -
        2 * (∑ i ∈ s, e i + 4 * N * δ) * local_divisor_measure ν ≤ polynomial_sum_bound ν (prime_power_fiber_scaling_finset_sum s p) := by
  classical
  obtain ⟨v, wed_100, hdist, h_loc_23671⟩ := weighted_fiber_estimate_finset w s hs p hp0 B e hp hδ hδ1 hR rfl rfl
  have hD : 0 ≤ w.d.D v := w.d.degree_nonneg_of_rank_zero wed_100.fin
  have h1 := h_loc_23671 ν
  rw [height_defect_eq_sub, Finset.sum_sub_distrib] at h1
  have polynomial_criterion_of_level_bounds := local_divisor_weight_nonneg ν
  have h2 := (abs_le.mp (polynomial_sum_lipschitz ν v (prime_power_fiber_scaling_finset_sum s p))).2
  have h3 := mul_le_mul_of_nonneg_right hdist polynomial_criterion_of_level_bounds
  have h_loc_1940 : 0 ≤ ∑ i ∈ s, e i + 4 * N * δ := le_trans dist_nonneg hdist
  have h4 := mul_nonneg h_loc_1940 polynomial_criterion_of_level_bounds
  nlinarith

end ExtendedRiemannHypothesis_1.ResidueIntegral

end
