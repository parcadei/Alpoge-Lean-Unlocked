module

public import P.SeparatedScaleBounds_M23067
public import P.ProjectionColoringZeroOfComponents_M05730

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteMeasureSum_1.FiniteMeasureFamily_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

theorem projection_support_congr {σ : Type} [Fintype σ] {J : σ → Finset prime_measure_index}
    (blo_104 : Pairwise fun i j => Disjoint (J i) (J j)) {x x' : σ → w.A.M.F}
    (hx : ∀ i, supported_on_variables (J i) (x i) ∧ (x i).mul_volume_ball_le_lintegral_of_circle_average = 0) (hx' : ∀ i, supported_on_variables (J i) (x' i) ∧ (x' i).mul_volume_ball_le_lintegral_of_circle_average = 0) :
    dist (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ x') ^ 2 = ∑ i, dist (x i) (x' i) ^ 2 := by
  classical
  have h := com_125.projection_coloring_zero_of_components J x x' (fun i => (hx i).1) (fun i => (hx' i).1) (fun i => (hx i).2)
    (fun i => (hx' i).2) Finset.univ.toList
    ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => blo_104 hac)
  rw [← Finset.sum_map_toList]
  exact h

end ExtendedRiemannHypothesis_1.FiniteMeasureSum_1.FiniteMeasureFamily_1
