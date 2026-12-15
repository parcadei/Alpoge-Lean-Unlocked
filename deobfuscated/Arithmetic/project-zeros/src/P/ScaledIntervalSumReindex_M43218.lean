module

public import P.WeightedGroupProfile_M39422

@[expose] public section

namespace ExtendedRiemannHypothesis_1.IntegrableSums

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem scaled_interval_sum_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι) (η : ℝ)
    (φ : G → ℕ → ℕ → ℕ → ℝ) (scaled_pair_sum : ι → G) (num start : ι → ℕ) :
    scaled_interval_sum η φ (fun k => scaled_pair_sum (e k)) (fun k => num (e k)) (fun k => start (e k)) =
      scaled_interval_sum η φ scaled_pair_sum num start := by
  classical
  funext τ u
  unfold scaled_interval_sum
  rw [Finset.sum_filter, Finset.sum_filter]
  convert Equiv.sum_comp e (fun i => if scaled_pair_sum i = τ then
    distance_sq_extrapolation_bound η (φ τ ⌊(start i : ℝ) * η⌋₊ (num i)) (start i) u else 0) using 1

end ExtendedRiemannHypothesis_1.IntegrableSums
