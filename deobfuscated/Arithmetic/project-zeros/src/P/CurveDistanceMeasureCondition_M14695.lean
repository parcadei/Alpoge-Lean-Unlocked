module

public import P.DistPairedCoordinates_M98918

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace Ari_102
namespace Had_100
variable {X : Type*} [MetricSpace X] {γ : ℝ≥0 → X} {c : ℝ}

variable [Had_100 X]

theorem curve_distance_measure_condition (γ : ℝ≥0 → X) (s : ℝ≥0) : real_function_measure_condition fun n => curve_distance γ n s := by
  intro x y t ht
  have uniform_point_valuation_bound := dist_sq_geodesic_le x y (γ s) ht
  have exc_101 : 0 ≤ t := ht.1
  have mem_base_of_mem_dvr_localizations : 0 ≤ 1 - t := by linarith [ht.2]
  have hk : 0 ≤ t * (1 - t) * dist x y ^ 2 := by positivity
  simp only [curve_distance]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [dist_comm x, dist_comm y, dist_comm (exists_iterate_stable_prime_subset x y t)]
  nlinarith

theorem curve_growth_condition_1.matrix_entry_measure_of_curve_growth (h : curve_growth_condition_1 γ c) : real_function_measure_condition (modular_matrix_entry γ) := by
  intro x y t ht
  have hl := ((h.tendsto_curve_distance x).const_mul (1 - t)).add ((h.tendsto_curve_distance y).const_mul t)
  exact le_of_tendsto_of_tendsto' hl (h.tendsto_curve_distance (exists_iterate_stable_prime_subset x y t))
    fun s => curve_distance_measure_condition γ s x y t ht

end Had_100
end Ari_102
