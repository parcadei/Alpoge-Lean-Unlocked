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
  have cn := dist_sq_geodesic_le x y (γ s) ht
  have drop : 0 ≤ t * (1 - t) * dist x y ^ 2 := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
  simp only [curve_distance, ← mul_div_assoc, ← add_div, dist_comm _ (γ s)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith

theorem curve_growth_condition_1.matrix_entry_measure_of_curve_growth (h : curve_growth_condition_1 γ c) : real_function_measure_condition (modular_matrix_entry γ) := fun x y t ht =>
  le_of_tendsto_of_tendsto' (((h.tendsto_curve_distance x).const_mul _).add ((h.tendsto_curve_distance y).const_mul _))
    (h.tendsto_curve_distance _) fun s => curve_distance_measure_condition γ s x y t ht

end Had_100
end Ari_102
