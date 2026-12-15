module

public import P.ExistsSeqLiftWithAlgebraicExtension_M03765

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.ExtendedNonnegativeBounds
open Had_100

theorem eq_interpolation_of_dist_sq {X : Type*} [MetricSpace X] [Had_100 X] {x y p : X} {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ z, dist z p ^ 2 ≤
      (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2) :
    p = exists_iterate_stable_prime_subset x y t := by
  obtain ⟨h0, h1⟩ := ht
  have hx := h x
  have hy := h y
  simp only [dist_self, dist_comm y] at hx hy
  exact eq_segment_point_of_dist_le ⟨h0, h1⟩
    ((sq_le_sq₀ dist_nonneg (mul_nonneg h0 dist_nonneg)).1 (by linear_combination hx))
    ((sq_le_sq₀ dist_nonneg (mul_nonneg (by linarith) dist_nonneg)).1 (by linear_combination hy))

end Ari_102.ExtendedNonnegativeBounds
