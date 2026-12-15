module

public import P.HadamardSpace_M44698
import P.GaloisFamilyEstimate_M27586

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Had_100
variable {X : Type*} [MetricSpace X] [Had_100 X]

theorem product_geodesic_apply (x y : X) (t : ℝ) : ∃ p : X, t ∈ Set.Icc (0:ℝ) 1 → ∀ z,
    dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  NormLimits.exists_squared_distance_interpolant x y t
def exists_iterate_stable_prime_subset (x y : X) (t : ℝ) : X := (product_geodesic_apply x y t).choose
def mid (x y : X) : X := exists_iterate_stable_prime_subset x y (1 / 2)
theorem dist_sq_geodesic_le (x y z : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : dist z (exists_iterate_stable_prime_subset x y t) ^ 2 ≤
    (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  (product_geodesic_apply x y t).choose_spec ht z
def admissible_measure_set (K : Set X) : Prop := ∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ Set.Icc (0:ℝ) 1, exists_iterate_stable_prime_subset x y t ∈ K
def real_function_measure_condition (f : X → ℝ) : Prop :=
  ∀ x y, ∀ t ∈ Set.Icc (0:ℝ) 1, (1 - t) * f x + t * f y ≤ f (exists_iterate_stable_prime_subset x y t)
structure NonemptyClosedConvexSet (K : Set X) : Prop where
  closed : IsClosed K
  convex : admissible_measure_set K
  ne : K.Nonempty
def inductive_mean (x : ℕ → X) : ℕ → X
  | 0 => x 0
  | n + 1 => exists_iterate_stable_prime_subset (inductive_mean x n) (x (n + 1)) (1 / (n + 2))
def curve_growth_condition_1 (γ : ℝ≥0 → X) (c : ℝ) : Prop := ∀ s t, dist (γ s) (γ t) = c * |(s:ℝ) - t|
def modular_matrix_entry (γ : ℝ≥0 → X) (n : X) : ℝ :=
  limUnder atTop fun t : ℝ≥0 => (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)
end Had_100

end Ari_102
