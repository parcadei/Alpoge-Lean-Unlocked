module

public import P.ExistsIterateStablePrimeSubset_M08252

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

class MetricCone (X : Type*) [MetricSpace X] extends Zero X, MulAction ℝ≥0 X where
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  dist_smul_smul_1 : ∀ (a : ℝ≥0) (x y : X), dist (a • x) (a • y) = a * dist x y
  measure_lower_bound : ∀ (a b : ℝ≥0) (x : X), dist (a • x) (b • x) = |(a:ℝ) - b| * dist x 0

namespace MetricCone
variable {X : Type*} [MetricSpace X] [MetricCone X]
def isi_100 (x : X) : ℝ := dist x 0
def matrix_family_bilinear_form (x y : X) : ℝ := (isi_100 x ^ 2 + isi_100 y ^ 2 - dist x y ^ 2) / 2
variable [Had_100 X]
def box (x y : X) : X := (2 : ℝ≥0) • Had_100.mid x y
scoped infixl:65 " ⊞₂ " => box
structure AdditivePairingCone (K : Set X) : Prop where
  zero : (0 : X) ∈ K
  smul : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K
  box : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K
  add : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, matrix_family_bilinear_form z (x ⊞₂ y) = matrix_family_bilinear_form z x + matrix_family_bilinear_form z y
def HomogeneousEliminationData (n n' z : X) : Prop := matrix_family_bilinear_form z n + matrix_family_bilinear_form z n' = 0
def large_parameter_bound_add (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => large_parameter_bound_add x n ⊞₂ x n
end MetricCone

end Ari_102
