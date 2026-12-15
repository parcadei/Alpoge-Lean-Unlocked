import P.PairWeight_M05769

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

def binary_sum_of_unit_difference : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n) (ξ : local_measure_index W n) (κ : ℝ),
    SumPullbackCompatibility ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ n))
      (w : Matrix Bool A (witt_vector_ring p)) (j : Fin n) (N N' s : witt_vector_ring p), siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w →
      IsUnit (N - N') →
      ξ Z (witt_row_transform N w) (signed_coordinate_weight_1 j) ⊞₂ ξ Z (witt_row_transform N' w) (signed_coordinate_weight_1 j) = ξ Z (witt_row_transform s w) (pair_weight j)

def residue_dist_prime_residue_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n) (ξ : local_measure_index W n) (κ : ℝ),
    SumPullbackCompatibility ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ n))
      (w : Matrix Bool A (witt_vector_ring p)) (j : Fin n), siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w →
      isi_100 (ξ Z w (signed_coordinate_weight_1 j)) ^ 2 = (2 * (j : ℕ) + 1) * κ ∧
      matrix_family_bilinear_form (ξ Z w (signed_coordinate_weight_1 j)) (ξ Z w (pair_weight j)) = 2 * isi_100 (ξ Z w (signed_coordinate_weight_1 j)) ^ 2 - κ ∧
      matrix_family_bilinear_form (ξ Z w (pair_weight j)) (ξ Z w (pair_weight j)) + 4 * isi_100 (ξ Z w (signed_coordinate_weight_1 j)) ^ 2 -
        4 * matrix_family_bilinear_form (ξ Z w (signed_coordinate_weight_1 j)) (ξ Z w (pair_weight j)) = 2 * κ

def residue_dist_le_sqrt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (h z V : W.M.F) (c : ℝ≥0) (κ : ℝ),
    (c + 2) * isi_100 z ^ 2 - κ ≤ matrix_family_bilinear_form h z → dist h V ≤ c * isi_100 z → matrix_family_bilinear_form z V = 2 * isi_100 z ^ 2 - κ →
    matrix_family_bilinear_form V V + 4 * isi_100 z ^ 2 - 4 * matrix_family_bilinear_form z V = 2 * κ → dist h ((c + 2) • z) ≤ √(2 * κ)

def modular_combination_estimate : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n) (ξ : local_measure_index W n) (κ : ℝ),
    SumPullbackCompatibility ζ ξ κ → local_measure_threshold_condition ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ n))
      (w : Matrix Bool A (witt_vector_ring p)) (j : Fin n) (k : ℕ) (N : Fin k → ℤ) (c : Fin k → ℝ≥0) (s : witt_vector_ring p),
      siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → Function.Injective (fun v => (N v : ZMod p)) →
      (∀ v, IsUnit (s - (N v : witt_vector_ring p))) → (∀ v, c v ≤ 1) →
      (∑ v, (c v : ℝ)) * isi_100 (ξ Z (witt_row_transform s w) (signed_coordinate_weight_1 j)) ^ 2 - κ ≤
        matrix_family_bilinear_form (perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p)) (fun v => c v • ξ Z (witt_row_transform (N v : witt_vector_ring p) w) (signed_coordinate_weight_1 j))
          (witt_to_projective_point s)) (ξ Z (witt_row_transform s w) (signed_coordinate_weight_1 j))

def modular_prime_condition_9 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (k : ℕ) (N : Fin (k + 2) → ℤ) (u : Fin (k + 2) → W.M.F)
    (s : witt_vector_ring p), Function.Injective (fun v => (N v : ZMod p)) →
    dist (perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p)) u (witt_to_projective_point s)) (u 0 ⊞₂ u 1) ≤ ∑ v : Fin k, isi_100 (u v.succ.succ)

def prime_residue_reduction : Prop := binary_sum_of_unit_difference → residue_dist_prime_residue_bound → residue_dist_le_sqrt → modular_combination_estimate → modular_prime_condition_9 → prime_reduction_property

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
