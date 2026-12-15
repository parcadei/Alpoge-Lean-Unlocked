module
public import P.BinaryWeights_M64716

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def weighted_simplex_volume_le_lattice_count : Prop :=
  ∀ (N : ℕ) (w : Fin N → ℝ) (X : Finset (Fin N)) (E V : ℝ), (∀ j, 0 < w j) →
    (MeasureTheory.volume {u : Fin N → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E}).toReal ≤
      ({m : Fin N → ℕ | ∑ j, w j * m j ≤ E}.ncard : ℝ) ∧
    ({m : Fin N → ℕ | ∑ j, w j * m j ≤ E ∧ ∑ j ∈ X, w j * m j < V}.ncard : ℝ) ≤
      (MeasureTheory.volume {u : Fin N → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E + ∑ j, w j ∧
        ∑ j ∈ X, w j * u j < V + ∑ j ∈ X, w j}).toReal

def weighted_simplex_volume_and_ridout_bound : Prop :=
  ∀ (n : ℕ) (w : Fin (2 * n - 1) → ℝ) (X : Finset (Fin (2 * n - 1))) (E V : ℝ), 1 ≤ n → (∀ j, 0 < w j) →
    X.card = n → 0 < E → 0 ≤ V → V ≤ E →
    (MeasureTheory.volume {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E ∧
        ∑ j ∈ X, w j * u j < V}).toReal =
      E ^ (2 * n - 1) / ((2 * n - 1).factorial * ∏ j, w j) * ridout_bound n (V / E) ∧
    (MeasureTheory.volume {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E}).toReal =
      E ^ (2 * n - 1) / ((2 * n - 1).factorial * ∏ j, w j)

end w_arith.Roth_1
