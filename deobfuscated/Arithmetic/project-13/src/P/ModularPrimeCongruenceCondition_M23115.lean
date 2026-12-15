import P.PadicRowComparison_M78178

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

def has_root_mod_prime : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ) (ξ : local_measure_index W n) (κ : ℝ) (ζ : IndependentSum W n),
  SumPullbackCompatibility ζ ξ κ → paired_row_transform_measure_comparison ξ κ → local_measure_threshold_condition ξ κ

def residue_approximation_transfer : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ) (ξ : local_measure_index W n) (κ : ℝ) (ζ : IndependentSum W n),
  SumPullbackCompatibility ζ ξ κ → local_measure_scale_condition ξ κ → paired_row_transform_measure_comparison ξ κ

def modular_prime_congruence_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ) (ξ : local_measure_index W n) (κ : ℝ) (ζ : IndependentSum W n),
  SumPullbackCompatibility ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : witt_vector_ring p)
    (a b : σ × Fin n → ℝ≥0), siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → Function.Injective (Sum.elim top bot) →
    (∀ β j, b (top β, j) = b (bot β, j)) →
    WeightedRowPairData ξ κ Z w top bot N s a b (weighted_atlas_transform.TranscendentalParameter.algebraic_relation_of_cofinite_specializations (weighted_atlas_transform.ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (PrimeLocalAnalysis.padic_matrix_set_transform p) p) (ξ Z w b))

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
