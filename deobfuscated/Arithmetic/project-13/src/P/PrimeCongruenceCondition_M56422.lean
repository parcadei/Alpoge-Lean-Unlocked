import P.ModularPrimeCongruenceCondition_M23115

open scoped NNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

def prime_congruence_condition_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ)
    (ξ : local_measure_index W n) (κ : ℝ) (ζ : IndependentSum W n),
  SumPullbackCompatibility ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      [Fintype B]
    (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ)
    (s : witt_vector_ring p)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) (c₁ c₂ : weighted_atlas_transform.TranscendentalParameter (weighted_atlas_transform.ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (PrimeLocalAnalysis.padic_matrix_set_transform p) p) W.M),
    siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → Function.Injective (Sum.elim top bot) →
    Function.Injective (fun v => (N v : ZMod p)) →
    WeightedRowPairData ξ κ Z w top bot N s a b₁ c₁ → WeightedRowPairData ξ κ Z w top bot N s a b₂ c₂ →
    WeightedRowPairData ξ κ Z w top bot N s a (b₁ + b₂) (c₁ ⊞₂ c₂)

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
