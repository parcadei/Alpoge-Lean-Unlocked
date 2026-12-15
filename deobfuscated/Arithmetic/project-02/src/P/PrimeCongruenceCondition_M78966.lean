import P.PadicRowComparison_M95438

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

def has_root_mod_prime : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ) (ξ : local_measure_index W n) (κ : ℝ) (ζ : IndependentSum W n),
  SumPullbackCompatibility ζ ξ κ → paired_row_transform_measure_comparison ξ κ → local_measure_threshold_condition ξ κ

def residue_approximation_transfer : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ) (ξ : local_measure_index W n) (κ : ℝ) (ζ : IndependentSum W n),
  SumPullbackCompatibility ζ ξ κ → local_measure_scale_condition ξ κ → paired_row_transform_measure_comparison ξ κ

def prime_residue_condition_13 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ) (ξ : local_measure_index W n) (κ : ℝ) (ζ : IndependentSum W n),
  SumPullbackCompatibility ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : witt_vector_ring p)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) (c₁ c₂ : weighted_atlas_transform.TranscendentalParameter (weighted_atlas_transform.ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (PrimeLocalAnalysis.padic_matrix_set_transform p) p) W.M),
    siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → Function.Injective (Sum.elim top bot) →
    WeightedRowPairData ξ κ Z w top bot N s a b₁ c₁ → WeightedRowPairData ξ κ Z w top bot N s a b₂ c₂ →
    WeightedRowPairData ξ κ Z w top bot N s a (b₁ + b₂) (c₁ ⊞₂ c₂)

def modular_prime_congruence_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ) (ξ : local_measure_index W n) (κ : ℝ) (ζ : IndependentSum W n),
  SumPullbackCompatibility ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : witt_vector_ring p)
    (a b : σ × Fin n → ℝ≥0), siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → Function.Injective (Sum.elim top bot) →
    (∀ β j, b (top β, j) = b (bot β, j)) →
    WeightedRowPairData ξ κ Z w top bot N s a b (weighted_atlas_transform.TranscendentalParameter.algebraic_relation_of_cofinite_specializations (weighted_atlas_transform.ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (PrimeLocalAnalysis.padic_matrix_set_transform p) p) (ξ Z w b))

open Classical in
def prime_congruence_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ) (ξ : local_measure_index W n) (κ : ℝ) (ζ : IndependentSum W n),
  SumPullbackCompatibility ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : witt_vector_ring p)
    (a : σ × Fin n → ℝ≥0) (β : B) (c : weighted_atlas_transform.TranscendentalParameter (weighted_atlas_transform.ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (PrimeLocalAnalysis.padic_matrix_set_transform p) p) W.M),
    siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → Function.Injective (Sum.elim top bot) →
    PadicRowComparison ξ κ Z w (top β) (bot β) (redistribute_residue_weights (top β) (bot β) a)
      (insert ((s.coeff 0 : PrimeLocalAnalysis.padic_matrix_set_transform p)) (Finset.univ.image fun v => ((N v : witt_vector_ring p).coeff 0 : PrimeLocalAnalysis.padic_matrix_set_transform p))) c →
    WeightedRowPairData ξ κ Z w top bot N s a (redistribute_residue_weights (top β) (bot β) a) c

def prime_residue_condition_60 : Prop := prime_measure_square_corner_bounds → ExactFibreBounds.auxiliary_hypothesis →
  independent_sum_bound fun {p} _ _ {_} {n} ζ ξ κ => residue_independence_condition ξ → SumPullbackCompatibility ζ ξ κ → independent_sum_matrix_condition ζ ξ κ →
    ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → characteristic_locus → ZMod (p ^ n))
      (w : Matrix σ A (witt_vector_ring p)) (α γ : σ) (e : σ × Fin n → ℝ≥0) (F : Finset (PrimeLocalAnalysis.padic_matrix_set_transform p)), α ≠ γ →
      siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → (∀ l j, l ≠ α → l ≠ γ → e (l, j) = 0) →
      weight_vector_condition (fun j => e (α, j)) (fun j => e (γ, j)) → ∃ c, PadicRowComparison ξ κ Z w α γ e F c

def prime_modular_condition_1 : Prop := has_root_mod_prime → residue_approximation_transfer → prime_residue_condition_13 → modular_prime_congruence_condition → prime_congruence_condition →
  prime_residue_condition_60 → ExactFibreBounds.auxiliary_hypothesis → local_measure_of_independent_sum_conditions

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
