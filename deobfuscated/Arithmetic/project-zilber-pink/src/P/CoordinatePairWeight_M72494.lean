import P.PrimeCongruenceCondition_M78966

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

def coordinate_pair_weight {σ : Type} [DecidableEq σ] (α γ : σ) (j : Fin n) : σ × Fin n → ℝ≥0 := fun x =>
  if x.1 = α ∧ x.2 = j then 1 else if x.1 = γ ∧ (x.2 : ℕ) + 1 = j then 1 else 0

def identity_matrix_witness : Prop := prime_measure_square_corner_bounds → ExactFibreBounds.auxiliary_hypothesis →
  independent_sum_bound fun {p} _ _ {_} {n} ζ ξ κ => residue_independence_condition ξ → SumPullbackCompatibility ζ ξ κ → independent_sum_matrix_condition ζ ξ κ →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ n)) (α γ : A) (j : Fin n)
      (F : Finset (PrimeLocalAnalysis.padic_matrix_set_transform p)), α ≠ γ → siegel_uniformization_1 (fun ω α => Z α ω) →
      ∃ c, PadicRowComparison ξ κ Z (1 : Matrix A A (witt_vector_ring p)) α γ (coordinate_pair_weight α γ j) F c

def modular_matrix_witness : Prop := prime_measure_square_corner_bounds →
  independent_sum_bound fun {p} _ _ {_} {n} ζ ξ κ => residue_independence_condition ξ → SumPullbackCompatibility ζ ξ κ →
    (∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ n)) (α γ : A) (j : Fin n)
      (F : Finset (PrimeLocalAnalysis.padic_matrix_set_transform p)), α ≠ γ → siegel_uniformization_1 (fun ω α => Z α ω) →
      ∃ c, PadicRowComparison ξ κ Z (1 : Matrix A A (witt_vector_ring p)) α γ (coordinate_pair_weight α γ j) F c) →
    ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → characteristic_locus → ZMod (p ^ n))
      (w : Matrix σ A (witt_vector_ring p)) (α γ : σ) (j : Fin n) (F : Finset (PrimeLocalAnalysis.padic_matrix_set_transform p)), α ≠ γ →
      siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → ∃ c, PadicRowComparison ξ κ Z w α γ (coordinate_pair_weight α γ j) F c

def prime_residue_condition_80 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ) (ξ : local_measure_index W n) (κ : ℝ) (ζ : IndependentSum W n),
  SumPullbackCompatibility ζ ξ κ → ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) (α γ : σ), α ≠ γ → siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w →
    (∀ (j : Fin n) (F : Finset (PrimeLocalAnalysis.padic_matrix_set_transform p)), ∃ c, PadicRowComparison ξ κ Z w α γ (coordinate_pair_weight α γ j) F c) →
    ∀ (e : σ × Fin n → ℝ≥0) (F : Finset (PrimeLocalAnalysis.padic_matrix_set_transform p)), (∀ l j, l ≠ α → l ≠ γ → e (l, j) = 0) →
      weight_vector_condition (fun j => e (α, j)) (fun j => e (γ, j)) → ∃ c, PadicRowComparison ξ κ Z w α γ e F c

def prime_congruence_hypothesis : Prop := identity_matrix_witness → modular_matrix_witness → prime_residue_condition_80 → prime_residue_condition_60

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
