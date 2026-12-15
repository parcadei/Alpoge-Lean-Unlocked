import P.ExistsNormalizedGenericPoint_M58505
import P.WittCoordinateLift_M77920

namespace NumberFieldEmbeddings_1

open NumberField Height Matrix Module Real Eff_100

def degree_height_bound (g M d D A : ℕ) : Prop :=
  ∀ (K : Equ_100) [NumberField K] (X : Abe_100 K) (S : Finset (Pad_200 K)) (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _)
    (u : _ →+ WittCoordinateLift X σ), finrank ℚ K ≤ d → dim X = g → (∀ w ∉ S, iterated_derivative_bound X w) → AbelianUniformizationCondition (U := U) t u →
    ∃ (L : Equ_100) (_ : NumberField L) (z : AlgebraicPeriodData (8 * g) M L) (N : Matrix _ (Fin (dim X)) ℂ) (R : Matrix _ _ ℂ),
      finrank ℚ L ≤ D ∧ (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : _ ⊕ Fin (8 * g) → ℤ, u (R *ᵥ fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧
      (∀ v, u v = 0 ↔ ∃ m : _ ⊕ Fin (8 * g) → ℤ, N *ᵥ v = fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def number_field_ideal_condition_15 : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M →
  period_log_height_discriminant_bound (8 * g) M C → (∀ n ≤ D (g + M + d), C n ≤ A) → degree_height_bound g M d (D (g + M + d)) (D (g + M + d) * A)

def uniform_ideal_bound_condition (g M d k D A : ℕ) : Prop :=
  ∀ (K : Equ_100) [NumberField K] (X : Abe_100 K) (S : Finset (Pad_200 K)) (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _)
    (u : _ →+ WittCoordinateLift X σ) (Ω N : Matrix (Fin (dim X)) (Fin (dim X)) ℂ), finrank ℚ K ≤ d → dim X = g →
    (∀ w ∉ S, iterated_derivative_bound X w) → AbelianUniformizationCondition (U := U) t u → ComplexArithmetic.K.Adj_101 Ω → N.det ≠ 0 →
    (∀ v, u (N *ᵥ v) = 0 → ∃ m : _ ⊕ Fin (dim X) → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (dim X) → ℤ, k • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    ∃ (L : Equ_100) (_ : NumberField L) (z : AlgebraicPeriodData (dim X) M L), z.Ω = Ω ∧ finrank ℚ L ≤ D ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def computable_uniform_ideal_bound : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d k A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M → k ≠ 0 →
  period_log_height_discriminant_bound g M C → (∀ n ≤ D (g + M + d + k), C n ≤ A) →
    uniform_ideal_bound_condition g M d k (D (g + M + d + k)) (D (g + M + d + k) * A)

def divisible_level_degree_height_bounds : Prop := ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d, ∃ D A, degree_height_bound g M d D A

def number_field_ideal_condition_7 : Prop := ∃ (M : ℕ → ℕ) (D : ℕ → ℕ → ℕ), Computable M ∧ Computable₂ D ∧
  ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ ∀ d, degree_height_bound g (M g) d (D g d) (D g d)

end NumberFieldEmbeddings_1
