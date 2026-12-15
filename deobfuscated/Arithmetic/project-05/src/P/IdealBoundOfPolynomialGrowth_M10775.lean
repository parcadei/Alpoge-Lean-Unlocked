import P.ExistsNormalizedGenericPoint_M31616

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open NumberField Height Matrix Module Real

def degree_height_bound (g M d D A : ℕ) : Prop :=
  ∀ (K : faltings_data) [NumberField K] (X : AbelianVariety_2 K) (S : Finset (faltings_base_field K))
    (σ : K →+* ℂ) (U : _) (t : Fin (faltings_bound X) → _)
    (u : _ →+ integral_realization_type X σ), finrank ℚ K ≤ d → faltings_bound X = g →
      (∀ w ∉ S, padic_embedding_condition X w) → SurjectiveSectionParametrization (U := U) t u →
    ∃ (L : faltings_data) (_ : NumberField L) (z : AlgebraicPeriodData (8 * g) M L)
      (N : Matrix _ (Fin (faltings_bound X)) ℂ) (R : Matrix _ _ ℂ),
      finrank ℚ L ≤ D ∧ (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : _ ⊕ Fin (8 * g) → ℤ, u (R *ᵥ fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧
      (∀ v, u v = 0 ↔ ∃ m : _ ⊕ Fin (8 * g) → ℤ, N *ᵥ v = fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def number_field_ideal_condition_15 : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M →
  period_log_height_discriminant_bound (8 * g) M C → (∀ n ≤ D (g + M + d), C n ≤ A) →
    degree_height_bound g M d (D (g + M + d)) (D (g + M + d) * A)

def uniform_ideal_bound_condition (g M d k D A : ℕ) : Prop :=
  ∀ (K : faltings_data) [NumberField K] (X : AbelianVariety_2 K) (S : Finset (faltings_base_field K))
    (σ : K →+* ℂ) (U : _) (t : Fin (faltings_bound X) → _)
    (u : _ →+ integral_realization_type X σ) (Ω N : Matrix (Fin (faltings_bound X)) (Fin (faltings_bound X)) ℂ),
      finrank ℚ K ≤ d → faltings_bound X = g →
    (∀ w ∉ S, padic_embedding_condition X w) → SurjectiveSectionParametrization (U := U) t u → is_period_matrix Ω →
      N.det ≠ 0 →
    (∀ v, u (N *ᵥ v) = 0 → ∃ m : _ ⊕ Fin (faltings_bound X) → ℤ, v = fromCols Ω 1 *ᵥ fun j =>
      (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (faltings_bound X) → ℤ, k • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    ∃ (L : faltings_data) (_ : NumberField L) (z : AlgebraicPeriodData (faltings_bound X) M L), z.Ω = Ω ∧
      finrank ℚ L ≤ D ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def computable_uniform_ideal_bound : Prop :=
  ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d k A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M → k ≠ 0 →
  period_log_height_discriminant_bound g M C → (∀ n ≤ D (g + M + d + k), C n ≤ A) →
    uniform_ideal_bound_condition g M d k (D (g + M + d + k)) (D (g + M + d + k) * A)

def divisible_level_degree_height_bounds : Prop := ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d, ∃ D A, degree_height_bound g M d D A

end NumberFieldEmbeddings_1

end

namespace NumberFieldEmbeddings_1

variable {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem ideal_bound_of_polynomial_growth (p : number_field_ideal_condition_15) (h : polynomial_growth_bounds_compatible M C) : divisible_level_degree_height_bounds := fun g =>
  have ⟨_, _, p⟩ := p
  have ⟨a, b, c⟩ := h (8 * g)
  ⟨_, a, b, fun d => ⟨_, _, p g _ d _ _ a b c fun _ l =>
    Finset.le_sup (Finset.mem_range_succ_iff.2 l)⟩⟩

end NumberFieldEmbeddings_1
