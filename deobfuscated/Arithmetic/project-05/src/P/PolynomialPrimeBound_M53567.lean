module
public import P.IdealHeightCondition_M49717

@[expose] public section

namespace Corollaries_1

open Polynomial power_nonresonance

def polynomial_prime_bound_4 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ 2 ∣ f.eval m) →
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ s : Finset ℕ, s ⊆ Finset.Icc 1 N ∧
      c * N ≤ s.card ∧ (∀ n ∈ s, f.eval (n : ℤ) ≠ 0) ∧
        ∀ m ∈ s, ∀ n ∈ s, m ≠ n → ¬ IsSquare (f.eval (m : ℤ) * f.eval (n : ℤ))

def polynomial_prime_condition_9 : Prop := separable_polynomial_radical_lower_bound_1 → polynomial_prime_bound_4

open scoped Classical in
def polynomial_prime_criterion_3 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ 2 ∣ f.eval m) →
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * N ≤ ((Finset.Icc 1 N).filter fun n : ℕ => integer_degree_condition_1 2 (f.eval (n : ℤ))).card

def polynomial_prime_criterion_2 : Prop :=
  weighted_homogeneity_condition_1 → multivariate_polynomial_relation_condition → polynomial_prime_criterion_3

def polynomial_prime_assumption : Prop := polynomial_prime_criterion_3 → polynomial_prime_bound_4

end Corollaries_1
