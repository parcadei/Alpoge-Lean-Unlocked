module
public import P.PolynomialPrimeBound_M53567
public import P.PrimeFactorCondition_M77324

@[expose] public section

namespace Corollaries_1

open Polynomial power_nonresonance

def prime_degree_height_bound (K : ℕ → ℕ → ℕ → ℕ) (d H : ℕ) : ℕ :=
  2 * polynomial_family_size_bound_1 K d H 2 + 4

def polynomial_prime_cutoff (d H : ℕ) : ℕ := 16 * 4 ^ (2 * polynomial_degree_height_bound d H)

open scoped Classical in
def polynomial_prime_bounds_with (N₀ D : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ 2 ∣ f.eval m) → ∀ N : ℕ, N₀ f.natDegree H ≤ N →
      (N : ℝ) / D f.natDegree H ≤
        ((Finset.Icc 1 N).filter fun n : ℕ ↦ integer_degree_condition_1 2 (f.eval (n : ℤ))).card

def prime_polynomial_thresholds (N₀ D : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → ∀ H : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ 2 ∣ f.eval m) →
      ∀ N : ℕ, N₀ f.natDegree H ≤ N → ∃ s : Finset ℕ, s ⊆ Finset.Icc 1 N ∧
        (N : ℝ) / D f.natDegree H ≤ s.card ∧ (∀ n ∈ s, f.eval (n : ℤ) ≠ 0) ∧
          ∀ m ∈ s, ∀ n ∈ s, m ≠ n → ¬ IsSquare (f.eval (m : ℤ) * f.eval (n : ℤ))

def polynomial_prime_estimate_3 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, uniform_degree_threshold (polynomial_count_bound K) →
    polynomial_sieve_density_lower_bound →
      prime_polynomial_thresholds (prime_degree_height_bound K) fun d H ↦ d * polynomial_prime_cutoff d H

def prime_polynomial_value_bound : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, uniform_degree_threshold (polynomial_count_bound K) →
    polynomial_sieve_density_lower_bound →
      polynomial_prime_bounds_with (prime_degree_height_bound K) polynomial_prime_cutoff

def polynomial_prime_hypothesis_4 : Prop :=
  ∀ N₀ D : ℕ → ℕ → ℕ, polynomial_prime_bounds_with N₀ D →
    prime_polynomial_thresholds N₀ fun d H ↦ d * D d H

theorem prime_polynomial_bound_of_auxiliary_estimates (hL : prime_polynomial_value_bound)
    (hQ : polynomial_prime_hypothesis_4) : polynomial_prime_estimate_3 :=
  fun K hI hD ↦ hQ _ _ (hL K hI hD)

end Corollaries_1
