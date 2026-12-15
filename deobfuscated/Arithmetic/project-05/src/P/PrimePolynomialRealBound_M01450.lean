module
public import P.PolynomialComplexity_M34241

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial

def prime_polynomial_real_bound_1 (r : ℕ) (A : ℝ) : ℝ := 1 / (8 * r * (|A| + 1))

def prime_polynomial_condition_8 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ l₀ : ℕ, ∀ S : Finset ℤ,
    (∀ s ∈ S, ∀ t ∈ S, s ≠ t → (l₀ : ℤ) < |s - t|) → ((relation_endomorphism f S).map (Int.castRingHom ℚ)).Separable

def nat_degree_shift_product : Prop := ∀ (f : ℤ[X]) (S : Finset ℤ), (relation_endomorphism f S).natDegree = S.card * f.natDegree

def prime_polynomial_bound_7 : Prop :=
  ∀ (f : ℤ[X]) (S : Finset ℤ) (m : ℤ), (relation_endomorphism f S).eval m = ∏ s ∈ S, f.eval (m + s)

def polynomial_prime_divisibility : Prop :=
  ∀ (f : ℤ[X]) (J : ℕ), ∃ C : ℝ, ∀ (S : Finset ℤ) (W : ℕ), S.card ≤ J → (∀ s ∈ S, |s| ≤ W) →
    ∀ i, Real.log (max 1 |((relation_endomorphism f S).coeff i : ℝ)|) ≤ C + J * f.natDegree * Real.log (1 + W)

def prime_polynomial_estimate_2 : Prop := ∀ (g : ℤ[X]) (a : ℤ), Corollaries_1.differential_exactness g a 1 = g.eval a

def radical_mul_primes_le_abs_prod : Prop :=
  ∀ (J : ℕ) (x : Fin J → ℤ) (p : Fin J → ℕ), (∀ i, (p i).Prime) → (∀ i, x i ≠ 0) → (∀ i, (p i : ℤ) ^ 2 ∣ x i) →
    AbcStatement_1.naturalRadical_1 (∏ i, x i).natAbs * ∏ i, p i ≤ (∏ i, x i).natAbs

def prime_polynomial_condition_10 : Prop :=
  ∀ (f : ℤ[X]) (A : ℝ) (l₀ : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree →
    polynomial_approximation_bound_1 (3 * f.natDegree) (1 / 4) A →
    (∀ S : Finset ℤ, (∀ s ∈ S, ∀ t ∈ S, s ≠ t → (l₀ : ℤ) < |s - t|) →
      ((relation_endomorphism f S).map (Int.castRingHom ℚ)).Separable) →
    ∃ M : ℕ, ∀ m s t : ℕ, M ≤ m → l₀ < s → s + l₀ < t → (t : ℝ) ≤ (m : ℝ) ^ prime_polynomial_real_bound_1 f.natDegree A →
      ¬ (indexed_integer_polynomial_condition f m ∧ indexed_integer_polynomial_condition f (m + s) ∧ indexed_integer_polynomial_condition f (m + t))

end w_arith.FinitePolynomialEstimates
