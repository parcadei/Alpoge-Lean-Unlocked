module
public import P.PolynomialSizeBound_M98151

@[expose] public section

noncomputable section

namespace Corollaries_1.power_nonresonance

open Polynomial Finset Real Corollaries_1

def uniform_degree_threshold (N₀ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → ∀ a b N L : ℕ, N₀ f.natDegree H k a b ≤ N → N ≤ L ^ (a + 1) → L ≤ N →
      |(count_interval_polynomial_values f k N L : ℝ) - polynomial_density f k * L| ≤
        (L : ℝ) / ((b : ℝ) + 1)

def prime_factor_condition : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, ternary_polynomial_bound_spec K →
    uniform_degree_threshold (polynomial_count_bound K)

def polynomial_sieve_density_lower_bound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) →
      polynomial_sieve_constant f.natDegree H k ≤ polynomial_density f k

def prime_polynomial_uniform_cutoff (N₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) →
      ∀ N : ℕ, N₀ f.natDegree H k ≤ N →
        ∃ m : ℤ, (N : ℤ) < m ∧ m ≤ 2 * N ∧ integer_degree_condition_1 k (f.eval m)

def prime_polynomial_condition_3 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, ternary_polynomial_bound_spec K →
    prime_polynomial_uniform_cutoff (polynomial_family_size_bound_1 K)

open scoped Classical in
def prime_polynomial_degree_cutoff (N₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ a b N L : ℕ, N₀ a b ≤ N → N ≤ L ^ (a + 1) → L ≤ N →
    |(#{m ∈ Ioc N (N + L) | Squarefree m} : ℝ) - 6 / π ^ 2 * (L : ℝ)| ≤
      (L : ℝ) / ((b : ℝ) + 1)

def prime_degree_cutoff_of_uniform_bound : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, ternary_polynomial_bound_spec K →
    prime_polynomial_degree_cutoff (polynomial_pair_bound_1 K)

def prime_polynomial_threshold (N₀ : ℕ → ℕ) : Prop :=
  ∀ a N L : ℕ, N₀ a ≤ N → N ≤ L ^ (a + 1) → L ≤ N → ∃ m ∈ Ioc N (N + L), Squarefree m

def prime_factor_condition_2 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, ternary_polynomial_bound_spec K →
    prime_polynomial_threshold (fun a => polynomial_pair_bound_1 K a 1)

def prime_polynomial_local_condition : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) →
    Computable (fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
        polynomial_count_bound K x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) ∧
      Computable (fun x : ℕ × ℕ × ℕ => polynomial_family_size_bound_1 K x.1 x.2.1 x.2.2) ∧
      Computable (fun x : ℕ × ℕ => polynomial_pair_bound_1 K x.1 x.2)

def prime_lifting_condition_1 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∃ (u v : ℤ[X]) (D : ℤ), D ≠ 0 ∧ |D| ≤ (coefficient_height_power_bound f.natDegree H : ℤ) ∧
      u * f + v * derivative f = Polynomial.C D

def polynomial_prime_distribution : Prop :=
  ∀ (f : ℤ[X]) (H J l : ℕ), f ≠ 0 → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    (integer_polynomial_transform f J l).natDegree = J * f.natDegree ∧
      ∑ i ∈ range (J * f.natDegree + 1), |((integer_polynomial_transform f J l).coeff i : ℝ)| ≤
        polynomial_family_bound f.natDegree H J l

def prime_value_condition_2 : Prop :=
  ∀ (f : ℤ[X]) (H J : ℕ), (f.map (Int.castRingHom ℚ)).Separable →
    (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      ((integer_polynomial_transform f J (polynomial_size_bound_6 H)).map (Int.castRingHom ℚ)).Separable

open scoped Classical in
def prime_polynomial_condition_27 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, ternary_polynomial_bound_spec K → ∀ f : ℤ[X],
    (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      ∀ (J : ℕ) (m : ℤ) (P : ℝ), 1 ≤ P → (∀ i < J, f.eval (m + (i * polynomial_size_bound_6 H : ℕ)) ≠ 0) →
        P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
            (p : ℤ) ^ 2 ∣ f.eval (m + (i * polynomial_size_bound_6 H : ℕ))} ≤
          polynomial_family_iteration_bound K f.natDegree H J * (|(m : ℝ)| + 1) ^ 2

def prime_polynomial_bound_9 : Prop :=
  polynomial_prime_distribution → prime_value_condition_2 → prime_polynomial_condition_27

def moebius_sum_truncation_error_bound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → ∀ z : ℕ, coefficient_height_power_bound f.natDegree H + f.natDegree ≤ z →
      0 ≤ (∏ p ∈ (range (z + 1)).filter Nat.Prime,
          (1 - (polynomial_modulus_bound f (p ^ k) : ℝ) / (p : ℝ) ^ k)) - polynomial_density f k ∧
        (∏ p ∈ (range (z + 1)).filter Nat.Prime,
          (1 - (polynomial_modulus_bound f (p ^ k) : ℝ) / (p : ℝ) ^ k)) - polynomial_density f k ≤
          (f.natDegree : ℝ) / z

def prime_polynomial_uniformity_condition : Prop := prime_lifting_condition_1 → number_field_ideal_condition_4 → moebius_sum_truncation_error_bound

open scoped Classical in
def polynomial_prime_condition_2 : Prop :=
  ∀ (f : ℤ[X]) (k z N L : ℕ),
    |(#{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
          ¬ (p : ℤ) ^ k ∣ f.eval m} : ℝ) -
        L * ∏ p ∈ (range (z + 1)).filter Nat.Prime,
          (1 - (polynomial_modulus_bound f (p ^ k) : ℝ) / (p : ℝ) ^ k)| ≤ 4 ^ (k * z)

open scoped Classical in
def prime_polynomial_criterion_8 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, ternary_polynomial_bound_spec K → ∀ f : ℤ[X],
    (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      ∀ a b N L : ℕ, iterated_polynomial_family_bound K f.natDegree H a b ≤ N → N ≤ L ^ (a + 1) → L ≤ N →
        (#{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ polynomial_size_bound_7 f.natDegree H b < p ∧
            (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ (L : ℝ) / (3 * ((b : ℝ) + 1))

def polynomial_prime_condition : Prop :=
  prime_lifting_condition_1 → ideal_height_condition_3 → polynomial_lifting_condition → prime_polynomial_condition_27 →
    prime_polynomial_criterion_8

def prime_polynomial_hypothesis : Prop :=
  moebius_sum_truncation_error_bound → polynomial_prime_condition_2 → prime_polynomial_criterion_8 → prime_factor_condition

def polynomial_prime_condition_3 : Prop :=
  prime_lifting_condition_1 → number_field_ideal_condition_4 → polynomial_sieve_density_lower_bound

def prime_polynomial_hypothesis_4 : Prop :=
  prime_factor_condition → polynomial_sieve_density_lower_bound → prime_polynomial_condition_3

def prime_polynomial_property_4 : Prop :=
  prime_factor_condition → auxiliary_dedekind_bound_condition → prime_degree_cutoff_of_uniform_bound

def prime_polynomial_global_condition : Prop :=
  prime_degree_cutoff_of_uniform_bound → prime_factor_condition_2

end Corollaries_1.power_nonresonance
