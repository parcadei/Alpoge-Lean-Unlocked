module
public import P.FinitePrimeCondition_M38247

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3

def arithmetic_count_weight_multiplicativity : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, prime_family_bound_spec f →
    arithmetic_count_weight f 0 = 0 ∧ arithmetic_count_weight f 1 = 1 ∧
    ∀ m n : ℕ, m.Coprime n → arithmetic_count_weight f (m * n) = arithmetic_count_weight f m * arithmetic_count_weight f n

def prime_finset_condition_1 : Prop :=
  prime_volume_condition → factorization_products_congr_mod_sixth_power → factorization_product_bounds → arithmetic_count_weight_multiplicativity

def prime_finset_bound_3 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ A B : ℤ,
    (prime_power_residue p 1 A B : ℝ) =
      -(prop_indicator (prime_pair_condition_1 p 2 A B) + prop_indicator (prime_pow_dvd_pair p 1 2 A B)) ∧
    prime_power_residue p 2 A B = 0 ∧
    ∀ k : ℕ, 1 ≤ k → (prime_power_residue p (k + 2) A B : ℝ) =
      prop_indicator (prime_pair_condition_1 p (k + 1) A B) - prop_indicator (prime_pair_condition_1 p (k + 2) A B) +
      (if 5 ≤ k then
        prop_indicator (prime_curve_condition p (k - 4) A B) - prop_indicator (prime_curve_condition p (k - 3) A B)
      else 0) + local_indicator_difference p A B k

def prime_factor_condition_1 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), p.Prime → 5 ≤ p →
    arithmetic_count_weight f p = -1 / (p : ℝ) ^ 2 ∧
    ∀ k : ℕ, arithmetic_count_weight f (p ^ (k + 2)) = prime_weight_at_index p k * ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6)

def prime_finset_hypothesis : Prop := prime_finset_bound_3 → prime_measure_bound_condition → congruence_indicator_lattice_sum_formula → prime_curve_indicator_lattice_sum_formula → prime_factor_condition_1

def number_field_extension_property_3 : Prop :=
  ∀ p : ℕ, 5 ≤ p →
    (∀ k : ℕ, 0 ≤ prime_weight_at_index p k ∧ prime_weight_at_index p k ≤ 3 / (p : ℝ) ^ (k + 1)) ∧
    HasSum (fun k : ℕ => prime_weight_at_index p k * ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6))
      (prime_inverse_sixth_weight p - 1 + 1 / (p : ℝ) ^ 2) ∧ 1 ≤ prime_inverse_sixth_weight p

def prime_finset_estimate_9 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), (p = 2 ∨ p = 3) →
    arithmetic_count_weight f p = -1 ∧ (∀ k : ℕ, arithmetic_count_weight f (p ^ (k + 2)) = prime_local_weight f p k) ∧
    (∀ k : ℕ, 0 ≤ prime_local_weight f p k ∧
      prime_local_weight f p k ≤ (p : ℝ) ^ 12 * (p : ℝ) ^ (-(k : ℝ) / 6)) ∧ 0 < prime_local_weight f p 0

def small_prime_lattice_sum_condition : Prop := prime_measure_condition_19 → prime_finset_estimate_9

def prime_count_condition_2 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), p.Prime → 5 ≤ p →
    HasSum (fun e : ℕ => arithmetic_count_weight f (p ^ e)) (prime_inverse_sixth_weight p) ∧
    ∀ E : ℕ, ∑ e ∈ Finset.range E, |arithmetic_count_weight f (p ^ e)| * ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36) ≤
      1 + 20 * (p : ℝ) ^ (-(13 : ℝ) / 12)

def prime_geometric_sum_condition : Prop := prime_factor_condition_1 → number_field_extension_property_3 → prime_count_condition_2

def small_prime_weight_series_bounds : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), (p = 2 ∨ p = 3) →
    HasSum (fun e : ℕ => arithmetic_count_weight f (p ^ e)) (prime_weight_of_function f p) ∧ 0 < prime_weight_of_function f p ∧
    ∀ E : ℕ, ∑ e ∈ Finset.range E, |arithmetic_count_weight f (p ^ e)| * ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36) ≤
      (p : ℝ) ^ 17

def prime_finset_bound_1 : Prop := prime_finset_estimate_9 → small_prime_weight_series_bounds

def prime_factor_count_bound_1 : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, prime_family_bound_spec f → ∀ N : ℕ,
    ∑ n ∈ Finset.Icc 1 N, |arithmetic_count_weight f n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ prime_threshold

def prime_finset_criterion : Prop :=
  arithmetic_count_weight_multiplicativity → sum_divisors_eq_prod_prime_power_sums → prime_count_condition_2 → small_prime_weight_series_bounds → prime_factor_count_bound_1

def prime_set_estimate : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, prime_family_bound_spec f →
    Multipliable (fun p : Nat.Primes => local_polynomial_weight f p) ∧ ∀ Y : ℝ, 1 ≤ Y →
      |∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, arithmetic_count_weight f n - ∏' p : Nat.Primes, local_polynomial_weight f p| ≤
        prime_threshold * Y ^ (-(1 : ℝ) / 36)

def prime_sum_tail_condition : Prop :=
  arithmetic_count_weight_multiplicativity → prime_factor_count_bound_1 → prime_count_condition_2 → small_prime_weight_series_bounds → prime_set_estimate

def prime_finset_product_condition : Prop :=
  prime_set_estimate → number_field_extension_property_3 → small_prime_weight_series_bounds → finite_measure_hypothesis_1 → curve_prime_asymptotic_equivalence

def prime_weight_condition_9 : Prop :=
  prime_set_estimate → finite_measure_hypothesis_1 → ∀ C₁ C₂ : ℕ → ℕ, dedekind_ideal_count_condition C₂ → prime_count_bound_2 C₁ →
    prime_count_bounds C₁ C₂ → local_curve_bound_1 (combined_prime_bound C₁ C₂)

def prime_cardinality_bound_2 : Prop :=
  0 < local_exponent_euler_product_constant → curve_prime_condition_1 → reduction_condition_3

def prime_finset_sum_condition : Prop := finite_computation_bound → local_model_condition_1

end Corollaries_1.ConductorCount_1
