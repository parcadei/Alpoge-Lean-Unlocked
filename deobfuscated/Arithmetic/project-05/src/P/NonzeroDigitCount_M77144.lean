module
public import P.IntegerExponentCondition_M05909

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

def nonzero_digit_count (g N : ℕ) : ℕ := ((Nat.digits g N).filter (· ≠ 0)).length

def radical_power_bound_of_prime_set_bound : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k : ℕ, ∃ κ C : ℝ, ∀ N : ℕ, 0 < N → N.Coprime g →
    nonzero_digit_count g N ≤ k → (N : ℝ) ≤ C * (naturalRadical_1 N : ℝ) ^ κ

def prime_finset_condition_holds_2 : Prop := exists_uniform_growth_constants_1 → radical_power_bound_of_prime_set_bound

def prime_factorization_condition : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k : ℕ, ∃ Q : ℕ, ∀ N y q : ℕ, N.Coprime g → nonzero_digit_count g N ≤ k →
    2 ≤ y → N = y ^ q → q ≤ Q

def prime_finset_property_4 : Prop := exists_uniform_growth_constants_1 → prime_factorization_condition

def prime_product_condition_1 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → N.Coprime g →
    nonzero_digit_count g N ≤ k → ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ c * Real.log N ≤ p

def prime_finset_criterion_2 : Prop := exists_uniform_growth_constants_1 → prime_product_condition_1

def finite_prime_condition_10 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ N : ℕ, ∃ (E : Finset ℕ) (d : ℕ → ℕ), E.card = nonzero_digit_count g N ∧
    (∀ i ∈ E, 0 < d i ∧ d i < g) ∧ N = ∑ i ∈ E, d i * g ^ i

def prime_finset_hypothesis_1 : Prop := exists_uniform_growth_constants_1 → finite_prime_condition_10 → radical_power_bound_of_prime_set_bound

def prime_finset_relation : Prop := radical_power_bound_of_prime_set_bound → prime_factorization_condition

def prime_finset_bound_6 : Prop := radical_power_bound_of_prime_set_bound → prime_product_condition_1

end Corollaries_1
