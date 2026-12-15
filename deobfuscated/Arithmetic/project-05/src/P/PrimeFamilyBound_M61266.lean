module
public import P.NonzeroDigitCount_M77144
public import Mathlib.Computability.Partrec

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

def prime_counting_bound_2 (κ C : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k N : ℕ, 0 < N → N.Coprime g → nonzero_digit_count g N ≤ k →
    (N : ℝ) ≤ C g k * (naturalRadical_1 N : ℝ) ^ (κ g k)

def prime_bound_spec (Q : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k N y q : ℕ, N.Coprime g → nonzero_digit_count g N ≤ k → 2 ≤ y →
    N = y ^ q → q ≤ Q g k

def prime_length_spec (L : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k N : ℕ, 2 ≤ N → N.Coprime g → nonzero_digit_count g N ≤ k →
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ Real.log N ≤ L g k * p

def prime_family_index_bound (κ : ℕ → ℕ) (k : ℕ) : ℕ := ∑ n ∈ Finset.range (k + 2), κ n

def prime_family_bound_1 (C κ : ℕ → ℕ) (g k : ℕ) : ℕ :=
  g * (∑ n ∈ Finset.range (k + 2), C n) * g.factorial ^ prime_family_index_bound κ k + g

def prime_family_bound (C κ : ℕ → ℕ) (g k : ℕ) : ℕ :=
  max (prime_family_index_bound κ k) 1 + Nat.log 2 (max (prime_family_bound_1 C κ g k) 1) + 1

def finite_prime_threshold (C κ : ℕ → ℕ) (g k : ℕ) : ℕ :=
  Nat.log 2 (max (prime_family_bound_1 C κ g k) 1) + 1 + 2 * max (prime_family_index_bound κ k) 1

def computable_prime_family_condition : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → primitive_zero_sum_radical_bound_1 n (κ n) (C n)) →
    prime_counting_bound_2 (fun _ k ↦ prime_family_index_bound κ k) (prime_family_bound_1 C κ)

def effective_prime_set_bound : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → primitive_zero_sum_radical_bound_1 n (κ n) (C n)) →
    prime_bound_spec (prime_family_bound C κ)

def prime_enumeration_condition : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → primitive_zero_sum_radical_bound_1 n (κ n) (C n)) →
    prime_length_spec (finite_prime_threshold C κ)

def finite_prime_selection_condition : Prop :=
  ∀ κ C : ℕ → ℕ, Computable κ → Computable C →
    Computable₂ (prime_family_bound_1 C κ) ∧ Computable₂ (prime_family_bound C κ) ∧
      Computable₂ (finite_prime_threshold C κ)

def prime_set_computability : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → primitive_zero_sum_radical_bound_1 n (κ n) (C n)) → finite_prime_condition_10 →
    prime_counting_bound_2 (fun _ k ↦ prime_family_index_bound κ k) (prime_family_bound_1 C κ)

def effective_prime_set_condition : Prop :=
  ∀ κ C : ℕ → ℕ → ℕ, prime_counting_bound_2 κ C →
    prime_bound_spec (fun g k ↦ max (κ g k) 1 + Nat.log 2 (max (C g k) 1) + 1)

def computable_prime_bound_1 : Prop :=
  ∀ κ C : ℕ → ℕ → ℕ, prime_counting_bound_2 κ C →
    prime_length_spec (fun g k ↦ Nat.log 2 (max (C g k) 1) + 1 + 2 * max (κ g k) 1)

end Corollaries_1
