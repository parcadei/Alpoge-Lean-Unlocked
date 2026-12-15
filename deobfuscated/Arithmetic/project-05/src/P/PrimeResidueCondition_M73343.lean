module
public import P.ModifyIdeal_M58571
public import P.PrimeBound_M29757

@[expose] public section

namespace w_arith.FiniteIndexFilters

open AbcStatement_1 Corollaries_1

def prime_residue_condition_16 (p n : ℕ) : Prop :=
  p.Prime ∧ p ∣ Nat.fib n ∧ ¬ p ^ 2 ∣ Nat.fib n ∧ ∀ m : ℕ, 1 ≤ m → m < n → ¬ p ∣ Nat.fib m

def prime_residue_condition_105 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    c * Real.log X ≤
      ({p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (prime_cutoff p)}.ncard : ℝ)

def fib_prime_mod : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    (Nat.fib p : ZMod p) = 5 ^ (p / 2) ∧ 2 * (Nat.fib (p + 1) : ZMod p) = 1 + 5 ^ (p / 2)

def five_pow_half_eq_one_iff : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → ((5 : ZMod p) ^ (p / 2) = 1 ↔ p % 5 = 1 ∨ p % 5 = 4)

def prime_residue_condition_51 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ Nat.fib (prime_cutoff p)

def prime_residue_of_fibonacci_and_five_pow : Prop := fib_prime_mod → five_pow_half_eq_one_iff → prime_residue_condition_51

def fib_mul_mod_sq_1 : Prop :=
  ∀ n k : ℕ, 1 ≤ k →
    (Nat.fib (n * k) : ℤ) ≡ k * Nat.fib n * Nat.fib (n + 1) ^ (k - 1) [ZMOD (Nat.fib n : ℤ) ^ 2]

def prime_residue_bound_9 : Prop :=
  ∀ p n k : ℕ, p.Prime → p ∣ Nat.fib n → ¬ p ^ 2 ∣ Nat.fib n → ¬ p ∣ k → ¬ p ^ 2 ∣ Nat.fib (n * k)

def modular_prime_condition_5 : Prop := fib_mul_mod_sq_1 → prime_residue_bound_9

def prime_residue_hypothesis_6 : Prop :=
  prime_residue_condition_51 → prime_residue_bound_9 →
    ∀ p n : ℕ, p ≠ 2 → p ≠ 5 → prime_residue_condition_16 p n → ¬ p ^ 2 ∣ Nat.fib (prime_cutoff p)

def prime_congruence_condition_4 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    ((Nat.fib n / prime_bound_1 (Nat.fib n) : ℕ) : ℝ) ≤ C * (Nat.fib n : ℝ) ^ ε

def modular_prime_condition_4 : Prop :=
  prime_polynomial_condition_1 → (∀ ε : ℝ, 0 < ε → ∃ K, uniform_prime_polynomial_inequality ε K) → prime_congruence_condition_4

def fib_simple_prime_part_product_bound : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∀ p : ℕ, ¬ prime_residue_condition_16 p n) →
    prime_bound_1 (Nat.fib n) ≤ ∏ l ∈ n.primeFactors, Nat.fib (n / l)

def reciprocal_prime_tail_bound : Prop :=
  ∀ N : ℕ,
    ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (7 / 8 : ℝ) ≤ ∑ l ∈ n.primeFactors, (1 / l : ℝ)}.ncard : ℝ) ≤
      16 / 21 * N

def prime_residue_condition : Prop :=
  ∀ n : ℕ, 1 ≤ n → ((1 + Real.sqrt 5) / 2) ^ n ≤ 3 * (Nat.fib n : ℝ) ∧
    (Nat.fib n : ℝ) ≤ ((1 + Real.sqrt 5) / 2) ^ n

def prime_congruence_bound_2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    c * N ≤ ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ prime_residue_condition_16 p n}.ncard : ℝ)

def modular_prime_property_1 : Prop :=
  prime_congruence_condition_4 → fib_simple_prime_part_product_bound → reciprocal_prime_tail_bound → prime_residue_condition →
    prime_congruence_bound_2

def modular_prime_criterion_1 : Prop :=
  prime_congruence_bound_2 →
    (∀ p n : ℕ, p ≠ 2 → p ≠ 5 → prime_residue_condition_16 p n → ¬ p ^ 2 ∣ Nat.fib (prime_cutoff p)) →
      prime_residue_condition → prime_residue_condition_105

end w_arith.FiniteIndexFilters
