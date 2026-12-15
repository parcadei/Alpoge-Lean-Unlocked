module
public import P.IntegerPrimeIndex_M48776

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

def polynomial_prime_density_condition_2 : Prop := ∀ m : ℕ, naturalRadical_1 m = UniqueFactorizationMonoid.radical m

def prime_polynomial_condition_2 : Prop :=
  (∀ m n : ℕ, naturalRadical_1 (m * n) ≤ naturalRadical_1 m * naturalRadical_1 n) ∧ (∀ m k : ℕ, 0 < k → naturalRadical_1 (m ^ k) = naturalRadical_1 m) ∧
    (∀ m : ℕ, 0 < m → naturalRadical_1 m ≤ m) ∧ (∀ m n : ℕ, m ∣ n → n ≠ 0 → naturalRadical_1 m ≤ naturalRadical_1 n)

def prime_polynomial_condition_1 : Prop := ∀ k n : ℕ, compatible_with_subfield k n → naturalRadical_1 n ^ k ≤ n

def radical_le_four_pow_condition : Prop :=
  ∀ m y : ℕ, m ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ m → p ≤ y) → naturalRadical_1 m ≤ 4 ^ y

def prime_sieve_condition : Prop := ∀ ε K K' : ℝ, K ≤ K' → NaturalInequalityAt_1 ε K → NaturalInequalityAt_1 ε K'

def prime_density_bound : Prop :=
  ∀ p q r : ℕ, 0 < p → 0 < q → 0 < r → (1 : ℚ) / p + 1 / q + 1 / r < 1 →
    (1 : ℚ) / p + 1 / q + 1 / r ≤ 41 / 42

def prime_polynomial_estimate_condition_1 : Prop :=
  ∀ P : Polynomial ℤ, 2 ≤ P.natDegree → ∃ R : Polynomial ℤ, R.natDegree ≤ P.natDegree - 2 ∧
    ∀ x : ℤ, (P.natDegree : ℤ) ^ P.natDegree * P.leadingCoeff ^ (P.natDegree - 1) * P.eval x =
      (P.natDegree * P.leadingCoeff * x + P.coeff (P.natDegree - 1)) ^ P.natDegree +
        R.eval (P.natDegree * P.leadingCoeff * x + P.coeff (P.natDegree - 1))

def prime_polynomial_estimate_condition : Prop :=
  ∀ (c z : ℤ) (d n : ℕ), 2 ≤ d → c ≠ 0 → c * (Nat.factorial n : ℤ) = z ^ d → n < 2 * c.natAbs

def uniform_prime_estimate_1 : Prop :=
  ∀ n : ℕ, (2 * (Nat.fib (n + 1) : ℤ) - Nat.fib n) ^ 2 = 5 * (Nat.fib n : ℤ) ^ 2 + 4 * (-1) ^ n

def prime_error_bound_2 : Prop :=
  ∀ a n p : ℕ, 2 ≤ a → p.Prime → p ∣ a ^ n - 1 → ¬ p ^ 2 ∣ a ^ n - 1 →
    ¬ p ∣ a ∧ a ^ (p - 1) % p ^ 2 ≠ 1

def polynomial_prime_density_condition_1 : Prop :=
  ∀ h : ℝ, 0 < h → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ h

def prime_bound_1 (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors.filter (fun p => m.factorization p = 1), p

def prime_growth_condition_1 (ε K : ℝ) : Prop :=
  ∀ a b c : ℤ, a + b + c = 0 → a ≠ 0 → b ≠ 0 → c ≠ 0 →
    ((max |a| (max |b| |c|) : ℤ) : ℝ) ≤ K * (Int.gcd a b : ℝ) *
      (integer_prime_index (a / (Int.gcd a b : ℤ) * (b / (Int.gcd a b : ℤ)) * (c / (Int.gcd a b : ℤ))) : ℝ) ^
        (1 + ε)

def polynomial_abc_condition (ε K : ℝ) : Prop :=
  ∀ (A B x y : ℤ) (m n : ℕ), A ≠ 0 → B ≠ 0 → x ≠ 0 → y ≠ 0 → 1 ≤ m → 1 ≤ n →
    A * x ^ m - B * y ^ n ≠ 0 →
    (max |(A : ℝ) * (x : ℝ) ^ m| |(B : ℝ) * (y : ℝ) ^ n|) ^ (1 - (1 + ε) * ((1 : ℝ) / m + 1 / n)) ≤
      K * ((integer_prime_index (A * B) : ℝ) * |((A * x ^ m - B * y ^ n : ℤ) : ℝ)|) ^ (1 + ε)

def polynomial_estimate_condition (ε K : ℝ) : Prop :=
  ∀ (A B C u v w : ℤ) (p q r : ℕ), 1 ≤ p → 1 ≤ q → 1 ≤ r → A * B * C * u * v * w ≠ 0 →
    Int.gcd (Int.gcd u v) w = 1 → compatible_with_subfield p u.natAbs → compatible_with_subfield q v.natAbs → compatible_with_subfield r w.natAbs →
    A * u + B * v = C * w →
    (max |(A : ℝ) * u| (max |(B : ℝ) * v| |(C : ℝ) * w|)) ^
        (1 - (1 + ε) * ((1 : ℝ) / p + 1 / q + 1 / r)) ≤ K * |(A : ℝ) * B * C| ^ (2 + ε)

def equal_radical_triples_bound (K : ℝ) : Prop :=
  ∀ x y : ℕ, 0 < x → x < y → (∀ i ≤ 2, naturalRadical_1 (x + i) = naturalRadical_1 (y + i)) → (y : ℝ) ≤ K ^ 2

def prime_error_bound_1 (ε K : ℝ) : Prop :=
  ∀ n m : ℕ, Nat.factorial n + 1 = m ^ 2 → (m : ℝ) ≤ 2 * K * (4 : ℝ) ^ ((n : ℝ) * (1 + ε))

def prime_error_condition (ε K : ℝ) : Prop :=
  ∀ (z r c : ℤ) (d n : ℕ), 1 ≤ d → z ≠ 0 → r ≠ 0 → c ≠ 0 → z ^ d + r = c * (Nat.factorial n : ℤ) →
    |(z : ℝ)| ^ d ≤ K * (|(z : ℝ)| * |(r : ℝ)| * |(c : ℝ)| * (4 : ℝ) ^ n) ^ (1 + ε)

def prime_abc_condition (ε K : ℝ) : Prop :=
  ∀ a n : ℕ, 2 ≤ a → 1 ≤ n →
    (((a ^ n - 1) / prime_bound_1 (a ^ n - 1) : ℕ) : ℝ) ≤ (K * (a : ℝ) ^ 2) ^ 2 * (a : ℝ) ^ (2 * ε * n)

def prime_polynomial_condition_at (a : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    c * N ≤ ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ ¬ p ^ 2 ∣ a ^ n - 1 ∧
      orderOf (a : ZMod p) = n}.ncard : ℝ)

def prime_density_upper_bound (K : ℝ) : Prop :=
  ∀ n : ℕ, is_positive_squarefull n → is_positive_squarefull (n + 1) → is_positive_squarefull (n + 2) → ((n + 1 : ℕ) : ℝ) ≤ K ^ 4

def uniform_abc_condition (ε K : ℝ) : Prop :=
  ∀ (a : ℕ) (b : ℤ) (n : ℕ), 2 ≤ a → b ≠ 0 → (a : ℤ) ^ n + b ≠ 0 →
    (a : ℝ) ^ n ≤ K * |(b : ℝ)| * ((a : ℝ) * |(b : ℝ)| * integer_prime_index ((a : ℤ) ^ n + b)) ^ (1 + ε)

def prime_polynomial_inequality_1 (ε K : ℝ) : Prop :=
  ∀ (b : ℤ) (n : ℕ), b ≠ 0 → (Nat.factorial n : ℤ) + b ≠ 0 →
    (Nat.factorial n : ℝ) ≤
      K * |(b : ℝ)| * ((4 : ℝ) ^ n * |(b : ℝ)| * integer_prime_index ((Nat.factorial n : ℤ) + b)) ^ (1 + ε)

def uniform_prime_polynomial_inequality (ε K : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (Nat.fib n : ℝ) ^ 2 ≤ 4 * K * (30 * (Nat.fib n : ℝ) * naturalRadical_1 (Nat.fib n)) ^ (1 + ε)

def prime_density_lower_bound (K : ℝ) : Prop :=
  ∀ x y n q : ℕ, 2 ≤ x → 2 ≤ y → 3 ≤ n → 2 ≤ q → ∑ i ∈ Finset.range n, x ^ i = y ^ q →
    (x : ℝ) ^ n ≤ (4 * K) ^ 17

def prime_value_inequality (ε K : ℝ) : Prop :=
  ∀ (a b k : ℕ) (q : ℤ), 2 ≤ b → b < a → a.Coprime b → 1 ≤ k →
    (a : ℝ) ^ (-((k : ℝ) * ε)) / (K * (2 * (a : ℝ) * b) ^ (1 + ε)) ≤
      |((a : ℝ) / b) ^ k - q| ^ (1 + ε)

def prime_density_error_bound (ε K : ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → naturalRadical_1 a = naturalRadical_1 (a + b) → ((a + b : ℕ) : ℝ) ≤ K * (b : ℝ) ^ (2 + ε)

def coprime_sum_bound_of_prime_divisor_bound (ε K : ℝ) : Prop :=
  ∀ a b y : ℕ, 0 < a → 0 < b → a.Coprime b → (∀ p : ℕ, p.Prime → p ∣ a * b * (a + b) → p ≤ y) →
    ((a + b : ℕ) : ℝ) ≤ K * (4 : ℝ) ^ ((y : ℝ) * (1 + ε))

def prime_polynomial_power_bound (ε K : ℝ) : Prop :=
  ∀ v w t p : ℕ, 0 < v → 0 < w → v.Coprime w → p.Prime → p ^ t ∣ w →
    ((v + w : ℕ) : ℝ) ≤ K * ((naturalRadical_1 (v * (v + w)) : ℝ) * p * ((w : ℝ) / (p : ℝ) ^ t)) ^ (1 + ε)

def prime_growth_of_positive_epsilon_inequality : Prop :=
  prime_polynomial_condition_2 → ∀ ε K : ℝ, 0 < ε → NaturalInequalityAt_1 ε K → prime_growth_condition_1 ε K

def polynomial_abc_of_prime_growth : Prop :=
  prime_polynomial_condition_2 → ∀ ε K : ℝ, 0 < ε → prime_growth_condition_1 ε K → polynomial_abc_condition ε K

def prime_asymptotic_condition : Prop :=
  prime_polynomial_condition_2 → prime_polynomial_condition_1 → ∀ ε K : ℝ, 0 < ε → prime_growth_condition_1 ε K → polynomial_estimate_condition ε K

def prime_divisor_condition : Prop := prime_polynomial_condition_2 → ∀ K : ℝ, NaturalInequalityAt_1 (1 / 2) K → equal_radical_triples_bound K

def prime_power_condition_3 : Prop :=
  prime_polynomial_condition_2 → radical_le_four_pow_condition → ∀ ε K : ℝ, 0 < ε → NaturalInequalityAt_1 ε K → prime_error_bound_1 ε K

def prime_count_uniformity : Prop :=
  prime_polynomial_condition_2 → radical_le_four_pow_condition → ∀ ε K : ℝ, 0 < ε → prime_growth_condition_1 ε K →
    prime_error_condition ε K

def prime_polynomial_sieve_condition : Prop :=
  prime_polynomial_condition_2 → prime_polynomial_condition_1 → ∀ ε K : ℝ, 0 < ε → 1 ≤ K → NaturalInequalityAt_1 ε K → prime_abc_condition ε K

def prime_factor_bound_1 : Prop :=
  prime_polynomial_condition_2 → prime_polynomial_condition_1 → ∀ K : ℝ, NaturalInequalityAt_1 (1 / 6) K → prime_density_upper_bound K

def prime_sieve_condition_1 : Prop :=
  prime_polynomial_condition_2 → ∀ ε K : ℝ, 0 < ε → prime_growth_condition_1 ε K → uniform_abc_condition ε K

def prime_support_condition_4 : Prop :=
  prime_polynomial_condition_2 → radical_le_four_pow_condition → ∀ ε K : ℝ, 0 < ε → prime_growth_condition_1 ε K → prime_polynomial_inequality_1 ε K

def polynomial_density_condition : Prop :=
  prime_polynomial_condition_2 → uniform_prime_estimate_1 → ∀ ε K : ℝ, 0 < ε → prime_growth_condition_1 ε K → uniform_prime_polynomial_inequality ε K

def prime_density_bound_1 : Prop :=
  prime_polynomial_condition_2 → ∀ K : ℝ, NaturalInequalityAt_1 (1 / 17) K → prime_density_lower_bound K

def prime_value_inequality_of_growth : Prop :=
  prime_polynomial_condition_2 → ∀ ε K : ℝ, 0 < ε → 1 ≤ K → prime_growth_condition_1 ε K → prime_value_inequality ε K

def prime_count_estimate_1 : Prop :=
  prime_polynomial_condition_2 → ∀ ε K : ℝ, 0 < ε → NaturalInequalityAt_1 ε K → prime_density_error_bound ε K

def prime_interval_condition : Prop :=
  radical_le_four_pow_condition → ∀ ε K : ℝ, 0 < ε → NaturalInequalityAt_1 ε K → coprime_sum_bound_of_prime_divisor_bound ε K

def prime_value_growth_condition : Prop :=
  prime_polynomial_condition_2 → ∀ ε K : ℝ, 0 < ε → NaturalInequalityAt_1 ε K → prime_polynomial_power_bound ε K

def prime_residue_condition_27 : Prop := polynomial_prime_density_condition_2 → smooth_hypersurface_iff_radical_bound

def polynomial_prime_count_condition : Prop := (∀ ε : ℝ, 0 < ε → ∃ K, polynomial_abc_condition ε K) → polynomial_prime_hypothesis

def prime_polynomial_radical_condition : Prop := (∃ K, polynomial_abc_condition (1 / 11) K) → prime_polynomial_criterion_10

def prime_congruence_bound_1 : Prop := (∀ ε : ℝ, 0 < ε → ∃ K, polynomial_abc_condition ε K) → prime_polynomial_bound_5

def uniform_prime_density_condition : Prop := prime_density_bound → (∃ K, polynomial_estimate_condition (1 / 83) K) → finite_primitive_power_triples

def prime_modulus_condition_5 : Prop := finite_primitive_power_triples → prime_polynomial_estimate_14

def pri_106 : Prop := (∃ K, polynomial_estimate_condition (1 / 6) K) → prime_polynomial_property_5

def prime_count_estimate : Prop := (∃ K, equal_radical_triples_bound K) → polynomial_primality_condition

def prime_multiplicity_condition : Prop := (∃ ε K : ℝ, prime_error_bound_1 ε K) → polynomial_primality_criterion

def prime_square_condition : Prop :=
  prime_polynomial_estimate_condition_1 → prime_polynomial_estimate_condition → (∀ ε : ℝ, 0 < ε → ∃ K, prime_error_condition ε K) →
    finite_polynomial_factorial_solutions

def prime_sieve_bound : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ K, prime_abc_condition ε K) → ∀ a : ℕ, 2 ≤ a → prime_polynomial_condition_at a

def polynomial_value_condition_3 : Prop :=
  prime_error_bound_2 → (∀ a : ℕ, 2 ≤ a → prime_polynomial_condition_at a) → polynomial_primality_bound

def polynomial_factor_bound_1 : Prop := (∃ K, prime_density_upper_bound K) → polynomial_prime_conjecture

def polynomial_prime_count_condition_2 : Prop := (∀ ε : ℝ, 0 < ε → ∃ K, uniform_abc_condition ε K) → section_product_condition

def polynomial_prime_support : Prop := prime_polynomial_condition_1 → section_product_condition → polynomial_prime_statement

def polynomial_prime_density : Prop :=
  prime_polynomial_condition_1 → (∃ K, prime_polynomial_inequality_1 (1 / 4) K) → polynomial_prime_constraint

def prime_condition_of_uniform_inequality : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ K, uniform_prime_polynomial_inequality ε K) → prime_polynomial_condition_4

def prime_polynomial_count_condition_1 : Prop := prime_polynomial_condition_1 → prime_polynomial_condition_4 → prime_polynomial_assumption

def polynomial_prime_multiplicity : Prop := prime_polynomial_condition_1 → prime_polynomial_condition_4 → polynomial_prime_requirement

def polynomial_radical_bound : Prop := (∃ K, prime_density_lower_bound K) → polynomial_prime_postulate

def prime_polynomial_growth_condition_1 : Prop := (∃ K, 0 < K ∧ prime_value_inequality (1 / 4) K) → eventually_three_halves_pow_far_from_integers

def polynomial_sieve_estimate : Prop := eventually_three_halves_pow_far_from_integers → polynomial_prime_principle_1

def uniform_prime_estimate_2 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ K, prime_density_error_bound ε K) → polynomial_prime_assertion

def effective_prime_bound : Prop := (∃ ε K : ℝ, 0 < ε ∧ coprime_sum_bound_of_prime_divisor_bound ε K) → polynomial_prime_relation

def prime_polynomial_count_condition : Prop := polynomial_prime_density_condition_1 → section_product_condition → polynomial_prime_test

end Corollaries_1
