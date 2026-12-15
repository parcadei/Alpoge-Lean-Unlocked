module
public import P.FiniteMeasureCondition_M74365
public import P.RationalFiberCardBound_M40494
public import P.Conductor_M72228

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3

noncomputable def lattice_pair_sum (m : ℕ) (φ : ℤ → ℤ → ℝ) : ℝ :=
  (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, φ a b) / (m : ℝ) ^ 2

def integer_pair_weight_condition (m : ℕ) (φ : ℤ → ℤ → ℝ) : Prop :=
  ∀ A B A' B' : ℤ, A ≡ A' [ZMOD m] → B ≡ B' [ZMOD m] → φ A B = φ A' B'

open Classical in
noncomputable def prop_indicator (P : Prop) : ℝ := if P then 1 else 0

def prime_pair_condition (p : ℕ) (A B : ℤ) : Prop := ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)

def modular_pair_count (p : ℕ) (A B : ℤ) : ℕ := padicValInt p (weierstrass_invariant A B)

def prime_family_bound_spec (f : ℕ → ℤ → ℤ → ℕ) : Prop :=
  ∀ p : ℕ, (p = 2 ∨ p = 3) → ∀ A B A' B' : ℤ, weierstrass_invariant A B ≠ 0 →
    A ≡ A' [ZMOD (p : ℤ) ^ (6 * (modular_pair_count p A B + 2))] →
    B ≡ B' [ZMOD (p : ℤ) ^ (6 * (modular_pair_count p A B + 2))] → f p A B = f p A' B'

theorem prime_finset_condition_zero : prime_family_bound_spec fun _ _ _ => 0 :=
  fun _ _ _ _ _ _ _ _ _ => rfl

def integer_pair_bound_1 (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) : ℕ :=
  2 ^ f 2 A B * 3 ^ f 3 A B * integer_pair_modulus A B

noncomputable def prime_local_weight (f : ℕ → ℤ → ℤ → ℕ) (p k : ℕ) : ℝ :=
  lattice_pair_sum (p ^ (6 * (k + 2))) fun A B =>
    prop_indicator (weierstrass_invariant A B ≠ 0 ∧ prime_pair_condition p A B ∧ modular_pair_count p A B = k) *
      ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6)

noncomputable def prime_weight_of_function (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ) : ℝ := ∑' k : ℕ, prime_local_weight f p k

noncomputable def prime_sum_weight (x : ℝ) : ℝ :=
  1 + x ^ 6 + x ^ 7 + x ^ 8 + x ^ 9 + 2 * x ^ 10 + 2 * x ^ 11 + 3 * x ^ 12 + 3 * x ^ 13 +
    3 * x ^ 14 + x ^ 15 + x ^ 16

noncomputable def prime_inverse_sixth_weight (p : ℕ) : ℝ :=
  (1 - 1 / (p : ℝ)) * prime_sum_weight ((p : ℝ) ^ (-(1 : ℝ) / 6))

noncomputable def local_polynomial_weight (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ) : ℝ :=
  if p < 5 then prime_weight_of_function f p else prime_inverse_sixth_weight p

noncomputable def sum_weights_at_one_and_neg_one : ℝ := real_weight_of_int 1 + real_weight_of_int (-1)

noncomputable def height_iteration_bound (f : ℕ → ℤ → ℤ → ℕ) : ℝ :=
  sum_weights_at_one_and_neg_one * ∏' p : Nat.Primes, local_polynomial_weight f p

noncomputable def local_exponent_euler_product_constant : ℝ := height_iteration_bound local_discriminant_exponent

def local_prime_count (p : ℕ) (A B : ℤ) : ℕ :=
  if p < 5 then 0 else if (p : ℤ) ∣ weierstrass_invariant A B then if (p : ℤ) ∣ A then 2 else 1 else 0

def local_prime_bound_1 (p : ℕ) (A B : ℤ) : ℕ := modular_pair_count p A B - local_prime_count p A B

def integer_pair_bound (A B : ℤ) : ℕ := (weierstrass_invariant A B).natAbs / integer_pair_modulus A B

def prime_pair_condition_2 (p : ℕ) (A B : ℤ) : Prop :=
  p < 5 ∨ ((p : ℤ) ^ 2 ∣ weierstrass_invariant A B ∧ ((p : ℤ) ∣ A → (p : ℤ) ^ 2 ∣ B))

open Classical in
noncomputable def prime_power_residue (p e : ℕ) (A B : ℤ) : ℤ :=
  if e = 0 then 1
  else if e = 1 then if prime_pair_condition_2 p A B then -1 else 0
  else if weierstrass_invariant A B ≠ 0 ∧ prime_pair_condition_2 p A B ∧ prime_pair_condition p A B ∧ local_prime_bound_1 p A B + 2 = e
    then 1 else 0

noncomputable def prime_power_weight (f : ℕ → ℤ → ℤ → ℕ) (p e : ℕ) (A B : ℤ) : ℝ :=
  if e < 2 then 1 else (p : ℝ) ^ (e - 2) / (p : ℝ) ^ (if p < 5 then f p A B else 0)

noncomputable def integer_pair_expression (n : ℕ) (A B : ℤ) : ℤ :=
  n.factorization.prod fun p e => prime_power_residue p e A B

noncomputable def counting_estimate (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (A B : ℤ) : ℝ :=
  n.factorization.prod fun p e => prime_power_weight f p e A B

noncomputable def arithmetic_count_weight (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) : ℝ :=
  lattice_pair_sum (n ^ 6) fun A B => (integer_pair_expression n A B : ℝ) * counting_estimate f n A B ^ ((5 : ℝ) / 6)

noncomputable def normalized_count (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) (n : ℕ) (A B : ℤ) : ℝ :=
  (integer_pair_expression n A B : ℝ) * prop_indicator (((|weierstrass_invariant A B| : ℤ) : ℝ) ≤ counting_estimate f n A B * X)

def prime_counting_bound_1 (f : ℕ → ℤ → ℤ → ℕ) (X Y : ℝ) (A B : ℤ) : Prop :=
  weierstrass_invariant A B ≠ 0 ∧ ∃ n : ℕ, Y < n ∧ integer_pair_expression n A B ≠ 0 ∧
    ((|weierstrass_invariant A B| : ℤ) : ℝ) ≤ counting_estimate f n A B * X

def prime_pair_condition_1 (p n : ℕ) (A B : ℤ) : Prop := ¬ (p : ℤ) ∣ A ∧ (p : ℤ) ^ n ∣ weierstrass_invariant A B

def prime_pow_dvd_pair (p i j : ℕ) (A B : ℤ) : Prop := (p : ℤ) ^ i ∣ A ∧ (p : ℤ) ^ j ∣ B

def prime_curve_condition (p n : ℕ) (A B : ℤ) : Prop :=
  (p : ℤ) ^ 2 ∣ A ∧ ¬ (p : ℤ) ^ 3 ∣ A ∧ (p : ℤ) ^ 3 ∣ B ∧ (p : ℤ) ^ (n + 6) ∣ weierstrass_invariant A B

noncomputable def local_indicator_difference (p : ℕ) (A B : ℤ) : ℕ → ℝ
  | 1 => prop_indicator (prime_pow_dvd_pair p 1 2 A B) - prop_indicator (prime_pow_dvd_pair p 2 2 A B)
  | 2 => prop_indicator (prime_pow_dvd_pair p 2 2 A B) - prop_indicator (prime_pow_dvd_pair p 2 3 A B)
  | 4 => prop_indicator (prime_pow_dvd_pair p 2 3 A B) - prop_indicator (prime_curve_condition p 1 A B) -
      prop_indicator (prime_pow_dvd_pair p 3 4 A B)
  | 6 => prop_indicator (prime_pow_dvd_pair p 3 4 A B) - prop_indicator (prime_pow_dvd_pair p 3 5 A B)
  | 7 => prop_indicator (prime_pow_dvd_pair p 3 5 A B) - prop_indicator (prime_pow_dvd_pair p 4 5 A B)
  | 8 => prop_indicator (prime_pow_dvd_pair p 4 5 A B) - prop_indicator (prime_pow_dvd_pair p 4 6 A B)
  | _ => 0

noncomputable def prime_weight_at_index (p k : ℕ) : ℝ :=
  if k = 0 then 0 else
    (1 - 1 / (p : ℝ)) ^ 2 / (p : ℝ) ^ (k + 1) +
    (if 5 ≤ k then (1 - 1 / (p : ℝ)) ^ 2 / (p : ℝ) ^ (k + 1) else 0) +
    (if k = 1 ∨ k = 2 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 2)
      else if k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 1) else 0)

def prime_threshold : ℕ := 6 ^ 17 * 3 ^ 240

def iterated_prime_bound (C₁ C₂ : ℕ → ℕ) (n : ℕ) : ℕ := 2 * measure_partition_size n + 8 * (C₁ n + C₂ n)

def combined_prime_bound (C₁ C₂ : ℕ → ℕ) (n : ℕ) : ℕ :=
  48 + 2 * prime_threshold + 9 * two_parameter_polynomial_degree_bound (3 * n + 2) ^ 2 * iterated_prime_bound C₁ C₂ (3 * n + 2) +
    measure_partition_size n + C₁ n

end Corollaries_1.ConductorCount_1
