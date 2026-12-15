module
public import P.NumberFieldPolynomialBound_M22064

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3

def finite_prime_condition_8 : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 →
    integer_pair_modulus A B * integer_pair_bound A B = (weierstrass_invariant A B).natAbs ∧
    ∀ p : ℕ, p.Prime → (integer_pair_bound A B).factorization p = local_prime_bound_1 p A B ∧
      local_prime_bound_1 p A B + local_prime_count p A B = modular_pair_count p A B ∧
      (integer_pair_modulus A B).factorization p = local_prime_count p A B ∧
      (5 ≤ p → (prime_pair_condition_2 p A B ↔ 1 ≤ local_prime_bound_1 p A B))

def factorization_product_bounds : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (A B : ℤ), |integer_pair_expression n A B| ≤ 1 ∧
    (1 ≤ n → 0 < counting_estimate f n A B ∧ counting_estimate f n A B ≤ n)

def prime_pair_bound : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, prime_family_bound_spec f → ∀ p : ℕ, p.Prime → ∀ e : ℕ,
    ∀ A B A' B' : ℤ, A ≡ A' [ZMOD (p : ℤ) ^ (6 * e)] → B ≡ B' [ZMOD (p : ℤ) ^ (6 * e)] →
      prime_power_residue p e A B = prime_power_residue p e A' B' ∧
      (prime_power_residue p e A B ≠ 0 → prime_power_weight f p e A B = prime_power_weight f p e A' B')

def factorization_products_congr_mod_sixth_power : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, prime_family_bound_spec f → ∀ n : ℕ,
    ∀ A B A' B' : ℤ, A ≡ A' [ZMOD (n : ℤ) ^ 6] → B ≡ B' [ZMOD (n : ℤ) ^ 6] →
      integer_pair_expression n A B = integer_pair_expression n A' B' ∧
      (integer_pair_expression n A B ≠ 0 → counting_estimate f n A B = counting_estimate f n A' B')

def prime_factor_bound_condition : Prop := prime_pair_bound → factorization_products_congr_mod_sixth_power

def prime_support_condition_6 : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 →
    (∀ n : ℕ, 1 ≤ n → integer_pair_expression n A B ≠ 0 → n ∣ 36 * (weierstrass_invariant A B).natAbs ^ 3) ∧
    ((36 * (weierstrass_invariant A B).natAbs ^ 3).divisors.filter fun n => integer_pair_expression n A B ≠ 0).card ≤
      9 * 3 ^ (integer_pair_modulus A B).primeFactors.card

def prime_factor_hypothesis : Prop := finite_prime_condition_8 → sum_divisors_eq_prod_prime_power_sums → prime_support_condition_6

def prime_weight_condition_6 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ), weierstrass_invariant A B ≠ 0 → ∀ φ : ℝ → ℝ,
    ∑ n ∈ (36 * (weierstrass_invariant A B).natAbs ^ 3).divisors,
        (integer_pair_expression n A B : ℝ) * φ (counting_estimate f n A B) =
      prop_indicator (szpiro_pair_condition A B) *
        φ (((|weierstrass_invariant A B| : ℤ) : ℝ) / integer_pair_bound_1 f A B)

def prime_factor_estimate : Prop := finite_prime_condition_8 → sum_divisors_eq_prod_prime_power_sums → prime_weight_condition_6

def finite_prime_condition_40 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (X Y : ℝ), 1 ≤ Y → ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 →
    |prop_indicator (szpiro_pair_condition A B ∧ (integer_pair_bound_1 f A B : ℝ) ≤ X) -
        ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, normalized_count f X n A B| ≤
      prop_indicator (prime_counting_bound_1 f X Y A B) * (9 * 3 ^ (integer_pair_modulus A B).primeFactors.card)

def prime_pair_weight_condition : Prop :=
  prime_weight_condition_6 → prime_support_condition_6 → factorization_product_bounds → finite_prime_condition_40

def local_count_condition : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∃ (d : ℕ) (A' B' : ℤ), 1 ≤ d ∧ A = (d : ℤ) ^ 4 * A' ∧
    B = (d : ℤ) ^ 6 * B' ∧ szpiro_pair_condition A' B'

def prime_sum_condition_6 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (d : ℕ) (A' B' : ℤ), 1 ≤ d → szpiro_pair_condition A' B' →
    weierstrass_invariant A' B' ≠ 0 → ∀ n : ℕ, 1 ≤ n →
      integer_pair_expression n ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0 →
      n ∣ 36 * d * integer_pair_bound A' B' ^ 3 ∧
      counting_estimate f n ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≤ integer_pair_bound A' B'

def prime_product_hypothesis : Prop := finite_prime_condition_8 → prime_sum_condition_6

def szpiro_pair_rescaling_prime_factor_bound : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (X Y : ℝ), 1 ≤ X → 1 ≤ Y → ∀ A B : ℤ, prime_counting_bound_1 f X Y A B →
    ∃ (d : ℕ) (A' B' : ℤ), 1 ≤ d ∧ A = (d : ℤ) ^ 4 * A' ∧ B = (d : ℤ) ^ 6 * B' ∧
      szpiro_pair_condition A' B' ∧ weierstrass_invariant A' B' ≠ 0 ∧
      (d : ℝ) ^ 12 * integer_pair_modulus A' B' ≤ X ∧
      Y < 36 * (d : ℝ) * (integer_pair_bound A' B' : ℝ) ^ 3 ∧
      (integer_pair_modulus A B).primeFactors.card ≤
        (d * integer_pair_modulus A' B').primeFactors.card

def prime_product_estimate : Prop :=
  local_count_condition → prime_sum_condition_6 → finite_prime_condition_8 → szpiro_pair_rescaling_prime_factor_bound

def prime_bound_pair_condition (C₁ C₂ : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X T : ℝ, 1 ≤ X → 0 < T → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, szpiro_pair_condition q.1 q.2 ∧ weierstrass_invariant q.1 q.2 ≠ 0 ∧
      (integer_pair_modulus q.1 q.2 : ℝ) ≤ X ∧ T < integer_pair_bound q.1 q.2) →
    (S.card : ℝ) ≤ measure_partition_size n * X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) +
      2 * (C₁ n + C₂ n) * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * T ^ (-(1 : ℝ) / 12)

def prime_finset_condition_12 : Prop :=
  finite_prime_condition_8 → finite_computability_condition_1 → ∀ C₁ C₂ : ℕ → ℕ, uniform_finite_set_bound C₁ → dedekind_ideal_count_condition C₂ →
    prime_bound_pair_condition C₁ C₂

def joint_prime_bound (C₁ C₂ : ℕ → ℕ) : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (X Y : ℝ), 1 ≤ Y → Y ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, prime_counting_bound_1 f X Y q.1 q.2) →
    (S.card : ℝ) ≤
      iterated_prime_bound C₁ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36)

def prime_count_condition_1 : Prop :=
  szpiro_pair_rescaling_prime_factor_bound → ∀ C₁ C₂ : ℕ → ℕ, prime_bound_pair_condition C₁ C₂ → joint_prime_bound C₁ C₂

def uniform_prime_condition : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (X Y : ℝ), 1 ≤ X → 1 ≤ Y → ∀ A B : ℤ, prime_counting_bound_1 f X Y A B →
    (3 : ℝ) ^ (integer_pair_modulus A B).primeFactors.card ≤
      (two_parameter_polynomial_degree_bound n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1))

def prime_sum_condition : Prop := szpiro_pair_rescaling_prime_factor_bound → finite_computability_condition_2 → uniform_prime_condition

def prime_count_bound_2 (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, szpiro_pair_condition q.1 q.2 ∧ weierstrass_invariant q.1 q.2 ≠ 0 ∧
      (integer_pair_modulus q.1 q.2 : ℝ) ≤ X ∧ X ^ 2 < ((|q.1| ^ 3 : ℤ) : ℝ)) →
    (S.card : ℝ) ≤ (measure_partition_size n + C n) * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1))

def prime_residue_condition_86 : Prop := finite_computability_condition_1 → ∀ C : ℕ → ℕ, uniform_finite_set_bound C → prime_count_bound_2 C

def finite_prime_estimate_3 : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, prime_family_bound_spec f → ∀ (n : ℕ) (X : ℝ), 1 ≤ n → (n : ℝ) ≤ X →
    ∀ U : Finset (ℤ × ℤ),
      (∀ q ∈ U, weierstrass_invariant q.1 q.2 ≠ 0 ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2) →
      (∀ q : ℤ × ℤ, weierstrass_invariant q.1 q.2 ≠ 0 → ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 →
        ((|weierstrass_invariant q.1 q.2| : ℤ) : ℝ) ≤ n * X → q ∈ U) →
      |∑ q ∈ U, normalized_count f X n q.1 q.2 - sum_weights_at_one_and_neg_one * arithmetic_count_weight f n * X ^ ((5 : ℝ) / 6)| ≤
        48 * (n : ℝ) ^ 13 * X ^ ((2 : ℝ) / 3)

def prime_pair_count_condition : Prop := number_field_polynomial_bound_1 → factorization_products_congr_mod_sixth_power → factorization_product_bounds → finite_prime_estimate_3

def prime_count_bounds (C₁ C₂ : ℕ → ℕ) : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, prime_family_bound_spec f → ∀ (n : ℕ) (X Y : ℝ), 1 ≤ Y → Y ≤ X →
    ∀ S : Finset (ℤ × ℤ),
      (∀ q : ℤ × ℤ, q ∈ S ↔ q ∈ bounded_integer_pairs_1 f X ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2) →
      |(S.card : ℝ) -
          sum_weights_at_one_and_neg_one * (∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, arithmetic_count_weight f m) * X ^ ((5 : ℝ) / 6)| ≤
        48 * Y ^ 14 * X ^ ((2 : ℝ) / 3) + 9 * (two_parameter_polynomial_degree_bound n : ℝ) ^ 2 * iterated_prime_bound C₁ C₂ n *
          X ^ ((5 : ℝ) / 6 + 3 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36)

def prime_product_condition : Prop :=
  finite_prime_condition_40 → finite_prime_estimate_3 → integer_pair_region_finite → uniform_prime_condition →
    ∀ C₁ C₂ : ℕ → ℕ, joint_prime_bound C₁ C₂ → prime_count_bounds C₁ C₂

end Corollaries_1.ConductorCount_1
