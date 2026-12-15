module
public import P.IntegerInequalityOfNatural_M75014

@[expose] public section

namespace Corollaries_1.PrimeExponentialSum
open AbcStatement_1

def prime_degree_cutoff (d M : ℕ) : ℕ := 2 * ((d + 1) * M) ^ (d + 1)

def prime_bound_by_degree_and_size (K d M : ℕ) : ℕ :=
  prime_degree_cutoff d M + 3 * 256 ^ d + Nat.log 2 ((K ^ 2 * prime_degree_cutoff d M ^ 9) ^ d)

def prime_stage_bound (K j : ℕ) : ℕ :=
  13 + 6 * Nat.log 2 K + (8 * (6 * (j + 1)) ^ (2 ^ (6 * (j + 1)) + 1)) ^ (6 * (j + 1))

def degree_prime_bound_spec (d : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (P : Polynomial ℤ) (M : ℕ), P.natDegree = d → (∀ i, |P.coeff i| ≤ (M : ℤ)) →
    ∀ (x : ℤ) (n : ℕ), P.eval x = (n.factorial : ℤ) → n ≤ B M ∧ |x| ≤ (M : ℤ) + n.factorial

def prime_polynomial_constant_spec (c : ℕ) : Prop :=
  ∀ a X : ℕ, 2 ≤ a → Nat.log a X ≤ 5 * (((Finset.range (X + 1)).filter
    (fun p => p.Prime ∧ ¬ p ∣ a ∧ a ^ (p - 1) % p ^ 2 ≠ 1)).card + c)

def prime_polynomial_parameter (c : ℕ) : Prop :=
  ∀ y n : ℕ, c + 10 * y ≤ n → ∃ p : ℕ, p.Prime ∧ y < p ∧ p ∣ Nat.fib n ∧ ¬ p ^ 2 ∣ Nat.fib n

def prime_threshold_spec (N : ℕ → ℕ) : Prop :=
  ∀ a j n : ℕ, 2 ≤ a → N j ≤ n →
    ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ (n : ℝ) ^ (2 - 1 / ((j : ℝ) + 1)) ≤ p

def polynomial_prime_bound_condition_1 (K : ℕ → ℕ) : Prop :=
  (∀ e : ℕ, degree_prime_bound_spec (e + 2) (prime_bound_by_degree_and_size (K (2 * e + 3)) (e + 2))) ∧
    prime_polynomial_constant_spec (84 + 24 * Nat.log 2 (K 23)) ∧
    prime_polynomial_parameter (80 + 8 * Nat.log 2 (K 5)) ∧
    prime_threshold_spec (prime_stage_bound (K 1))

def polynomial_sieve_condition_1 : Prop :=
  ∀ n B T : ℕ, 1 ≤ T → n.factorial ≤ B * T ^ n → n ≤ 3 * T + Nat.log 2 B

def polynomial_prime_condition_6 : Prop :=
  ∀ (P : Polynomial ℤ) (e M : ℕ), P.natDegree = e + 2 → (∀ i, |P.coeff i| ≤ (M : ℤ)) → ∀ x : ℤ, x ≠ 0 →
    |((e + 2 : ℕ) : ℤ) ^ (e + 2) * P.coeff (e + 2) ^ (e + 1) * P.eval x -
        (((e + 2 : ℕ) : ℤ) * P.coeff (e + 2) * x + P.coeff (e + 1)) ^ (e + 2)| ≤
      (prime_degree_cutoff (e + 2) M : ℤ) * |x| ^ e

def prime_polynomial_estimate_9 : Prop :=
  ∀ (P : Polynomial ℤ) (M : ℕ), 1 ≤ P.natDegree → (∀ i, |P.coeff i| ≤ (M : ℤ)) → ∀ x : ℤ,
    |P.eval x| ≤ (P.natDegree + 1) * M * max 1 |x| ^ P.natDegree ∧ |x| ≤ M + |P.eval x|

def prime_polynomial_estimate_8 : Prop :=
  polynomial_sieve_condition_1 → polynomial_prime_condition_6 → prime_polynomial_estimate_9 → ∀ e K : ℕ,
    prime_error_condition (1 / (((2 * e + 3 : ℕ) : ℝ) + 1)) K →
      degree_prime_bound_spec (e + 2) (prime_bound_by_degree_and_size K (e + 2))

def prime_polynomial_factor_condition : Prop :=
  ∀ K : ℕ, prime_abc_condition (1 / (((23 : ℕ) : ℝ) + 1)) K → prime_polynomial_constant_spec (84 + 24 * Nat.log 2 K)

def uniform_prime_polynomial_condition : Prop :=
  ∀ K : ℕ, uniform_prime_polynomial_inequality (1 / (((5 : ℕ) : ℝ) + 1)) K → prime_polynomial_parameter (80 + 8 * Nat.log 2 K)

def polynomial_density_condition_1 : Prop :=
  ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → n.divisors.card ^ k ≤ k ^ (k * 2 ^ k) * n

def prime_polynomial_uniformity : Prop :=
  polynomial_density_condition_1 → ∀ K : ℕ, uniform_abc_condition (1 / (((1 : ℕ) : ℝ) + 1)) K →
    prime_threshold_spec (prime_stage_bound K)

theorem nat_bound_of_natural_inequalities (hG : polynomial_sieve_condition_1) (hD : polynomial_prime_condition_6) (hV : prime_polynomial_estimate_9)
    (hF : prime_polynomial_estimate_8) (hW : prime_polynomial_factor_condition) (h_loc_6384 : uniform_prime_polynomial_condition)
    (hτ : polynomial_density_condition_1) (hL : prime_polynomial_uniformity) {K : ℕ → ℕ}
    (hK : ∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) : polynomial_prime_bound_condition_1 K := by
  have hpos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hcf (n : ℕ) : prime_growth_condition_1 (1 / ((n : ℝ) + 1)) (K n) :=
    polynomial_prime_criterion prime_polynomial_condition_holds_4 _ _ (hpos n) (hK n)
  have bounded_field_representation_one (n : ℕ) : (1 : ℝ) ≤ K n := by
    rcases Nat.eq_zero_or_pos (K n) with h | h
    · have := hK n 1 1 2 one_pos one_pos (by simp) rfl
      rw [h] at this
      norm_num at this
    · exact_mod_cast h
  exact ⟨fun e => hF hG hD hV e _
      (prime_count_uniformity_holds prime_polynomial_condition_holds_4 prime_polynomial_hypothesis_holds _ _ (hpos _) (hcf _)),
    hW _ (prime_polynomial_radical_estimate_1 prime_polynomial_condition_holds_4 prime_polynomial_condition_holds_1 _ _ (hpos _) (bounded_field_representation_one _) (hK _)),
    h_loc_6384 _ (prime_power_estimate prime_polynomial_condition_holds_4 natural_bound_holds_1 _ _ (hpos _) (hcf _)),
    hL hτ _ (prime_polynomial_bound_holds prime_polynomial_condition_holds_4 _ _ (hpos _) (hcf _))⟩

end Corollaries_1.PrimeExponentialSum
