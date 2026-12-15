module
public import P.EtaleSolution_M71087

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

def integer_prime_index (n : ℤ) : ℕ := naturalRadical_1 n.natAbs

def is_positive_squarefull (n : ℕ) : Prop := 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n

def compatible_with_subfield (k n : ℕ) : Prop := 0 < n ∧ ∀ l : ℕ, l.Prime → l ∣ n → l ^ k ∣ n

def prime_polynomial_condition_9 (n : ℕ) : Prop := ∃ x m : ℕ, 2 ≤ m ∧ n = x ^ m

def smooth_hypersurface_iff_radical_bound : Prop := SmoothHypersurfaceEstimates ↔ Ari_102.radical_bound_condition

def polynomial_prime_hypothesis : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 →
    c * |(x : ℝ)| ^ ((1 : ℝ) / 2 - δ) ≤ |((x ^ 3 - y ^ 2 : ℤ) : ℝ)|

def prime_polynomial_criterion_10 : Prop :=
  ∀ A B k : ℤ, A ≠ 0 → B ≠ 0 → k ≠ 0 →
    {s : ℕ × ℕ × ℕ × ℕ | 2 ≤ s.1 ∧ 2 ≤ s.2.1 ∧ 2 ≤ s.2.2.1 ∧ 2 ≤ s.2.2.2 ∧
      (s.2.2.1, s.2.2.2) ≠ (2, 2) ∧ A * (s.1 : ℤ) ^ s.2.2.1 - B * (s.2.1 : ℤ) ^ s.2.2.2 = k}.Finite

def prime_polynomial_bound_5 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ u v : ℕ, 0 < u → u < v → prime_polynomial_condition_9 u → prime_polynomial_condition_9 v →
    c * (v : ℝ) ^ ((1 : ℝ) / 6 - δ) ≤ (v : ℝ) - u

def finite_primitive_power_triples : Prop :=
  ∀ A B C : ℤ, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    {t : ℤ × ℤ × ℤ | ∃ (x y z : ℤ) (p q r : ℕ), 0 < p ∧ 0 < q ∧ 0 < r ∧
      (1 : ℚ) / p + 1 / q + 1 / r < 1 ∧ x * y * z ≠ 0 ∧ Int.gcd (Int.gcd x y) z = 1 ∧
      A * x ^ p + B * y ^ q = C * z ^ r ∧ t = (x ^ p, y ^ q, z ^ r)}.Finite

def prime_polynomial_estimate_14 : Prop :=
  {t : ℕ × ℕ × ℕ | ∃ x y z p q r : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧
    Nat.gcd (Nat.gcd x y) z = 1 ∧ x ^ p + y ^ q = z ^ r ∧ t = (x ^ p, y ^ q, z ^ r)}.Finite

def prime_polynomial_property_5 : Prop :=
  ∀ A B C : ℤ, A ≠ 0 → B ≠ 0 → C ≠ 0 → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x y z : ℤ,
    x * y * z ≠ 0 → Int.gcd (Int.gcd x y) z = 1 → A * x ^ n + B * y ^ n = C * z ^ n →
      |x * y * z| = 1

def polynomial_primality_condition : Prop :=
  ∃ k : ℕ, ∀ x y : ℕ, 0 < x → 0 < y → (∀ i ≤ k, naturalRadical_1 (x + i) = naturalRadical_1 (y + i)) → x = y

def finite_polynomial_factorial_solutions : Prop :=
  ∀ P : Polynomial ℤ, 2 ≤ P.natDegree →
    {s : ℤ × ℕ | P.eval s.1 = (Nat.factorial s.2 : ℤ)}.Finite

def polynomial_primality_criterion : Prop := {s : ℕ × ℕ | Nat.factorial s.1 + 1 = s.2 ^ 2}.Finite

def polynomial_primality_bound : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    c * Real.log X ≤ (((Finset.range (X + 1)).filter
      (fun p => p.Prime ∧ ¬ p ∣ a ∧ a ^ (p - 1) % p ^ 2 ≠ 1)).card : ℝ)

def polynomial_prime_conjecture : Prop := {n : ℕ | is_positive_squarefull n ∧ is_positive_squarefull (n + 1) ∧ is_positive_squarefull (n + 2)}.Finite

def section_product_condition : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
    (a : ℤ) ^ n + b ≠ 0 → c * (a : ℝ) ^ ((n : ℝ) * (1 - δ)) ≤ integer_prime_index ((a : ℤ) ^ n + b)

def polynomial_prime_statement : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → {n : ℕ | is_positive_squarefull ((a : ℤ) ^ n + b).natAbs}.Finite

def polynomial_prime_constraint : Prop :=
  ∀ b : ℤ, b ≠ 0 → {n : ℕ | is_positive_squarefull ((Nat.factorial n : ℤ) + b).natAbs}.Finite

def prime_polynomial_condition_4 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (Nat.fib n : ℝ) ^ (1 - δ) ≤ naturalRadical_1 (Nat.fib n)

def prime_polynomial_assumption : Prop := {n : ℕ | is_positive_squarefull (Nat.fib n)}.Finite

def polynomial_prime_requirement : Prop :=
  {p : ℕ | p.Prime ∧ ∃ n : ℕ, p ∣ Nat.fib n ∧ ¬ p ^ 2 ∣ Nat.fib n}.Infinite

def polynomial_prime_postulate : Prop :=
  {s : ℕ × ℕ × ℕ × ℕ | 2 ≤ s.1 ∧ 2 ≤ s.2.1 ∧ 3 ≤ s.2.2.1 ∧ 2 ≤ s.2.2.2 ∧
    ∑ i ∈ Finset.range s.2.2.1, s.1 ^ i = s.2.1 ^ s.2.2.2}.Finite

def eventually_three_halves_pow_far_from_integers : Prop :=
  ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ q : ℤ, ((3 : ℝ) / 4) ^ k < |((3 : ℝ) / 2) ^ k - q|

def polynomial_prime_principle_1 : Prop :=
  ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k < 2 ^ k

def polynomial_prime_assertion : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ κ : ℝ, 0 < κ ∧ ∀ a b : ℕ, 0 < a → 0 < b → naturalRadical_1 a = naturalRadical_1 (a + b) →
    κ * ((a + b : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - δ) ≤ b

def polynomial_prime_relation : Prop :=
  ∃ C : ℝ, ∀ a b y : ℕ, 0 < a → 0 < b → a.Coprime b →
    (∀ p : ℕ, p.Prime → p ∣ a * b * (a + b) → p ≤ y) → ((a + b : ℕ) : ℝ) ≤ Real.exp (C * y)

def polynomial_prime_test : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ (n : ℝ) ^ (2 - δ) ≤ p

def polynomial_prime_law : Prop := SmoothHypersurfaceEstimates → polynomial_prime_hypothesis

def polynomial_prime_predicate : Prop := SmoothHypersurfaceEstimates → prime_polynomial_criterion_10

def polynomial_prime_specification : Prop := SmoothHypersurfaceEstimates → prime_polynomial_bound_5

def prime_polynomial_conjecture : Prop := SmoothHypersurfaceEstimates → finite_primitive_power_triples

def polynomial_prime_hypothesis_5 : Prop := SmoothHypersurfaceEstimates → prime_polynomial_estimate_14

def prime_polynomial_statement : Prop := SmoothHypersurfaceEstimates → prime_polynomial_property_5

def prime_polynomial_constraint : Prop := SmoothHypersurfaceEstimates → polynomial_primality_condition

def prime_polynomial_requirement : Prop := SmoothHypersurfaceEstimates → finite_polynomial_factorial_solutions

def prime_polynomial_postulate : Prop := SmoothHypersurfaceEstimates → polynomial_primality_criterion

def prime_polynomial_principle : Prop := SmoothHypersurfaceEstimates → polynomial_primality_bound

def prime_polynomial_assertion : Prop := SmoothHypersurfaceEstimates → polynomial_prime_conjecture

def prime_polynomial_relation : Prop := SmoothHypersurfaceEstimates → section_product_condition

def polynomial_prime_bound_1 : Prop := SmoothHypersurfaceEstimates → polynomial_prime_statement

def polynomial_prime_estimate : Prop := SmoothHypersurfaceEstimates → polynomial_prime_constraint

def prime_polynomial_test : Prop := SmoothHypersurfaceEstimates → prime_polynomial_condition_4

def polynomial_prime_relation_1 : Prop := SmoothHypersurfaceEstimates → prime_polynomial_assumption

def polynomial_prime_property_1 : Prop := SmoothHypersurfaceEstimates → polynomial_prime_requirement

def prime_polynomial_law : Prop := SmoothHypersurfaceEstimates → polynomial_prime_postulate

def prime_polynomial_predicate : Prop := SmoothHypersurfaceEstimates → eventually_three_halves_pow_far_from_integers

def polynomial_prime_conclusion_1 : Prop := SmoothHypersurfaceEstimates → polynomial_prime_principle_1

def prime_polynomial_specification : Prop := SmoothHypersurfaceEstimates → polynomial_prime_assertion

def polynomial_prime_estimate_7 : Prop := SmoothHypersurfaceEstimates → polynomial_prime_relation

def polynomial_prime_bound_6 : Prop := SmoothHypersurfaceEstimates → polynomial_prime_test

end Corollaries_1
