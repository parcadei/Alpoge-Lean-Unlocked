module
public import P.PolynomialComplexity_M34241

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial

def polynomial_count_error_bound : Prop :=
  ∀ (f : ℤ[X]) (n X : ℕ), 1 ≤ n →
    |(polynomial_count_bound_2 f n X : ℝ) - X * polynomial_complexity f n / n| ≤ polynomial_complexity f n

def root_count_multiplicative : Prop :=
  ∀ (f : ℤ[X]) (a b : ℕ), a.Coprime b → polynomial_complexity f (a * b) = polynomial_complexity f a * polynomial_complexity f b

def polynomial_factor_mod_prime : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    ∃ (u w : ℤ[X]) (D : ℤ), D ≠ 0 ∧ u * f + w * derivative f = C D

def root_count_mod_prime_le_nat_degree : Prop :=
  ∀ (f : ℤ[X]) (p : ℕ), p.Prime → ¬ (p : ℤ) ∣ f.leadingCoeff → polynomial_complexity f p ≤ f.natDegree

def polynomial_root_mod_prime : Prop :=
  ∀ (f u w : ℤ[X]) (D : ℤ), u * f + w * derivative f = C D → ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ D →
    ∀ j : ℕ, 1 ≤ j → polynomial_complexity f (p ^ j) ≤ polynomial_complexity f p

def prime_polynomial_condition_5 : Prop :=
  ∀ (f : ℤ[X]) (k : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 1 ≤ k →
    ∃ C : ℕ, ∀ d : ℕ, Squarefree d → polynomial_complexity f (d ^ k) ≤ C * f.natDegree ^ d.primeFactors.card

def prime_factor_weight_bound : Prop :=
  ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (r : ℝ) ^ n.primeFactors.card ≤ C * (n : ℝ) ^ ε

open scoped Classical in
def moebius_power_divisor_sieve_identity : Prop :=
  ∀ (k : ℕ) (n : ℤ) (B : ℕ), 1 ≤ k → n ≠ 0 → n.natAbs ≤ B →
    ∑ d ∈ Finset.Icc 1 B with ((d : ℕ) : ℤ) ^ k ∣ n, ArithmeticFunction.moebius d = if prime_power_condition_2 k n then 1 else 0

open scoped Classical in
def prime_divisor_sieve_condition : Prop :=
  ∀ (k : ℕ) (n : ℤ) (B : ℕ), 1 ≤ k → n ≠ 0 →
    {d ∈ Finset.Icc 1 B | Squarefree d ∧ ((d : ℕ) : ℤ) ^ k ∣ n}.card ≤ 2 ^ n.natAbs.primeFactors.card

def smooth_number_divisor_in_interval : Prop :=
  ∀ d Y Z : ℕ, 1 ≤ Y → Y < d → (∀ p ∈ d.primeFactors, p ≤ Z) → ∃ e, e ∣ d ∧ Y < e ∧ e ≤ Y * Z

def polynomial_prime_divisor_condition_1 : Prop :=
  ∀ s : ℝ, 1 < s → ∃ C : ℝ, ∀ Y Z : ℕ, 1 ≤ Y → ∑ d ∈ Finset.Ioc Y Z, (d : ℝ) ^ (-s) ≤ C * (Y : ℝ) ^ (1 - s)

def polynomial_prime_value_condition : Prop :=
  ∀ (f : ℤ[X]) (k : ℕ) (C ε : ℝ), 2 ≤ k → 0 < ε → ε < 1 →
    (∀ d : ℕ, Squarefree d → (polynomial_complexity f (d ^ k) : ℝ) ≤ C * (d : ℝ) ^ ε) →
      ∃ C' : ℝ, ∀ Y : ℕ, 1 ≤ Y →
        |integer_polynomial_weight f k - ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * polynomial_complexity f (d ^ k) / (d : ℝ) ^ k| ≤
          C' * (Y : ℝ) ^ (1 + ε - k)

open scoped Classical in
def truncated_power_free_sieve_error_bound : Prop :=
  ∀ (f : ℤ[X]) (k Y X : ℕ), 1 ≤ k → f ≠ 0 →
    |(polynomial_solution_count f k X : ℝ) - ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * polynomial_count_bound_2 f (d ^ k) X| ≤
      Y * f.natDegree + ∑ m ∈ Finset.Icc 1 X with
        (f.eval ((m : ℕ) : ℤ) ≠ 0 ∧ ∃ d : ℕ, Y < d ∧ Squarefree d ∧ (d : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ)),
        (2 : ℝ) ^ (f.eval ((m : ℕ) : ℤ)).natAbs.primeFactors.card

open scoped Classical in
def polynomial_coprime_to_prime : Prop :=
  ∀ (f : ℤ[X]) (k Y X : ℕ), 2 ≤ k → 1 ≤ Y →
    {m ∈ Finset.Icc 1 X | f.eval ((m : ℕ) : ℤ) ≠ 0 ∧
        ∃ d : ℕ, Y < d ∧ Squarefree d ∧ (d : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ)}.card ≤
      projective_height f X + ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X) with Squarefree e, polynomial_count_bound_2 f (e ^ 2) X

def moebius_sieve_error : Prop :=
  ∀ (f : ℤ[X]) (k Y X : ℕ), 1 ≤ k →
    |∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * polynomial_count_bound_2 f (d ^ k) X -
        X * ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * polynomial_complexity f (d ^ k) / (d : ℝ) ^ k| ≤
      ∑ d ∈ Finset.Icc 1 Y with Squarefree d, (polynomial_complexity f (d ^ k) : ℝ)

def polynomial_sieve_condition : Prop :=
  ∀ (f : ℤ[X]) (k : ℕ) (η : ℝ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 2 ≤ k → 0 < η → η ≤ 1 / 8 →
    (∃ C : ℝ, ∀ X : ℕ, (projective_height f X : ℝ) ≤ C * (X : ℝ) ^ (1 - η)) →
      ∃ C : ℝ, ∀ X : ℕ, |(polynomial_solution_count f k X : ℝ) - integer_polynomial_weight f k * X| ≤ C * (X : ℝ) ^ (1 - η / 2)

open scoped Classical in
def sieve_count_bound : Prop :=
  ∀ (P : ℕ → Prop) (η : ℝ) (l₀ M : ℕ), 0 < η → η ≤ 1 / 2 →
    (∀ m s t : ℕ, M ≤ m → l₀ < s → s + l₀ < t → (t : ℝ) ≤ (m : ℝ) ^ η → ¬ (P m ∧ P (m + s) ∧ P (m + t))) →
      ∃ C : ℝ, ∀ X : ℕ, ({m ∈ Finset.Icc 1 X | P m}.card : ℝ) ≤ C * (X : ℝ) ^ (1 - η)

end w_arith.FinitePolynomialEstimates
