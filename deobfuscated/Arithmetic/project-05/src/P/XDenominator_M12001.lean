module
public import P.FinitePrimeConditionOfWeierstrass_M83014

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real Polynomial

def x_denominator {A B : ℤ} : weierstrass_model A B → ℕ
  | .zero => 0
  | .some x _ _ => x.den

def is_affine_s_integral {A B : ℤ} (S : Finset ℕ) : weierstrass_model A B → Prop
  | .zero => False
  | .some x _ _ => ∀ p ∈ x.den.primeFactors, p ∈ S

def polynomial_prime_condition_7 : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → szpiro_pair_condition A B → ∀ P : weierstrass_model A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℤ, has_integral_x (n • P) → n.natAbs ≤ N

def polynomial_prime_divisor_condition_3 : Prop := uniform_nontorsion_height_lower_bound → integral_weierstrass_log_height_bound → polynomial_prime_condition_7

def polynomial_prime_divisor_condition_2 : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → szpiro_pair_condition A B → ∀ P : weierstrass_model A B,
    ¬ IsOfFinAddOrder P → ∀ (S : Finset ℕ) (n : ℤ), is_affine_s_integral S (n • P) →
      (n : ℝ) ^ 2 ≤ C * (1 + (∑ p ∈ S, Real.log p) / weierstrass_height_1 A B)

def polynomial_prime_condition_4 : Prop := uniform_nontorsion_height_lower_bound → Superelliptic_1 → polynomial_prime_divisor_condition_2

def polynomial_prime_factor_condition_1 : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → szpiro_pair_condition A B → ∀ P : weierstrass_model A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ p ∣ x_denominator (n • P) ∧
      ∀ m : ℕ, 0 < m → m < n → ¬ p ∣ x_denominator (m • P)

def polynomial_prime_bound_3 : Prop :=
  weierstrass_polynomial_condition_12 → weierstrass_coefficient_condition → polynomial_prime_divisor_condition_3

def polynomial_prime_power_condition : Prop :=
  ∃ c : ℝ, ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ (S : Finset ℕ) (x y : ℚ),
    y ^ 2 = x ^ 3 + A * x + B → (∀ p ∈ x.den.primeFactors, p ∈ S) →
      Height.logHeight₁ x ≤ c * (1 + weierstrass_height_1 A B + ∑ p ∈ S, Real.log p)

def polynomial_prime_divisor_condition : Prop := Superelliptic_1 → polynomial_prime_power_condition

def polynomial_prime_reduction_condition : Prop :=
  weierstrass_polynomial_condition_12 → weierstrass_coefficient_condition → polynomial_prime_power_condition → uniform_nontorsion_height_lower_bound → polynomial_prime_divisor_condition_2

def exists_square_den_and_integral_scaled_y : Prop :=
  ∀ (A B : ℤ) (x y : ℚ), y ^ 2 = x ^ 3 + A * x + B →
    ∃ b : ℕ, x.den = b ^ 2 ∧ ∃ w : ℤ, y * (b : ℚ) ^ 3 = w

def polynomial_prime_support_condition : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ x y : ℚ, y ≠ 0 →
    y ^ 2 = x ^ 3 + A * x + B →
      (1 / 2 - ε) * Height.logHeight₁ x ≤ Real.log (naturalRadical_1 x.den) + C * weierstrass_height_1 A B

def prime_dvd_x_denominator_neg_add : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ p : ℕ, p.Prime → ∀ P Q : weierstrass_model A B,
    p ∣ x_denominator P → p ∣ x_denominator Q → p ∣ x_denominator (-P) ∧ p ∣ x_denominator (P + Q)

def integral_point_condition_2 : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ P : weierstrass_model A B, ¬ IsOfFinAddOrder P → ∀ n : ℕ, 2 ≤ n →
    (∀ p : ℕ, p.Prime → p ∣ x_denominator (n • P) → ∃ m : ℕ, 0 < m ∧ m < n ∧ p ∣ x_denominator (m • P)) →
      naturalRadical_1 (x_denominator (n • P)) ^ 2 ∣ ∏ l ∈ n.primeFactors, x_denominator ((n / l) • P)

def polynomial_prime_bound_condition : Prop := prime_dvd_x_denominator_neg_add → exists_square_den_and_integral_scaled_y → integral_point_condition_2

def integral_point_prime_condition : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ l ∈ n.primeFactors, (1 : ℝ) / (l : ℝ) ^ 2 ≤ 3 / 4 ∧
    (n.primeFactors.card : ℝ) ≤ Real.logb 2 n

def polynomial_prime_factor_condition_2 : Prop :=
  weierstrass_polynomial_condition_12 → weierstrass_coefficient_condition → polynomial_prime_support_condition → integral_point_condition_2 → integral_point_prime_condition →
    uniform_nontorsion_height_lower_bound → polynomial_prime_factor_condition_1

end Corollaries_1
