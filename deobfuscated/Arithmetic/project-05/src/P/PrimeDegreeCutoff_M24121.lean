module
public import P.WeierstrassBound_M21419
public import P.XDenominator_M12001
public import P.ArithmeticProperty_M79126

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real Polynomial

def cubic_radical_inequality (E : ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = 3 → ∀ H : ℝ, 2 ≤ H →
    (∀ i, |(f.coeff i : ℝ)| ≤ H) → ∀ a b : ℤ, IsCoprime a b → b * differential_exactness f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((3 : ℝ) - 1 - 1 / 16) ≤
        H ^ (E : ℝ) * (naturalRadical_1 (b * differential_exactness f a b).natAbs : ℝ)

def prime_threshold_condition (N : ℕ) : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → szpiro_pair_condition A B → ∀ P : weierstrass_model A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℤ, has_integral_x (n • P) → n.natAbs ≤ N

def polynomial_constant_condition (C : ℕ) : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → szpiro_pair_condition A B → ∀ P : weierstrass_model A B,
    ¬ IsOfFinAddOrder P → ∀ (S : Finset ℕ) (n : ℤ), is_affine_s_integral S (n • P) →
      (n : ℝ) ^ 2 ≤ C * (1 + (∑ p ∈ S, Real.log p) / weierstrass_height_1 A B)

def sieve_threshold_condition (N : ℕ) : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → szpiro_pair_condition A B → ∀ P : weierstrass_model A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ p ∣ x_denominator (n • P) ∧
      ∀ m : ℕ, 0 < m → m < n → ¬ p ∣ x_denominator (m • P)

def prime_degree_cutoff_1 (K c : ℕ) : ℕ := (c + weierstrass_bound) * weierstrass_search_bound K

def prime_coefficient_cutoff (K c : ℕ) : ℕ := (7 * c + weierstrass_bound) * weierstrass_search_bound K

def prime_exponent_bound_1 (K E : ℕ) : ℕ := 2 * (8 * weierstrass_search_bound K * (2 * E + 20) + 1) + 1

def prime_polynomial_bound_3 : Prop :=
  ∀ K c : ℕ, szpiro_pair_power_inequality (1 / 50) K → polynomial_bound_at_constant c →
    prime_threshold_condition (prime_degree_cutoff_1 K c)

def prime_polynomial_condition_33 : Prop :=
  ∀ K c : ℕ, szpiro_pair_power_inequality (1 / 50) K → local_dedekind_degree_growth_condition 1 3 {2} c →
    polynomial_constant_condition (prime_coefficient_cutoff K c)

def prime_polynomial_criterion_6 : Prop :=
  ∀ K E : ℕ, szpiro_pair_power_inequality (1 / 50) K → cubic_radical_inequality E →
    sieve_threshold_condition (prime_exponent_bound_1 K E)

def polynomial_prime_hypothesis_2 : Prop :=
  Computable₂ prime_degree_cutoff_1 ∧ Computable₂ prime_coefficient_cutoff ∧
    Computable₂ prime_exponent_bound_1

def prime_polynomial_real_bound (c : ℝ) : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ (S : Finset ℕ) (x y : ℚ),
    y ^ 2 = x ^ 3 + A * x + B → (∀ p ∈ x.den.primeFactors, p ∈ S) →
      Height.logHeight₁ x ≤ c * (1 + weierstrass_height_1 A B + ∑ p ∈ S, Real.log p)

def prime_polynomial_error_bound (ε C : ℝ) : Prop :=
  ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ x y : ℚ, y ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    (1 / 2 - ε) * Height.logHeight₁ x ≤ Real.log (naturalRadical_1 x.den) + C * weierstrass_height_1 A B

def prime_polynomial_growth_condition : Prop :=
  ∀ c D : ℕ, weierstrass_polynomial_condition_12 → uniform_weierstrass_estimate_1 weierstrass_bound → weierstrass_constant_condition (1 / (D : ℝ)) →
    polynomial_bound_at_constant c → prime_threshold_condition ((c + weierstrass_bound) * D)

def prime_polynomial_density_condition : Prop :=
  ∀ c : ℕ, local_dedekind_degree_growth_condition 1 3 {2} c → prime_polynomial_real_bound (2 * c)

def prime_polynomial_divisibility_condition : Prop :=
  ∀ c D : ℕ, weierstrass_polynomial_condition_12 → uniform_weierstrass_estimate_1 weierstrass_bound →
    prime_polynomial_real_bound (2 * c) → weierstrass_constant_condition (1 / (D : ℝ)) →
      polynomial_constant_condition ((7 * c + weierstrass_bound) * D)

def prime_polynomial_size_condition : Prop :=
  ∀ E : ℕ, exists_square_den_and_integral_scaled_y → cubic_radical_inequality E → prime_polynomial_error_bound (1 / 16) (E + 2)

def uniform_prime_polynomial_bound_1 : Prop :=
  ∀ D E : ℕ, weierstrass_polynomial_condition_12 → uniform_weierstrass_estimate_1 weierstrass_bound →
    prime_polynomial_error_bound (1 / 16) (E + 2) → integral_point_condition_2 → integral_point_prime_condition →
      weierstrass_constant_condition (1 / (D : ℝ)) →
        sieve_threshold_condition (2 * (8 * D * (2 * E + 20) + 1) + 1)

end Corollaries_1
