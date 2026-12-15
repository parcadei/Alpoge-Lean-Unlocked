module
public import P.DedekindConditionOfLocalHypotheses_M15260

@[expose] public section

namespace IntegralModel

open AbcStatement_1 Corollaries_1 Polynomial

def number_field_estimate (A : ℕ → ℕ → ℕ) : Prop := ∀ d n : ℕ, EtaleSolution d (1 / ((n : ℝ) + 1)) (A d n)

def prime_polynomial_estimate_11 (c : ℝ) : Prop :=
  ∀ A B x y : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    ∀ H : ℝ, |(A : ℝ)| ≤ H → |(B : ℝ)| ≤ H →
      Real.log (max |(x : ℝ)| 1) ≤ c * Real.log (max H 2)

def binary_form_solution_log_bound (n : ℕ) (c : ℝ) : Prop :=
  ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ polynomial_extension_index ℂ n f →
    ∀ (H : ℝ) (m x y : ℤ), (∀ i, |(f.coeff i : ℝ)| ≤ H) → m ≠ 0 → eval_bivariate n f x y = m →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤ c * Real.log (max (max H |(m : ℝ)|) 2)

def prime_polynomial_constant_condition (n : ℕ) (c : ℝ) : Prop :=
  ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ polynomial_extension_index ℂ n f →
    ∀ (H : ℝ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ m u x y : ℤ, (∀ i, |(f.coeff i : ℝ)| ≤ H) →
      m ≠ 0 → u ≠ 0 → (∀ p ∈ u.natAbs.primeFactors, p ∈ S) → IsCoprime x y →
      eval_bivariate n f x y = m * u →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
        c * (Real.log (max (max H |(m : ℝ)|) 2) + ∑ p ∈ S, Real.log p)

def bounded_prime_polynomial_condition (k H c : ℕ) : Prop :=
  ∀ f : ℤ[X], f.natDegree ≤ k → (∀ i, |f.coeff i| ≤ (H : ℤ)) → 2 ≤ (f.rootSet ℂ).ncard →
    ∀ (x y : ℤ) (m : ℕ), 2 ≤ |y| → f.eval x = y ^ m → m ≤ c

def prime_polynomial_growth_condition_2 (C : ℕ → ℕ) : Prop := ∀ d, s_unit_equation_height_bound d (C d)

def prime_polynomial_bound_spec (C : ℕ → ℕ) : Prop := ∀ d, uniform_height_bound_2 d (C d)

def polynomial_bound_condition_10 (C : ℕ → ℕ) : Prop := ∀ d, number_field_degree_estimate_1 d (C d)

def prime_polynomial_bound_spec_1 (C : ℕ → ℕ) : Prop := ∀ d, uniform_degree_estimate d (C d)

def prime_polynomial_degree_bound_spec (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d k, 3 ≤ k → local_dedekind_degree_growth_condition d k {2} (C d k)

def prime_polynomial_height_bound_spec (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d k, 2 ≤ k → local_dedekind_degree_growth_condition d k {m | 3 ≤ m} (C d k)

def prime_polynomial_parameter_bound_spec (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ d n N : ℕ, ∀ ε : ℝ, 3 ≤ n → 1 / ((N : ℝ) + 1) ≤ ε → degree_height_estimate d n ε (C d n N)

def polynomial_prime_threshold_spec (C : ℕ → ℕ) : Prop := ∀ d, generalized_fermat_ratio_height_bound d (C d)

def polynomial_bound_at_constant (c : ℕ) : Prop := prime_polynomial_estimate_11 c

def growth_function_condition_2 (C : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → binary_form_solution_log_bound n (C n)

def polynomial_prime_count_spec (C : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → prime_polynomial_constant_condition n (C n)

def prime_polynomial_degree_condition (C : ℕ → ℕ → ℕ) : Prop := ∀ k H, bounded_prime_polynomial_condition k H (C k H)

end IntegralModel
