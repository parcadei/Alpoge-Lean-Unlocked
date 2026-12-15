module
public import P.PolynomialComplexity_M34241

@[expose] public section

namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
open Polynomial

def integer_polynomial_bound_condition_1 (Cb : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (f : ℤ[X]) (H A : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    polynomial_approximation_bound_1 (3 * f.natDegree) (1 / 4) A → ∀ X : ℕ,
      (projective_height f X : ℝ) ≤ (Cb f.natDegree H A : ℝ) * (X : ℝ) ^ (1 - 1 / ((8 * f.natDegree * (A + 1) : ℕ) : ℝ))

def integer_polynomial_bound_function (S : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (f : ℤ[X]) (H k N Cb : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    2 ≤ k → 8 ≤ N → (∀ X : ℕ, (projective_height f X : ℝ) ≤ (Cb : ℝ) * (X : ℝ) ^ (1 - 1 / (N : ℝ))) → ∀ X : ℕ,
      |(polynomial_solution_count f k X : ℝ) - integer_polynomial_weight f k * X| ≤ (S f.natDegree H k N Cb : ℝ) * (X : ℝ) ^ (1 - 1 / ((2 * N : ℕ) : ℝ))

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
