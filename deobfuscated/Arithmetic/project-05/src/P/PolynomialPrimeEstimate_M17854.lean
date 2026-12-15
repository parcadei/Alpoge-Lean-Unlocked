module
public import P.PolynomialComplexity_M34241

@[expose] public section

namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
open Polynomial

def polynomial_prime_estimate_2 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (0 < integer_polynomial_weight f k ↔ ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m)

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
