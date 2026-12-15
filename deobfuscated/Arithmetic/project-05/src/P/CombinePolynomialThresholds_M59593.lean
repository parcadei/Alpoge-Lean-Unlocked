module
public import P.IntegerPolynomialBoundCondition_M30877
public import P.ExistsAlgClosedValuationExtension_M66040
public import P.PrimePolynomialRealBound_M01450

@[expose] public section

namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
open Polynomial

def integer_polynomial_bound_spec (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (f : ℤ[X]) (H k A : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    2 ≤ k → w_arith.ridout_form_condition.prime_ideal_bound_condition_2 1 (3 * f.natDegree + 1) (1 / 4) A → ∀ X : ℕ,
      |(polynomial_solution_count f k X : ℝ) - integer_polynomial_weight f k * X| ≤
        (C f.natDegree H k A : ℝ) * (X : ℝ) ^ (1 - prime_polynomial_real_bound_1 f.natDegree A / 2)

def combined_polynomial_cutoff (Cb : ℕ → ℕ → ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (r H k A : ℕ) : ℕ :=
  S r H k (8 * r * (A + 1)) (Cb r H A)

def combine_polynomial_thresholds : Prop :=
  ∀ (Cb : ℕ → ℕ → ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ), integer_polynomial_bound_condition_1 Cb → integer_polynomial_bound_function S →
    integer_polynomial_bound_spec (combined_polynomial_cutoff Cb S)

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
