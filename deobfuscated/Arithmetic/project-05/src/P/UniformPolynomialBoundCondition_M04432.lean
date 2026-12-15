module
public import P.PolynomialComplexity_M34241
public import P.GrowthBoundCondition_M23405
public import P.RecursiveParameterBound_M59402

@[expose] public section

namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
open Polynomial

def uniform_polynomial_bound_condition_2 (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → b * Corollaries_1.differential_exactness f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (AbcStatement_1.naturalRadical_1 (b * Corollaries_1.differential_exactness f a b).natAbs : ℝ)

def integer_polynomial_bound_condition (E : ℕ → ℕ → ℕ) : Prop :=
  ∀ q n : ℕ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = q → ∀ H : ℕ, 2 ≤ H →
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ a b : ℤ, IsCoprime a b → b * Corollaries_1.differential_exactness f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((q : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (H : ℝ) ^ E q n * (AbcStatement_1.naturalRadical_1 (b * Corollaries_1.differential_exactness f a b).natAbs : ℝ)

def polynomial_iteration_bound (T : ℕ → ℕ → ℕ) (q n : ℕ) : ℕ := 3 * q * T (q + 1) n

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
