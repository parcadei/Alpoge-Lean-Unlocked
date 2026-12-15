module
public import P.SplitQuinticSquareFiberBound_M74903
public import P.IntegralCoefficientBounds_M95185
public import P.MultivariatePolynomialCondition_M69341

@[expose] public section

namespace Corollaries_1.intermediate_field_valuation_extension_condition

open Polynomial AbcStatement_1

def multivariate_polynomial_hypothesis_7 : Prop :=
  ∃ D₀ : ℕ, ∀ (D : ℕ) (a₀ : ℚ) (a : Fin D → ℚ), D₀ ≤ D → (∀ i, a i ≠ 0) →
    ∃ T : Finset (Fin D), ¬ IsSquare (a₀ + ∑ i ∈ T, a i)

def multivariate_specialization_condition : Prop :=
  ∀ r : ℕ, ∃ M : ℕ, ∀ f : ℚ[X], ¬ IsSquare f → f.natDegree ≤ r →
    ¬ ∀ i : ℕ, i < M → IsSquare (f.eval (i : ℚ))

def multivariate_polynomial_condition_40 : Prop :=
  ∀ n N : ℕ, 2 ≤ n → n < N → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N → IsSmoothForm_1 F →
    ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ ¬ F ∣ G ∧
      ∀ x : Fin n → ℤ, (MvPolynomial.eval x F = 1 ∨ MvPolynomial.eval x F = -1) →
        MvPolynomial.eval x G = 0

def multivariate_polynomial_relation_12 : Prop := split_quintic_square_fiber_bound → multivariate_polynomial_hypothesis_7

def multivariate_polynomial_bound_16 : Prop := Corollaries_1.differential_exactness_dedekind_prime_condition → multivariate_specialization_condition

def multivariate_polynomial_estimate_12 : Prop := parameter_fiber_height_condition → multivariate_polynomial_condition_40

end Corollaries_1.intermediate_field_valuation_extension_condition
