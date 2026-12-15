module
public import P.IndexedPolynomialNeZero_M74482
public import P.LogParameterIntegrality_M95130

@[expose] public section

namespace Corollaries_1.intermediate_field_valuation_extension_condition

open AbcStatement_1 MvPolynomial

def multivariate_polynomial_condition_34 : Prop :=
  ∀ n N : ℕ, 2 ≤ n → n < N → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N → IsSmoothForm_1 F →
    ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ ¬ F ∣ G ∧
      ∀ x : Fin n → ℤ, Finset.univ.gcd x = 1 → (eval x F = 1 ∨ eval x F = -1) → eval x G = 0

def multivariate_polynomial_criterion_38 : Prop :=
  ∀ n N : ℕ, 2 ≤ n → 2 * n < N → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N →
    IsSmoothForm_1 F → ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ¬ F ∣ G ∧ ∀ x : Fin n → ℤ, Finset.univ.gcd x = 1 → eval x F ≠ 0 →
        integer_ideal_condition (eval x F) → eval x G = 0

def multivariate_polynomial_condition_92 : Prop := parameter_fiber_height_condition → multivariate_polynomial_condition_34

def multivariate_polynomial_property_8 : Prop := parameter_fiber_height_condition → multivariate_polynomial_criterion_38

def multivariate_polynomial_criterion_10 : Prop := radical_lower_bound_on_primitive_eval → multivariate_polynomial_condition_34

def multivariate_polynomial_hypothesis_14 : Prop := radical_lower_bound_on_primitive_eval → multivariate_polynomial_criterion_38

end Corollaries_1.intermediate_field_valuation_extension_condition
