module
public import P.PolynomialPrimeConditionOfBounds_M68243
public import P.LogParameterIntegrality_M95130

@[expose] public section

noncomputable section

namespace Corollaries_1

open Real Polynomial AbcStatement_1

def real_polynomial_condition_1 : Prop :=
  ∃ η > (0 : ℝ), ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ m₁ m₂ m₃ : ℕ, x ≤ m₁ → m₁ < m₂ → m₂ < m₃ →
    (m₃ : ℝ) ≤ x + x ^ η → ¬ (integer_ideal_condition (m₁ : ℤ) ∧ integer_ideal_condition (m₂ : ℤ) ∧ integer_ideal_condition (m₃ : ℤ))

def real_polynomial_condition : Prop :=
  ∀ n : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    f.natDegree = n → ∀ transform_lift_condition_1 : ℝ, 2 ≤ transform_lift_condition_1 → (∀ i, |(f.coeff i : ℝ)| ≤ transform_lift_condition_1) → ∀ a b : ℤ, IsCoprime a b →
      differential_exactness f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε) ≤ transform_lift_condition_1 ^ A * |(differential_exactness f a b : ℝ)|

def real_polynomial_condition_3 : Prop := four_term_relation.prime_count_hypothesis → real_polynomial_condition_1

def real_polynomial_relation : Prop := four_term_relation.prime_count_hypothesis → real_polynomial_condition

end Corollaries_1
