module
public import P.RealPolynomialCondition_M48449
public import P.DedekindConditionOfLocalHypotheses_M15260

@[expose] public section

noncomputable section

namespace Corollaries_1

open Real Polynomial AbcStatement_1

def real_polynomial_condition_2 : Prop :=
  ∀ n : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    f.natDegree ≤ n → n ≤ f.natDegree + 1 → ∀ transform_lift_condition_1 : ℝ, 2 ≤ transform_lift_condition_1 → (∀ i, |(f.coeff i : ℝ)| ≤ transform_lift_condition_1) →
      ∀ a b : ℤ, IsCoprime a b → eval_bivariate n f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε) ≤ transform_lift_condition_1 ^ A * |((eval_bivariate n f a b : ℤ) : ℝ)|

def real_polynomial_hypothesis : Prop := four_term_relation.prime_count_hypothesis → real_polynomial_condition_2

end Corollaries_1
