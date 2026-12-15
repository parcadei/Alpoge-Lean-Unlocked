module
public import P.CoprimePowerTwistHeightBound_M10612
public import P.PolynomialBoundSpec_M16620
public import P.SzpiroIndex_M26041

@[expose] public section

namespace Corollaries_1

open Real Polynomial AbcStatement_1 NumberField

def integer_polynomial_bound_condition (M : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, 2 ≤ H → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → b * differential_exactness f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (H : ℝ) ^ M f.natDegree n * (naturalRadical_1 (b * differential_exactness f a b).natAbs : ℝ)

end Corollaries_1
