import P.SetLintegralLeMulOfSubset_M00090

namespace ExplicitBounds_1.PolynomialGrowthBounds
open w_arith w_arith.Roth_1

def rothExplicitThreshold_1 (e n : ℕ) : ℕ :=
  2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5)

theorem Statement_6 (n : ℕ) (f : Polynomial ℤ) (hf : 2 ≤ f.natDegree)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (x y : ℤ) (hy : 0 < y)
    (hC : rothExplicitThreshold_1 f.natDegree n * (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤
      Real.log y) :
    (y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |α - x / y| :=
  binary_bound_explicit_exponent _ n hf f rfl hirr α hα x y hy hC

end ExplicitBounds_1.PolynomialGrowthBounds
