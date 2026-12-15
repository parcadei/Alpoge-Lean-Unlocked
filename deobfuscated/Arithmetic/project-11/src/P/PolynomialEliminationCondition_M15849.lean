import P.InvariantSiegelFamily_M34407

section

noncomputable section

namespace ExplicitBounds_1.MultivariateArithmetic.GrowthDualityHypotheses.Pol_100
open MvPolynomial

def polynomial_elimination_condition_2 : Prop := ∀ (S F N : Type) [CommRing S] [Field F] [CharZero F] [Fintype N]
    [DecidableEq N]
  (φ : S →+* F) (z : N → S) (d : S) (D : N → Derivation ℤ S S) (P : MvPolynomial N S) (β : N →₀ ℕ),
  (∀ j, φ (z j) = 0) → φ d ≠ 0 → (∀ k j, D k (z j) = if k = j then d else 0) → eval z P = 0 →
    (∀ β' ∈ P.support, β.degree ≤ β'.degree) → φ (P.coeff β) = 0

end ExplicitBounds_1.MultivariateArithmetic.GrowthDualityHypotheses.Pol_100
