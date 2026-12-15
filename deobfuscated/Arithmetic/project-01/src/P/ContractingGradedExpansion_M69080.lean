import P.ThetaValueCompatibility_M00962
import P.CoordinateDerivativeOfSimpleRoot_M83567

namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

open Eff_100 IntegralPolynomialModels_1

structure GaloisRestrictionWitness {s : ℕ} {f : Fin (s + 1) → ℤ} (Z : Finset (GradedCoefficientSystem f)) (φ : GradedCoefficientSystem f →+* Alg_100) : Prop where
  injective : Function.Injective φ
  restrict : ∀ γ : RingAut Alg_100, ∃ r ∈ Z, ∀ x, γ (φ x) = φ (equivariant_period_action r x)
  extend : ∀ r ∈ Z, equivariant_period_action r (coordinate_derivative_of_simple_root f) = r ∧ ∃ γ : RingAut Alg_100, ∀ x, γ (φ x) = φ (equivariant_period_action r x)

def ContractingGradedExpansion (H : ℕ) (z : Alg_100) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧ (∀ i, (P.coeff i).natAbs ≤ H) ∧ Polynomial.aeval z P = 0

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle
