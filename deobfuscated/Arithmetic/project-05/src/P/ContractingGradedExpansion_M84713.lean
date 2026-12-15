import P.AbelianVariety_M83666
import P.ComputableNatMul_M19748
import P.Eval2PderivSumSmulMap_M87860

open ExplicitBounds_1.is_arithmetic_subgroup
namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

structure GaloisRestrictionWitness {s : ℕ} {f : Fin (s + 1) → ℤ} (Z : Finset (GradedCoefficientSystem f)) (φ : GradedCoefficientSystem f →+* base_field) :
    Prop where
  injective : Function.Injective φ
  restrict : ∀ γ : RingAut base_field, ∃ r ∈ Z, ∀ x, γ (φ x) = φ (equivariant_period_action r x)
  extend : ∀ r ∈ Z, equivariant_period_action r (coordinate_derivative_of_simple_root f) = r ∧ ∃ γ : RingAut base_field, ∀ x, γ (φ x) = φ (equivariant_period_action r x)

def ContractingGradedExpansion (H : ℕ) (z : base_field) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧ (∀ i, (P.coeff i).natAbs ≤ H) ∧
    Polynomial.aeval z P = 0

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle
