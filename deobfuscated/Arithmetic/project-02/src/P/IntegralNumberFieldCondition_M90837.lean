import P.ThetaValueCompatibility_M07739
import P.Core_M82499
import P.RelativeDifferentialAnnulusBound_M31445

open ExplicitBounds_1.is_arithmetic_subgroup
namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

open denominator_number_field_valuation_condition

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def integral_number_field_condition_1 : Prop :=
  ∀ e C, NumberFieldPolynomials_2.degree_coefficient_bounds e C → ∀ (K : faltings_data) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k,
    T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (basis_coordinates_to_algebraic β δ) →
      (∀ x ∈ explicit_constant_candidates T e C δ b, ∃ A : AbelianVariety_2 K, ThetaValueCompatibility b (basis_coordinates_to_algebraic β δ) A ∧
        CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A) ∧
        ∀ A : AbelianVariety_2 K, ThetaValueCompatibility b (basis_coordinates_to_algebraic β δ) A → ∃ x ∈ explicit_constant_candidates T e C δ b,
          CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle
