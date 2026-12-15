import P.ThetaValueCompatibility_M07739
import P.Core_M82499
import P.RelativeDifferentialAnnulusBound_M31445
import P.PrescribedLocalFactors_M64153

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

open Finset denominator_number_field_valuation_condition

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (δ : Fin n → ℚ)

def eq_of_isomorphic_compatible_presentations : Prop :=
  ∀ e C, NumberFieldPolynomials_2.degree_coefficient_bounds e C → ∀ (K : faltings_data) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k,
    T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (basis_coordinates_to_algebraic β δ) →
      (∀ x ∈ bounded_integral_forms T δ e C b, ∃ A : AbelianVariety_2 K, ThetaValueCompatibility b (basis_coordinates_to_algebraic β δ) A ∧
        CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A) ∧
        (∀ A : AbelianVariety_2 K, ThetaValueCompatibility b (basis_coordinates_to_algebraic β δ) A → ∃ x ∈ bounded_integral_forms T δ e C b,
          CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A) ∧
          ∀ x ∈ bounded_integral_forms T δ e C b, ∀ y ∈ bounded_integral_forms T δ e C b, ∀ A B : AbelianVariety_2 K,
            CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A → CompatiblePolynomialPresentation (y.relative_differential_annulus_bound β) B → Isomorphic_1 A B → x = y

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle
