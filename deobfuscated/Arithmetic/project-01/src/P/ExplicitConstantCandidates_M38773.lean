import P.RelativeDifferentialAnnulusBound_M72746
import P.IntMatrixFamilyBound_M28204

namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

open Eff_100 denominator_number_field_valuation_condition

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def explicit_constant_family (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (ExplicitConstantsForm_1 n) :=
  let S := field_complexity_bound (b + n) (rational_vector_bound T δ b) E
  let k := (field_degree_bound_1 (b + n) S).factorial
  let H := field_degree_bound_3 (b + n) (rational_vector_bound T δ b) S + 2 * extension_degree_bound b k ^ 2
  bounded_forms T δ b k H (int_matrix_family_bound T H)

def explicit_constant_candidates (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (ExplicitConstantsForm_1 n) :=
  explicit_constant_family T (recursive_integrality_bound e C (b + n)) δ b

def integral_number_field_condition_1 : Prop := ∀ e C, NumberFieldPolynomials_2.degree_coefficient_bounds e C → ∀ (K : Equ_100) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k, T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (basis_coordinates_to_algebraic β δ) →
      (∀ x ∈ explicit_constant_candidates T e C δ b, ∃ A : Abe_100 K, ThetaValueCompatibility b (basis_coordinates_to_algebraic β δ) A ∧ CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A) ∧
        ∀ A : Abe_100 K, ThetaValueCompatibility b (basis_coordinates_to_algebraic β δ) A → ∃ x ∈ explicit_constant_candidates T e C δ b, CompatiblePolynomialPresentation (x.relative_differential_annulus_bound β) A

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle
