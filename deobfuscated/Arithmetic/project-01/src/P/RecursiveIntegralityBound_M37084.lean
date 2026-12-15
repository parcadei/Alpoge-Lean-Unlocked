import P.CompatiblePolynomialPresentation_M16327
import P.BaseChangeDegreeDiscriminantBound_M29779
import P.DimensionDvdScale_M38581

namespace NumberFieldEmbeddings_1

open Eff_100 NumberField IntermediateField Finset

def composite_degree_bound (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  let D := IdealMatrices.number_field_degree_bound (matrix_size_bound_4 b + ∑ g ∈ range (32 * b + 1), M g)
  D + ∑ g ∈ range (32 * b + 1), (M g ^ g * M g ^ g * (M g ^ g * M g ^ g) + ∑ d ∈ range (D + 1), C g d)

def recursive_integrality_bound (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : ℕ → ℕ :=
  composite_degree_bound (exponent_growth_bound e) fun g => uniform_degree_bound_2 e C g (exponent_growth_bound e g)

def number_field_extension_hypothesis_4 : Prop := ∀ [Primcodable Alg_100], algebraic_numbers_coding_condition →
  ∃ R : (ℕ × ℕ) × Alg_100 × ℕ → List intermediate_field_type, Computable R ∧ ∀ (b E : ℕ) (α : Alg_100) (n : ℕ) [NumberField ℚ⟮α⟯], 2 ≤ n →
    (∀ x ∈ R ((b, E), α, n), ∃ A : Abe_100 ℚ⟮α⟯, abelian_variety_bound b n A ∧ CompatiblePolynomialPresentation x A) ∧
      ∀ e C, NumberFieldPolynomials_2.degree_coefficient_bounds e C → recursive_integrality_bound e C b ≤ E → Module.finrank ℚ ℚ⟮α⟯ ≤ min b n →
        (discr ℚ⟮α⟯).natAbs ≤ n → ∀ A : Abe_100 ℚ⟮α⟯, abelian_variety_bound b n A → ∃ x ∈ R ((b, E), α, n), CompatiblePolynomialPresentation x A

end NumberFieldEmbeddings_1
