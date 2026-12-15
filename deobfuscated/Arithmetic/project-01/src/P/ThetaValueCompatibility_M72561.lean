import P.CompatiblePolynomialPresentation_M16327

namespace NumberFieldEmbeddings_1

open Eff_100 NumberField IntermediateField

def ThetaValueCompatibility (b : ℕ) (δ : Alg_100) {K : Equ_100} (A : Abe_100 K) : Prop :=
  dim A ≤ b ∧ ∀ (w : Pad_200 K) (E : TaggedMatrixPreservation w), ‖E.e δ‖ = 1 → iterated_derivative_bound A w

def bounded_field_list (R : (Alg_100 × Alg_100) × ℕ → List intermediate_field_type) (b : ℕ) : Prop :=
  ∀ (α δ : Alg_100) [NumberField ℚ⟮α⟯], Module.finrank ℚ ℚ⟮α⟯ ≤ b → δ ∈ ℚ⟮α⟯ → δ ≠ 0 → IsIntegral ℤ δ →
    (∀ x ∈ R ((α, δ), b), ∃ A : Abe_100 ℚ⟮α⟯, ThetaValueCompatibility b (2 * δ) A ∧ CompatiblePolynomialPresentation x A) ∧
      ∀ A : Abe_100 ℚ⟮α⟯, ThetaValueCompatibility b (2 * δ) A → ∃ x ∈ R ((α, δ), b), CompatiblePolynomialPresentation x A

def computable_algebraic_lists_of_coding : Prop := ∀ [Primcodable Alg_100], algebraic_numbers_coding_condition →
  (NumberFieldPolynomials_2.ValuationIntegralityCriterion → ∀ b, ∃ R, Computable R ∧ bounded_field_list R b) ∧
    (NumberFieldPolynomials_2.number_field_polynomial_condition_19 → ∃ R, Computable R ∧ ∀ b, bounded_field_list R b)

end NumberFieldEmbeddings_1
