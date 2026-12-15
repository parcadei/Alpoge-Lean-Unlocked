import P.ThetaValueCompatibility_M72561

namespace NumberFieldEmbeddings_1

open Eff_100 NumberField IntermediateField

def intermediate_field_list_bound (R : (Alg_100 × Alg_100) × ℕ → List intermediate_field_type) (b : ℕ) : Prop :=
  ∀ (α δ : Alg_100) [NumberField ℚ⟮α⟯], Module.finrank ℚ ℚ⟮α⟯ ≤ b → δ ∈ ℚ⟮α⟯ → δ ≠ 0 → IsIntegral ℤ δ →
    (∀ x ∈ R ((α, δ), b), ∃ A : Abe_100 ℚ⟮α⟯, ThetaValueCompatibility b δ A ∧ CompatiblePolynomialPresentation x A) ∧
      ∀ A : Abe_100 ℚ⟮α⟯, ThetaValueCompatibility b δ A → ∃ x ∈ R ((α, δ), b), CompatiblePolynomialPresentation x A

def intermediate_field_computation_condition : Prop := (∃ _ : Primcodable Alg_100, algebraic_numbers_coding_condition) ∧ ∀ [Primcodable Alg_100], algebraic_numbers_coding_condition →
  (NumberFieldPolynomials_2.ValuationIntegralityCriterion → ∀ b, ∃ R, Computable R ∧ intermediate_field_list_bound R b) ∧
    (NumberFieldPolynomials_2.number_field_polynomial_condition_19 → ∃ R, Computable R ∧ ∀ b, intermediate_field_list_bound R b)

end NumberFieldEmbeddings_1
