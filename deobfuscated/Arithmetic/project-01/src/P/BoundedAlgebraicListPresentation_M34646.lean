import P.ThetaValueCompatibility_M39927

namespace shafarevich_finiteness_3

open NumberField IntermediateField Module

def bounded_algebraic_list_presentation (L : (Algebraic_1 × Algebraic_1) × ℕ → List (List Algebraic_1 × List (List (Algebraic_1 × List ℕ))))
    (b : ℕ) : Prop :=
  ∀ α [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯), finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
    (∀ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), ∃ A : AbelianVariety_1 ℚ⟮α⟯, A.ThetaValueCompatibility b δ ∧ CompatiblePolynomialPresentation x A) ∧
      ∀ A : AbelianVariety_1 ℚ⟮α⟯, A.ThetaValueCompatibility b δ → ∃ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), CompatiblePolynomialPresentation x A

def intermediate_field_computation_condition : Prop := (∃ _ : Primcodable Algebraic_1, algebraic_numbers_coding_condition) ∧ ∀ [Primcodable Algebraic_1],
  algebraic_numbers_coding_condition → (NumberFieldPolynomials_2.ValuationIntegralityCriterion → ∀ b, ∃ L, Computable L ∧ bounded_algebraic_list_presentation L b) ∧
    (NumberFieldPolynomials_2.number_field_polynomial_condition_19 → ∃ L, Computable L ∧ ∀ b, bounded_algebraic_list_presentation L b)

end shafarevich_finiteness_3
