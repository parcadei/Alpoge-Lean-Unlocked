import P.BoundedAlgebraicListPresentation_M34646

namespace shafarevich_finiteness_3

open CategoryTheory NumberField IntermediateField Module

def bounded_algebraic_encoding (L : (Algebraic_1 × Algebraic_1) × ℕ → List (List Algebraic_1 × List (List (Algebraic_1 × List ℕ))))
    (b : ℕ) : Prop := bounded_algebraic_list_presentation L b ∧ ∀ α [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯), finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
  (L ((α, (δ : ℚ⟮α⟯)), b)).Pairwise fun x y => ∀ A B : AbelianVariety_1 ℚ⟮α⟯, CompatiblePolynomialPresentation x A → CompatiblePolynomialPresentation y B →
    IsEmpty (A.toGrp ≅ B.toGrp)

def number_field_extension_condition_138 : Prop := ∀ [Primcodable Algebraic_1], algebraic_numbers_coding_condition →
  (NumberFieldPolynomials_2.ValuationIntegralityCriterion → ∀ b, ∃ L, Computable L ∧ bounded_algebraic_encoding L b) ∧
    (NumberFieldPolynomials_2.number_field_polynomial_condition_19 → ∃ L, Computable L ∧ ∀ b, bounded_algebraic_encoding L b)

end shafarevich_finiteness_3
