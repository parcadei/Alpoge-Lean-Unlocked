import P.Value_M80168

namespace shafarevich_finiteness_3

open NumberField IntermediateField Module

def AbelianVariety_1.ThetaValueCompatibility {K : Ground_1} (A : AbelianVariety_1 K) (b : ℕ) (δ : 𝓞 K) : Prop :=
  A.relative_dimension_eq_one ≤ b ∧ ∀ w, δ ∉ w.asIdeal → A.iterated_derivative_bound w

def algebraic_list_bound (L : (Algebraic_1 × Algebraic_1) × ℕ → List (List Algebraic_1 × List (List (Algebraic_1 × List ℕ))))
    (b : ℕ) : Prop :=
  ∀ α [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯), finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
    (∀ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), ∃ A : AbelianVariety_1 ℚ⟮α⟯, A.ThetaValueCompatibility b (2 * δ) ∧ CompatiblePolynomialPresentation x A) ∧
      ∀ A : AbelianVariety_1 ℚ⟮α⟯, A.ThetaValueCompatibility b (2 * δ) → ∃ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), CompatiblePolynomialPresentation x A

def computable_algebraic_lists_of_coding : Prop := ∀ [Primcodable Algebraic_1], algebraic_numbers_coding_condition →
  (NumberFieldPolynomials_2.ValuationIntegralityCriterion → ∀ b, ∃ L, Computable L ∧ algebraic_list_bound L b) ∧
    (NumberFieldPolynomials_2.number_field_polynomial_condition_19 → ∃ L, Computable L ∧ ∀ b, algebraic_list_bound L b)

end shafarevich_finiteness_3
