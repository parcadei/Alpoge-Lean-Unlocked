import P.AffineRatioCover_M57796

namespace NumberFieldEmbeddings_1

open Eff_100 NumberField IntermediateField

abbrev intermediate_field_type : Type := List Alg_100 × List (List (Alg_100 × List ℕ))

def CompatiblePolynomialPresentation {K : Equ_100} (x : intermediate_field_type) (A : Abe_100 K) : Prop := (∀ a ∈ x.1, a ∈ K) ∧ (∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K) ∧
  ∃ c : AffineRatioCover A.X (Fin x.1.length), c.represents_in_ratio_cover (0 : TranslatedThresholdFamily A).derivation_compatibility_of_realizations x.1.get ∧
    ∀ y : Fin x.1.length → Alg_100, (∃ P : TranslatedThresholdFamily A, c.represents_in_ratio_cover P.derivation_compatibility_of_realizations y) ↔
      y ≠ 0 ∧ ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0

def abelian_variety_bound (b n : ℕ) {K : Equ_100} (A : Abe_100 K) : Prop := dim A ≤ b ∧ ∀ (w : Pad_200 K) (E : TaggedMatrixPreservation w), n < E.p → iterated_derivative_bound A w

def bounded_search_condition [Primcodable Alg_100] (β : ℕ → ℕ) : Prop := ∃ R : Alg_100 × ℕ → List intermediate_field_type, Computable R ∧
  ∀ (α : Alg_100) (n : ℕ) [NumberField ℚ⟮α⟯], 2 ≤ n → Module.finrank ℚ ℚ⟮α⟯ ≤ min (β n) n → (discr ℚ⟮α⟯).natAbs ≤ n →
    (∀ x ∈ R (α, n), ∃ A : Abe_100 ℚ⟮α⟯, abelian_variety_bound (β n) n A ∧ CompatiblePolynomialPresentation x A) ∧
      ∀ A : Abe_100 ℚ⟮α⟯, abelian_variety_bound (β n) n A → ∃ x ∈ R (α, n), CompatiblePolynomialPresentation x A

def algebraic_numbers_coding_condition [Primcodable Alg_100] : Prop := (Computable₂ fun a b : Alg_100 => a + b) ∧ Computable₂ fun a b : Alg_100 => a * b

def subfield_effectivity_condition : Prop := (∃ _ : Primcodable Alg_100, algebraic_numbers_coding_condition) ∧ ∀ [Primcodable Alg_100], algebraic_numbers_coding_condition →
  (NumberFieldPolynomials_2.ValuationIntegralityCriterion → ∀ b, bounded_search_condition fun _ => b) ∧ (NumberFieldPolynomials_2.number_field_polynomial_condition_19 → bounded_search_condition id)

end NumberFieldEmbeddings_1
