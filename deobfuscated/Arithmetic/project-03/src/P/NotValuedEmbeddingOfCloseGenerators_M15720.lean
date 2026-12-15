module
public import P.WittCoordinateRelations_M53833

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.rational_exponent_condition
open Dual IntermediateField Filter
open scoped NNReal

def not_valued_embedding_of_close_generators : Prop := ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra base_field F] [Algebra base_field Ω] (s : AbsoluteValueExtensionPoint)
  (η : Valuation F ℝ≥0) (w₀ : Valuation Ω ℝ≥0) (a a' : F →ₐ[base_field] Ω) (g : ℕ) (t : Fin g → F), Dua_100 base_field t →
  IntegralValuationPresentation s.v η t → map_of_equiv_add_smul w₀ a = η → (∀ i, w₀ (a (t i) - a' (t i)) < 1) → ∀ f, ¬valued_embedding_condition a w₀ ![a' f]

def valuation_closeness_of_adjoin_eq_top : Prop := ∀ (Φ Ψ : Type) [Field Φ] [Field Ψ] [Algebra base_field Φ] [Algebra base_field Ψ]
  (W : Valuation Ψ ℝ≥0) (w : Valuation Φ ℝ≥0) (l l' : ℕ → Φ →ₐ[base_field] Ψ) (S : Set Φ), (∀ n, map_of_equiv_add_smul W (l n) = w) →
  (∀ n, map_of_equiv_add_smul W (l' n) = w) → adjoin base_field S = ⊤ →
  (∀ y ∈ S, ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in atTop, W (l' n y - l n y) ≤ ε) →
    ∀ y, ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in atTop, W (l' n y - l n y) ≤ ε

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.rational_exponent_condition
