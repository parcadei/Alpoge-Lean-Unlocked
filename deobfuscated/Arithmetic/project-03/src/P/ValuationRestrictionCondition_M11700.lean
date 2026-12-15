module
public import P.LiftOfValuationAndNonresonance_M38405

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
namespace intermediate_field_valuation_condition_16
open Polynomial
open scoped NNReal

def is_compositum_symm_condition : Prop := ∀ (K L E F : Type) [Field K] [Field L] [Field E] [Field F] (a : K →+* L)
  (b : K →+* E) (c : L →+* F) (ψ : E →+* F), IsCompositum_1 a b c ψ → IsCompositum_1 b a ψ c

def valuation_restriction_condition_25 : Prop := ∀ (K F₁ F₂ F : Type) [Field K] [Field F₁] [Field F₂] [Field F] [Algebra K F₁]
  [Algebra K F₂] [Algebra K F] (i₁ : F₁ →ₐ[K] F) (i₂ : F₂ →ₐ[K] F) (K₀ : IntermediateField K F₂),
  IsCompositum_1 (algebraMap K F₂) (algebraMap K F₁) (i₂ : F₂ →+* F) (i₁ : F₁ →+* F) →
  ∀ (n : ℕ) (x : Fin n → F), (∀ j, x j ∈ IntermediateField.adjoin K (Set.range i₁ ∪ i₂ '' (K₀ : Set F₂))) →
    (∀ c : Fin n → K₀, ∑ j, i₂ (c j) * x j = 0 → c = 0) → ∀ f : Fin n → F₂, ∑ j, i₂ (f j) * x j = 0 → f = 0

def valuation_extension_condition_141 : Prop := ∀ (K L E F : Type) [Field K] [Field L] [Field E] [Field F] [Algebra K L] [Algebra K E]
  [Algebra E F] (c : L →+* F) (u : Valuation L ℝ≥0) (v : Valuation F ℝ≥0) (y : L),
  IsCompositum_1 (algebraMap K L) (algebraMap K E) c (algebraMap E F) → (∀ x, v (c x) = u x) → OpenFlagRestriction K u y →
    OpenFlagRestriction E v (c y)

end intermediate_field_valuation_condition_16
end w_arith.AbelianHeights_1.Dual
