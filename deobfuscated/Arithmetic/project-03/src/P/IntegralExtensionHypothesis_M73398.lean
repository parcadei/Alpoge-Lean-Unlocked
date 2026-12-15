module
public import P.LiftOfValuationAndNonresonance_M38405

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
namespace fractional_ideal_condition_7

def integral_extension_hypothesis : Prop := ∀ [Algebra base_field ℂ] (A A' : IntermediateField base_field ℂ) (φ : A ≃ₐ[base_field] A') (ι κ : Type)
  (v : ι → ℂ) (w : κ → ℂ), IsTranscendenceBasis A v → IsTranscendenceBasis A' w → ∀ e : ι ≃ κ,
    ∃ σ : ℂ ≃ₐ[base_field] ℂ, (∀ x : A, σ x = φ x) ∧ ∀ l, σ (v l) = w (e l)

end fractional_ideal_condition_7
end w_arith.AbelianHeights_1.Dual
