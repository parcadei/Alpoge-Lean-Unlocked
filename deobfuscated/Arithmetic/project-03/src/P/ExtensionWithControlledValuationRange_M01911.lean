module
public import P.LiftOfValuationAndNonresonance_M38405

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
namespace dedekind_localization_condition
open NumberField
open scoped NNReal

def extension_with_controlled_valuation_range : Prop := integral_subgroup_condition → proper_flat_model_field_range_extension → field_embedding_principle fun L K F _ _ _ _ _ _ a ψ =>
  ∀ (g : ℕ) (s : AbsoluteValueExtensionPoint) (v : Valuation F ℝ≥0) (T : Fin g → F) (S : Finset F), LocallyScaledValuation s v → Dua_100 base_field T →
    ∃ (L' K' : Type) (_ : Field L') (_ : NumberField L') (_ : Field K') (_ : Algebra L' K') (_ : Algebra K K')
      (b : L →+* L') (a' : L' →+* base_field) (ψ' : K' →+* F),
      IsCompositum_1 b (algebraMap L K) (algebraMap L' K') (algebraMap K K') ∧ a'.comp b = a ∧ ProperFlatModel a' ψ' ∧
        ψ'.comp (algebraMap K K') = ψ ∧ (S : Set F) ⊆ Set.range ψ' ∧ ∀ x : K', ∃ c : L', v (ψ' x) = s.v (a' c)

end dedekind_localization_condition
end w_arith.AbelianHeights_1.Dual
