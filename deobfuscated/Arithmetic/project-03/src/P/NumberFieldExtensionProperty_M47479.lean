module
public import P.SmoothModelCondition_M85181

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open NumberField Neron_1

def number_field_extension_property_7 : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
  (A : AbelianVariety_1 K) (𝒩 : SmoothSeparatedModel A (𝓞 K)), A.dim = g ∧ smooth_model_condition_1 𝒩

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
