module
public import P.WittCoordinateRelations_M53833

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual IntermediateField
open scoped NNReal

namespace relative_valuation_condition

def intermediate_field_norm_condition_2 : Prop := ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra base_field F] [Algebra base_field E]
  [Algebra base_field Ω] (a : F →ₐ[base_field] Ω) (b : E →ₐ[base_field] Ω) (g g' : ℕ) (T : Fin g → F) (T' : Fin g' → E),
  independent_embeddings a b → Dua_100 base_field T → Dua_100 base_field T' → Dua_100 base_field (Fin.append (a ∘ T) (b ∘ T'))

def intermediate_field_norm_bound : Prop := valuation_extension_comparison fun F E _ _ _ _ _ _ _ a b s w => ∀ (g g' : ℕ) (T : Fin g → F)
  (T' : Fin g' → E), IntegralValuationFrame s (map_of_equiv_add_smul w b) T' → IntegralValuationPresentation s.v w (Fin.append (a ∘ T) (b ∘ T')) →
    valued_embedding_condition b w (a ∘ T)

end relative_valuation_condition
end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
