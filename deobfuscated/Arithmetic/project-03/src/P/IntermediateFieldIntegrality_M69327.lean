module
public import P.WittCoordinateRelations_M53833

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.independent_triple_valuation_condition
open IntermediateField

def integral_field_extension_condition : Prop := ∀ (k E Ω : Type) [Field k] [Field E] [Field Ω] [Algebra k E]
  [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω] (g : ℕ) (t : Fin g → Ω), AlgebraicIndependent E t →
  ∀ (n d : ℕ) (c : Fin n → Fin d → Ω), (∀ i j, c i j ∈ adjoin k (Set.range t)) → LinearIndependent k c →
    ∀ e : Fin n → E, (∀ j, ∑ i, algebraMap E Ω (e i) * c i j = 0) → e = 0

def intermediate_field_integrality_1 : Prop := ∀ (k E Ω : Type) [Field k] [IsAlgClosed k] [Field E] [Field Ω] [Algebra k E]
  [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω] (g : ℕ) (t : Fin g → Ω), AlgebraicIndependent E t →
  ∀ z ∈ adjoin E (Set.range t), IsIntegral (adjoin k (Set.range t)) z → z ∈ adjoin k (Set.range t)

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.independent_triple_valuation_condition
