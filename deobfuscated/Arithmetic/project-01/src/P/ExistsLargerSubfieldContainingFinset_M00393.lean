module
public import P.WittCoordinateRelations_M53833

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.relative_valuation_bound_2
open Dual

def exists_larger_subfield_containing_finset : Prop := ∀ (s : AbsoluteValueExtensionPoint) (L : Subfield base_field) (π : base_field) (C : Finset base_field), PrimePowerFiberScaling s s.v L π →
  ∃ (L' : Subfield base_field) (π' : base_field), L ≤ L' ∧ (C : Set base_field) ⊆ L' ∧ PrimePowerFiberScaling s s.v L' π'

def exists_subfield_element_of_coordinate_data : Prop := intermediate_valuation_restriction → gram_sum_zero_base_change → ∀ (F : Type) [Field F] [Algebra base_field F] (K : Subfield F) (g : ℕ)
  (φ : F) (x f : Fin g → F), φ ∈ K → (∀ i, x i ∈ K) → (∀ i, f i ∈ K) → Dua_100 base_field f →
    ∃ ψ ∈ K, gram_form_eq_quadratic_of_sum base_field φ x = gram_form_eq_quadratic_of_sum base_field ψ f

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.relative_valuation_bound_2
