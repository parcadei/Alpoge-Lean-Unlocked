module
public import P.WittCoordinateRelations_M53833

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.exists_nonzero_smooth_multiplier
open NumberField Neron_1 Dual

def number_field_extension_condition_27 : Prop := WittCoordinateRelations → field_embedding_principle fun L K _ _ _ _ _ _ _ _ ψ => ∀ (g : ℕ) (m : AffineFunctionFieldModel L K g)
  (O : Subalgebra (𝓞 L) K), lattice_matrix_condition (ψ m.coeff) (fun j => ψ (m.coord j)) → IsSmoothPlace_1 L O →
    (∀ c : L, algebraMap L K c ∈ O) → RegularOn_1 L (O : Set K) (m.base_change_volume_form L K)

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.exists_nonzero_smooth_multiplier
