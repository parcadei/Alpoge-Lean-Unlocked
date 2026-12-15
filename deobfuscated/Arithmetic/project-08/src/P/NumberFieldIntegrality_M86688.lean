module

public import P.DedekindFieldBound_M82324

@[expose] public section

namespace Corollaries_1

open Module

private theorem fixed_on_adjoin_of_fixed_generators {F E : Type} [Field F] [Field E] [Algebra F E] {S : Set E}
    {σ : E ≃ₐ[F] E} (h : ∀ x ∈ S, σ x = x) : ∀ x ∈ IntermediateField.adjoin F S, σ x = x := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact σ.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

theorem number_field_integrality_26 : arithmetic_geometry_condition_30 := by
  intro F _ _ G _ r S hS hr
  have : Finite S := hS
  have exists_det_difference_representation : (IntermediateField.adjoin F S).fixingSubgroup = r.ker := by
    ext σ
    rw [MonoidHom.mem_ker, hr, IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h x hx ↦ h x (IntermediateField.subset_adjoin F S hx), fixed_on_adjoin_of_fixed_generators⟩
  refine ⟨_, IntermediateField.finiteDimensional_adjoin fun x _ ↦
    Algebra.IsIntegral.isIntegral x, ?_, ?_, exists_det_difference_representation⟩
  · rw [← InfiniteGalois.normal_iff_isGalois, exists_det_difference_representation]
    infer_instance
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index, exists_det_difference_representation, Subgroup.index_ker]

end Corollaries_1
