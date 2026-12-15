module
public import P.ExistsQuarticDuplicationMatrix_M46938

@[expose] public section

namespace Corollaries_1.SumProduct_1

theorem number_field_intermediate_field_property_1 : exists_number_field_generated_by_tuple := by
  intro K _ _ k u
  let E : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range u)
  have hmem : ∀ j, u j ∈ E := fun j => IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  refine ⟨E, inferInstance, NumberField.of_intermediateField E, E.val.toRingHom,
    fun j => ⟨u j, hmem j⟩, fun j => rfl, ?_⟩
  apply IntermediateField.map_injective E.val
  have himage : E.val '' Set.range (fun j => (⟨u j, hmem j⟩ : E)) = Set.range u := by
    rw [← Set.range_comp]
    rfl
  rw [IntermediateField.adjoin_map, himage]
  ext x
  simp only [IntermediateField.mem_map, IntermediateField.mem_top, true_and]
  exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩

end Corollaries_1.SumProduct_1
