module
public import P.ThetaCoordinatePair_M33885

@[expose] public section

namespace w_arith.AbelianHeights_1

theorem intermediate_field_condition_holds_8 : theta_intermediate_field_condition_1 := by
  intro M L _ i ζ hζ x hx
  have hle : coefficient_field M ≤ i.fieldRange :=
    Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_fieldRange.mpr ⟨ζ, hζ⟩))
  obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp (hle hx)
  exact ⟨y, hy⟩

end w_arith.AbelianHeights_1
