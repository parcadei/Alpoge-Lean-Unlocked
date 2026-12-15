module
public import P.RelativePlaceValuesLowerBound_M04729

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

theorem height_condition_dedekind : le_local_height_of_le_relative_values := by
  intro g L K _ _ _ _ m w ℓ h
  unfold AffineFunctionFieldModel.local_height_contribution
  refine le_iInf fun L' => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun K' =>
    le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ =>
    le_iInf fun _ => le_iInf fun w' => le_iInf fun hinj => le_iInf fun hadj =>
    le_iInf fun h_loc_11385 => ?_
  obtain ⟨O, h1, h2, h3⟩ := h L' K' w' hinj hadj h_loc_11385
  refine le_iSup_of_le O (le_iSup_of_le h1 (le_iSup_of_le h2 ?_))
  refine le_sInf ?_
  rintro _ ⟨t, ht, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (h3 t ht)

end w_arith.AbelianHeights_1
