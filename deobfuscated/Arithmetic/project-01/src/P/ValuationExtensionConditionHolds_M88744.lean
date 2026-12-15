module

public import P.RelativePlaceValuesLowerBound_M04729
public import P.IntermediateValuationConditionHolds_M50325

noncomputable section

namespace w_arith.AbelianHeights_1

public theorem valuation_extension_condition_holds_20 :
    valuation_extension_condition_79 := by
  intro hE hH L' K' _ _ _ _ δ l hl F O h_loc_6526 hfin hδ h_loc_23345 h_arg_10835 D hDF exh_100 x hx
  obtain ⟨K₁, _, _, _, _, O₁, D₁, F₁, h_loc_11790, h_le_6526, h_arg_2168, h_arg_5378, h_loc_14115, h_arg_4295, h_arg_2600, h_loc_21928⟩ :=
    hE L' K' F O h_loc_6526 hfin D hDF exh_100
  have hmem : ∀ z : K', algebraMap K' K₁ z ∈ O₁ ↔ z ∈ O := by
    intro z; rw [← h_loc_11790]; exact Iff.rfl
  have hcast : algebraMap K' K₁ (l : K') = (l : K₁) := map_natCast _ _
  have hl₁ : (l : K₁) ∈ O₁ := hcast ▸ (hmem _).2 h_loc_23345
  have hl₁' : (l : K₁)⁻¹ ∉ O₁ := by
    rw [← hcast, ← map_inv₀, hmem]; exact h_arg_10835
  have hx₁ : algebraMap K' K₁ x ≠ 0 := (map_ne_zero _).2 hx
  have h := hH L' K₁ δ l hl F₁ O₁ h_arg_2168 h_arg_5378 h_loc_14115 (h_arg_4295.trans hδ) hl₁ hl₁' D₁ h_arg_2600 h_loc_21928
    (algebraMap K' K₁ x) hx₁
  rwa [h_le_6526, ← map_inv₀, ← map_mul, ← hcast, ← map_pow, ← map_mul, hmem] at h

end w_arith.AbelianHeights_1
