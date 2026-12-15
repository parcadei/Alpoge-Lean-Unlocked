module
public import P.ExtensionWithControlledValuationRange_M01911

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
namespace dedekind_localization_condition
open NumberField
open scoped NNReal

public theorem number_field_valuation_condition_90 : extension_with_controlled_valuation_range := by
  intro h_loc_2448 backward_orbit_weight L K F _ _ _ _ _ _ a ψ nonvanishing_on_closed_ball_of_frequently g s v T S wed_100 hT
  classical
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap base_field F).injective
  obtain ⟨hfin, height_linear_forms_le⟩ := backward_orbit_weight L K F a ψ nonvanishing_on_closed_ball_of_frequently
  obtain ⟨L₁, hL₁, -, hra, hS⟩ := hfin (S ∪ Finset.univ.image T) ∅
  haveI : FiniteDimensional ℚ L₁ := hL₁
  haveI : NumberField L₁ := ⟨⟩
  let b₁ : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
  let a₁ : L₁ →+* base_field := algebraMap L₁ base_field
  have hab₁ : a₁.comp b₁ = a := RingHom.ext fun _ => rfl
  obtain ⟨⟨K₁, _, _, _, hK₁⟩, h_arg_4613⟩ := height_linear_forms_le L₁ b₁ a₁ hab₁
  obtain ⟨ψ₁, h_loc_1142, hψ₁, h_loc_2181⟩ := h_arg_4613 K₁ hK₁
  have hS₁ : ∀ z ∈ (S ∪ Finset.univ.image T : Finset F), z ∈ ψ₁.fieldRange := by
    intro z hz
    rw [h_loc_2181]
    exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono
      (show (L₁ : Set base_field) ⊆ Set.range a₁ from fun c hc => ⟨⟨c, hc⟩, rfl⟩))) (hS hz)
  choose T₁ hT₁ using fun i => RingHom.mem_fieldRange.mp (hS₁ (T i) (by simp))
  have h_loc_10516 : ψ₁ ∘ T₁ = T := funext hT₁
  have hB₁ : Dua_100 L₁ T₁ := (h_loc_2448 L₁ K₁ F a₁ ψ₁ h_loc_1142 g 0 T₁).1.mpr (by rw [h_loc_10516]; exact hT)
  haveI : FiniteDimensional (IntermediateField.adjoin L₁ (Set.range T₁)) K₁ := hB₁.2
  let augmented_witt_coordinate := Module.finBasis (IntermediateField.adjoin L₁ (Set.range T₁)) K₁
  let bQ := Module.finBasis ℚ L₁
  let f : L₁ →+* F := (algebraMap base_field F).comp a₁
  let G : Finset F := Finset.univ.image (fun i => ψ₁ (T₁ i)) ∪ Finset.univ.image (fun k => ψ₁ (augmented_witt_coordinate k)) ∪
    Finset.univ.image (fun k => f (bQ k))
  obtain ⟨local_section_transform_1, π, h_le_6322, hπ, -, -, com_102⟩ := wed_100.level G
  have h_loc_19125 : ∀ c : L₁, f c ∈ local_section_transform_1 := by
    intro c
    rw [← bQ.sum_repr c, map_sum]
    exact sum_mem fun k _ => by
      rw [map_rat_smul]
      exact SubfieldClass.qsmul_mem local_section_transform_1 _ (h_le_6322 (by simp [G]))
  have h_loc_21638 : ∀ y : K₁, ψ₁ y ∈ local_section_transform_1 := by
    let P : IntermediateField L₁ K₁ := (local_section_transform_1.comap ψ₁).toIntermediateField fun c => by
      show ψ₁ (algebraMap L₁ K₁ c) ∈ local_section_transform_1
      rw [← RingHom.comp_apply, h_loc_1142.1]
      exact h_loc_19125 c
    have hM : IntermediateField.adjoin L₁ (Set.range T₁) ≤ P := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact h_le_6322 (by simp [G])
    intro y
    rw [← augmented_witt_coordinate.sum_repr y, map_sum]
    refine sum_mem fun k _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact mul_mem (hM (augmented_witt_coordinate.repr y k).2) (h_le_6322 (by simp [G]))
  let L' : IntermediateField ℚ base_field := L₁ ⊔ IntermediateField.adjoin ℚ {π}
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {π}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral π)
  haveI : FiniteDimensional ℚ L' := IntermediateField.finiteDimensional_sup _ _
  haveI : NumberField L' := ⟨⟩
  have h_le_3952 : L₁ ≤ L' := le_sup_left
  have h_mem_773 : π ∈ L' := (le_sup_right : IntermediateField.adjoin ℚ {π} ≤ L₁ ⊔ IntermediateField.adjoin ℚ {π})
    (IntermediateField.mem_adjoin_simple_self ℚ π)
  have h_loc_3237 : ∀ c : L', algebraMap base_field F (c : base_field) ∈ local_section_transform_1 := by
    let Q : IntermediateField ℚ base_field := (local_section_transform_1.comap (algebraMap base_field F)).toIntermediateField fun r => by
      show algebraMap base_field F (algebraMap ℚ base_field r) ∈ local_section_transform_1
      rw [eq_ratCast (algebraMap ℚ base_field) r, map_ratCast]
      exact SubfieldClass.ratCast_mem local_section_transform_1 r
    have hQ : L' ≤ Q := sup_le (fun c hc => h_loc_19125 ⟨c, hc⟩) (IntermediateField.adjoin_simple_le_iff.mpr hπ)
    exact fun c => hQ c.2
  let b : L →+* L' := a.codRestrict L' fun x => h_le_3952 (hra ⟨x, rfl⟩)
  let a' : L' →+* base_field := algebraMap L' base_field
  have hab : a'.comp b = a := RingHom.ext fun _ => rfl
  obtain ⟨⟨K', _, _, _, hK'⟩, szp_100⟩ := height_linear_forms_le L' b a' hab
  obtain ⟨ψ', h_loc_19099, h_arg_14072, hrange⟩ := szp_100 K' hK'
  refine ⟨L', K', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, b, a', ψ', hK', hab,
    h_loc_19099, h_arg_14072, ?_, ?_⟩
  · intro z hz
    have h1 := hS (show z ∈ ((S ∪ Finset.univ.image T : Finset F) : Set F) by simp [Finset.mem_coe.mp hz])
    have h2 : z ∈ ψ'.fieldRange := by
      rw [hrange]
      exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono
        (show (L₁ : Set base_field) ⊆ Set.range a' from fun c hc => ⟨⟨c, h_le_3952 hc⟩, rfl⟩))) h1
    exact RingHom.mem_fieldRange.mp h2
  · intro x
    have hx : ψ' x ∈ local_section_transform_1 := by
      have h1 : ψ' x ∈ ψ'.fieldRange := RingHom.mem_fieldRange.mpr ⟨x, rfl⟩
      rw [hrange] at h1
      refine (Subfield.closure_le.mpr ?_) h1
      rintro _ (⟨y, rfl⟩ | ⟨_, ⟨c, rfl⟩, rfl⟩)
      · rw [← hψ₁]
        exact h_loc_21638 _
      · exact h_loc_3237 c
    by_cases h0 : ψ' x = 0
    · exact ⟨0, by simp [h0]⟩
    · obtain ⟨n, hn⟩ := com_102 _ hx h0
      refine ⟨⟨π, h_mem_773⟩ ^ n, ?_⟩
      rw [hn, map_zpow₀, map_zpow₀]
      rfl

end dedekind_localization_condition
end w_arith.AbelianHeights_1.Dual
