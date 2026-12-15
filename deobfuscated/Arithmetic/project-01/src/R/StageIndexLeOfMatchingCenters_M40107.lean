import Mathlib
import R.ExistsCommonNumberField_M94334
import R.CompatibleBlowupStep_M30114
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.MemSupportComapOfMemSupport_M17658
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

namespace BlowupSequence_1

variable {X Y : Scheme.{u}}

private theorem stage_index_le_of_matching_centers (s : BlowupSequence_1 X) (t : BlowupSequence_1 Y)
    (hlen : s.length = t.length)
    (standard_coordinate_data : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) (a : ℕ) :
    s.stage_index a ≤ t.stage_index a := by
  refine s.stage_index_le_of_center (t.le_stage_index a) ?_
  rcases Nat.lt_or_ge (t.stage_index a) s.length with h | h
  · refine Or.inl ?_
    have hlt : t.stage_index a < t.length := by rw [← hlen]; exact h
    rcases t.stage_center_ne_top_or_end a with hd | hd
    · intro hc
      exact hd ((standard_coordinate_data _ h).1 hc)
    · exact absurd hd (not_le.mpr hlt)
  · exact Or.inr h

theorem stage_index_eq_of_matching_centers (s : BlowupSequence_1 X) (t : BlowupSequence_1 Y)
    (hlen : s.length = t.length)
    (standard_coordinate_data : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) (a : ℕ) :
    s.stage_index a = t.stage_index a := by
  refine le_antisymm (stage_index_le_of_matching_centers s t hlen standard_coordinate_data a) ?_
  refine stage_index_le_of_matching_centers t s hlen.symm ?_ a
  intro i hi
  have hi' : i < s.length := by rw [hlen]; exact hi
  exact (standard_coordinate_data i hi').symm

theorem blowup_stage_index_eq (s : BlowupSequence_1 X) (t : BlowupSequence_1 Y)
    (hlen : s.length = t.length)
    (standard_coordinate_data : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) :
    s.blowup_stage_index = t.blowup_stage_index := by
  funext j
  induction j with
  | zero =>
      rw [blowup_stage_index_zero, blowup_stage_index_zero]
      exact stage_index_eq_of_matching_centers s t hlen standard_coordinate_data 0
  | succ j ih =>
      rw [blowup_stage_index_succ, blowup_stage_index_succ, ih]
      exact stage_index_eq_of_matching_centers s t hlen standard_coordinate_data _

private theorem blowup_length_le_of_stage_index_eq (s : BlowupSequence_1 X) (t : BlowupSequence_1 Y)
    (hlen : s.length = t.length) (h_loc_15107 : s.blowup_stage_index = t.blowup_stage_index) :
    s.blowup_length ≤ t.blowup_length := by
  by_contra hc
  push Not at hc
  have h1 : s.blowup_stage_index t.blowup_length < s.length := s.blowup_stage_lt_length hc
  have h2 : t.length ≤ t.blowup_stage_index t.blowup_length := t.length_le_final_stage
  rw [← h_loc_15107, ← hlen] at h2
  exact absurd h2 (not_le.mpr h1)

theorem blowup_length_congr (s : BlowupSequence_1 X) (t : BlowupSequence_1 Y)
    (hlen : s.length = t.length)
    (standard_coordinate_data : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) :
    s.blowup_length = t.blowup_length := by
  have h_loc_15107 : s.blowup_stage_index = t.blowup_stage_index := blowup_stage_index_eq s t hlen standard_coordinate_data
  exact le_antisymm (blowup_length_le_of_stage_index_eq s t hlen h_loc_15107)
    (blowup_length_le_of_stage_index_eq t s hlen.symm h_loc_15107.symm)

end BlowupSequence_1

private theorem inv_preimage_eq {P Q : Scheme.{u}} (m : P ⟶ Q) [IsIso m] {V : Q.Opens}
    {U : P.Opens} (h : m ⁻¹ᵁ V = U) : (inv m) ⁻¹ᵁ U = V := by
  rw [← h, ← Scheme.Hom.comp_preimage, IsIso.inv_hom_id, Scheme.Hom.id_preimage]

private theorem exists_iso_comap_subscheme {A B C : Scheme.{u}} (e : C ⟶ B) [IsIso e] (π : B ⟶ A)
    (D : A.IdealSheafData) :
    ∃ m : (D.comap (e ≫ π)).subscheme ⟶ (D.comap π).subscheme,
      IsIso m ∧ m ≫ (D.comap π).subschemeι = (D.comap (e ≫ π)).subschemeι ≫ e := by
  rw [Scheme.IdealSheafData.comap_comp]
  exact Scheme.IdealSheafData.exists_comap_subscheme_iso e (D.comap π)

private theorem exists_iso_comap_subscheme_open {A B C : Scheme.{u}} (e : C ⟶ B) [IsIso e] (π : B ⟶ A)
    (Z D : A.IdealSheafData) :
    ∃ φ : (comap_subscheme_open (e ≫ π) Z D).toScheme ⟶
        (comap_subscheme_open π Z D).toScheme,
      IsIso φ ∧ φ ≫ ideal_subscheme_inclusion π Z D
        = ideal_subscheme_inclusion (e ≫ π) Z D ≫ e := by
  obtain ⟨μ, h_arg_5985, h_arg_3067⟩ := exists_iso_comap_subscheme e π D
  have := h_arg_5985
  have hbase : ∀ T : Set B, ⇑μ.base ⁻¹' (⇑(D.comap π).subschemeι.base ⁻¹' T)
      = ⇑(D.comap (e ≫ π)).subschemeι.base ⁻¹' (⇑e.base ⁻¹' T) := by
    intro T
    have h := congrArg (fun m : (D.comap (e ≫ π)).subscheme ⟶ B => ⇑m.base ⁻¹' T) h_arg_3067
    simpa [Set.preimage_comp] using h
  have hsupp : (((Z.comap (e ≫ π)).support.compl : C.Opens) : Set C)
      = ⇑e.base ⁻¹' (((Z.comap π).support.compl : B.Opens) : Set B) := by
    have h1 : (((Z.comap π).support : TopologicalSpace.Closeds B) : Set B)
        = ⇑π.base ⁻¹' (Z.support : Set A) := by
      rw [Scheme.IdealSheafData.support_comap]; rfl
    have h2 : (((Z.comap (e ≫ π)).support : TopologicalSpace.Closeds C) : Set C)
        = ⇑(e ≫ π).base ⁻¹' (Z.support : Set A) := by
      rw [Scheme.IdealSheafData.support_comap]; rfl
    show (((Z.comap (e ≫ π)).support : TopologicalSpace.Closeds C) : Set C)ᶜ
        = ⇑e.base ⁻¹' ((((Z.comap π).support : TopologicalSpace.Closeds B) : Set B)ᶜ)
    rw [h1, h2, Set.preimage_compl]
    simp [Set.preimage_comp]
  have h_loc_4613 : ⇑μ.base ⁻¹' ((comap_subscheme_open π Z D :
        ((D.comap π).subscheme).Opens) : Set ((D.comap π).subscheme))
      = ((comap_subscheme_open (e ≫ π) Z D :
        ((D.comap (e ≫ π)).subscheme).Opens) : Set ((D.comap (e ≫ π)).subscheme)) := by
    rw [transform_open_eq_preimage_1, transform_open_eq_preimage_1, hbase, hsupp]
  have h_loc_714 : μ ⁻¹ᵁ (comap_subscheme_open π Z D)
      = comap_subscheme_open (e ≫ π) Z D := TopologicalSpace.Opens.ext h_loc_4613
  have h_loc_24638 : (inv μ) ⁻¹ᵁ (comap_subscheme_open (e ≫ π) Z D)
      = comap_subscheme_open π Z D := inv_preimage_eq μ h_loc_714
  refine ⟨μ.resLE (comap_subscheme_open π Z D) (comap_subscheme_open (e ≫ π) Z D)
      h_loc_714.ge, ?_, ?_⟩
  · refine ⟨(inv μ).resLE (comap_subscheme_open (e ≫ π) Z D)
      (comap_subscheme_open π Z D) h_loc_24638.ge, ?_, ?_⟩
    · rw [← cancel_mono (Scheme.Opens.ι (comap_subscheme_open (e ≫ π) Z D)),
        Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
        Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [← cancel_mono (Scheme.Opens.ι (comap_subscheme_open π Z D)),
        Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
        Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
  · rw [subscheme_inclusion_eq_comp, subscheme_inclusion_eq_comp, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι, Category.assoc, h_arg_3067, ← Category.assoc]

theorem transform_top_eq_comap {A B : Scheme.{u}} (π : B ⟶ A) (D : A.IdealSheafData)
    [QuasiCompact (ideal_subscheme_inclusion π ⊤ D)] :
    transform_ideal_sheaf π ⊤ D = D.comap π := by
  have hs : (((⊤ : A.IdealSheafData).support : TopologicalSpace.Closeds A) : Set A) = ∅ := by
    simp
  have hsupp : ((((⊤ : A.IdealSheafData).comap π).support :
        TopologicalSpace.Closeds B) : Set B)
      = ⇑π.base ⁻¹' (((⊤ : A.IdealSheafData).support : TopologicalSpace.Closeds A) : Set A) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have hc : ((((⊤ : A.IdealSheafData).comap π).support.compl : B.Opens) : Set B) = Set.univ := by
    show (((((⊤ : A.IdealSheafData).comap π).support : TopologicalSpace.Closeds B) : Set B))ᶜ
        = Set.univ
    rw [hsupp, hs]
    simp
  have hU : ((comap_subscheme_open π ⊤ D : ((D.comap π).subscheme).Opens) :
      Set ((D.comap π).subscheme)) = Set.univ := by
    rw [transform_open_eq_preimage_1, hc, Set.preimage_univ]
  have hrange : ∀ g : (D.comap π).subscheme ⟶ (D.comap π).subscheme,
      Set.range ⇑g.base
        ⊆ Set.range ⇑(Scheme.Opens.ι (comap_subscheme_open π ⊤ D)).base := by
    intro g
    rw [Scheme.Opens.range_ι, hU]
    exact Set.subset_univ _
  have : IsIso (Scheme.Opens.ι (comap_subscheme_open π ⊤ D)) := by
    refine ⟨IsOpenImmersion.lift (Scheme.Opens.ι (comap_subscheme_open π ⊤ D)) (𝟙 _)
      (hrange (𝟙 _)), ?_, IsOpenImmersion.lift_fac _ _ _⟩
    rw [← cancel_mono (Scheme.Opens.ι (comap_subscheme_open π ⊤ D)), Category.assoc,
      IsOpenImmersion.lift_fac, Category.comp_id, Category.id_comp]
  rw [transform_eq_kernel_1, subscheme_inclusion_eq_comp,
    Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_subschemeι]

theorem transform_comp_iso_1 {A B C : Scheme.{u}} [IsLocallyNoetherian B]
    [IsLocallyNoetherian C] (e : C ⟶ B) [IsIso e] (π : B ⟶ A) (Z D : A.IdealSheafData)
    (h_arg_7503 : ideal_morphism_condition π Z) :
    transform_ideal_sheaf (e ≫ π) Z D = (transform_ideal_sheaf π Z D).comap e := by
  have : QuasiCompact (ideal_subscheme_inclusion (e ≫ π) Z D) := inferInstance
  have : QuasiCompact (ideal_subscheme_inclusion (e ≫ π) Z D ≫ e) := inferInstance
  obtain ⟨φ, h_arg_12747, h_arg_9306⟩ := exists_iso_comap_subscheme_open e π Z D
  have := h_arg_12747
  have exists_det_difference_representation : (ideal_subscheme_inclusion (e ≫ π) Z D ≫ e).ker
      = (ideal_subscheme_inclusion π Z D).ker :=
    kernel_eq_of_iso _ _ φ h_arg_9306
  have h2 := comap_kernel_comp_open_immersion (ideal_subscheme_inclusion (e ≫ π) Z D) e
  rw [transform_eq_kernel_1, transform_eq_kernel_1, ← h2, exists_det_difference_representation]

end SchemeGeometry_7
