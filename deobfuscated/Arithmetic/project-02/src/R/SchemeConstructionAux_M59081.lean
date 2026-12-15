import Mathlib
import R.ReesConstantLocalization_M20593
import R.ProperAffineBlowup_M75419
import R.AffineBlowupCondition_M21950
import R.AppLeTopEqAppTop_M41228
import R.ExistsCommonNumberField_M94334
import R.SchemeResolutionProperty_M25534
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace SchemeGeometry_7

private theorem of_ideal_top_sections_eq {X : Scheme.{u}} [IsAffine X] (I : X.IdealSheafData) :
    AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop
      (I.ideal ⟨⊤, isAffineOpen_top X⟩) = I :=
  Scheme.IdealSheafData.ext_of_isAffine (by simp)

private theorem map_inv_map_hom_eq {A B : CommRingCat.{u}} (e : A ≅ B) (K : Ideal ↑A) :
    Ideal.map (CommRingCat.Hom.hom e.inv) (Ideal.map (CommRingCat.Hom.hom e.hom) K) = K := by
  rw [Ideal.map_map, ← CommRingCat.hom_comp, e.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]

private theorem exists_proper_ideal_model_over_ring (A : Type u) [CommRing A]
    [IsNoetherianRing A] (I : (Spec (CommRingCat.of A)).IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Spec (CommRingCat.of A)),
      ideal_morphism_condition π I ∧ AlgebraicGeometry.IsProper π := by
  obtain ⟨J, blo_104⟩ : ∃ J : Ideal A, SchemeGeometry_7.ideal_sheaf_of_ideal J = I := by
    refine ⟨Ideal.map (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of A)).hom)
      (I.ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of A))⟩), ?_⟩
    rw [SchemeGeometry_7.spec_ideal_global_sections, map_inv_map_hom_eq (Scheme.ΓSpecIso (CommRingCat.of A))]
    exact of_ideal_top_sections_eq I
  refine ⟨SchemeGeometry_7.ideal_scheme J, SchemeGeometry_7.SchemeBlowup.ideal_scheme_morphism J, ?_,
    SchemeGeometry_7.proper_affine_blowup J⟩
  rw [← blo_104]
  exact SchemeGeometry_7.affine_blowup_condition J

theorem exists_proper_ideal_model_over_spec (R : CommRingCat.{u}) [IsNoetherianRing ↑R]
    (I : (Spec R).IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Spec R), ideal_morphism_condition π I ∧ AlgebraicGeometry.IsProper π :=
  exists_proper_ideal_model_over_ring (↑R) I

theorem proper_of_affine_ideal_condition {Y B : Scheme.{u}} [IsAffine Y]
    [IsNoetherianRing Γ(Y, ⊤)] (J : Y.IdealSheafData) {p : B ⟶ Y} (h : ideal_morphism_condition p J) :
    AlgebraicGeometry.IsProper p := by
  obtain ⟨Y', π, hπ, h_loc_6127⟩ :=
    exists_proper_ideal_model_over_spec Γ(Y, ⊤) (J.comap Y.isoSpec.inv)
  have hq : ideal_morphism_condition (p ≫ Y.isoSpec.hom) (J.comap Y.isoSpec.inv) := h.ideal_morphism_comp_iso Y.isoSpec
  obtain ⟨b, hb⟩ := hπ.exists_common_number_field (p ≫ Y.isoSpec.hom) hq.1
  obtain ⟨a, ha⟩ := hq.exists_common_number_field π hπ.1
  have hab : a ≫ b = 𝟙 Y' := by
    refine hπ.scheme_lift_unique hπ.1 ?_ ?_
    · rw [Category.assoc, hb, ha]
    · rw [Category.id_comp]
  have hba : b ≫ a = 𝟙 B := by
    refine hq.scheme_lift_unique hq.1 ?_ ?_
    · rw [Category.assoc, ha, hb]
    · rw [Category.id_comp]
  have : IsIso b := ⟨a, hba, hab⟩
  have : AlgebraicGeometry.IsProper π := h_loc_6127
  have hp : b ≫ π ≫ Y.isoSpec.inv = p := by
    rw [← Category.assoc, hb, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← hp]
  infer_instance

private theorem proper_restrict_of_proper_pullback {X X' : Scheme.{u}} (f : X' ⟶ X)
    (U : X.Opens) (h : AlgebraicGeometry.IsProper (pullback.snd f U.ι)) :
    AlgebraicGeometry.IsProper (AlgebraicGeometry.morphismRestrict f U) := by
  have key : (AlgebraicGeometry.pullbackRestrictIsoRestrict f U).hom ≫
      AlgebraicGeometry.morphismRestrict f U = pullback.snd f U.ι := by
    simp [AlgebraicGeometry.morphismRestrict]
  have h2 : AlgebraicGeometry.IsProper
      ((AlgebraicGeometry.pullbackRestrictIsoRestrict f U).hom ≫
        AlgebraicGeometry.morphismRestrict f U) := by
    rw [key]; exact h
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @AlgebraicGeometry.IsProper)
    (AlgebraicGeometry.pullbackRestrictIsoRestrict f U).hom
    (AlgebraicGeometry.morphismRestrict f U)).mp h2

private theorem noetherian_sections_of_affine_open {X : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] (U : X.affineOpens) :
    IsNoetherianRing Γ((U : X.Opens).toScheme, ⊤) := by
  have : IsNoetherianRing Γ(X, (U : X.Opens)) :=
    AlgebraicGeometry.IsLocallyNoetherian.component_noetherian U
  exact isNoetherianRing_of_ringEquiv _
    (CategoryTheory.Iso.commRingCatIsoToRingEquiv ((U : X.Opens).topIso)).symm

theorem scheme_construction_aux : blowup_compatibility.{u} := by
  intro X X' hX π Z int_109
  have := hX
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @AlgebraicGeometry.IsProper)
    (fun U : X.affineOpens => (U : X.Opens)) (AlgebraicGeometry.iSup_affineOpens_eq_top X) ?_
  intro U
  have : AlgebraicGeometry.IsAffine (U : X.Opens).toScheme := U.2
  have : IsNoetherianRing Γ((U : X.Opens).toScheme, ⊤) := noetherian_sections_of_affine_open U
  exact proper_restrict_of_proper_pullback π (U : X.Opens)
    (proper_of_affine_ideal_condition (Z.comap (U : X.Opens).ι)
      (int_109.ideal_morphism_condition_open_pullback (U : X.Opens).ι))

theorem proper_of_ideal_morphism_condition {X X' : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : ideal_morphism_condition π I) : AlgebraicGeometry.IsProper π :=
  scheme_construction_aux X X' π I h

theorem locally_of_finite_type_of_ideal_morphism {X X' : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : ideal_morphism_condition π I) : AlgebraicGeometry.LocallyOfFiniteType π := by
  have := proper_of_ideal_morphism_condition h
  infer_instance

theorem quasi_compact_of_ideal_morphism {X X' : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : ideal_morphism_condition π I) : AlgebraicGeometry.QuasiCompact π := by
  have := proper_of_ideal_morphism_condition h
  infer_instance

end SchemeGeometry_7
