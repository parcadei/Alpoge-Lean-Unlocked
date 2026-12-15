import Mathlib
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.SmoothCenterHypotheses_M37205
import R.SmoothPushforward_M01475
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

def compatible_scheme_morphism (T : SchemeOverField.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme) : Prop :=
  ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base))
    (rational_matrix_size_bound : B.IdealSheafData) (EB : List B.IdealSheafData),
    (SchemeOverField.mk T.base B pB rational_matrix_size_bound T.mult EB).theta_value_entry_nonvanishing →
    b ≫ T.structure_morphism_to_spec = pB →
    ∀ (Q : Scheme.{u}) (q : Q ⟶ B) (p : Q ⟶ Y), IsPullback q p b g →
    ∀ (A : B.IdealSheafData) (y : ↥Q),
      ideal_order_at (A.comap q) y = ideal_order_at A (q.base y)

theorem smooth_base_change_condition_1 (T : SchemeOverField.{u}) (_hT : T.theta_value_entry_nonvanishing)
    {Y : Scheme.{u}} (g : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth g] :
    compatible_scheme_morphism T g := by
  intro B b pB rational_matrix_size_bound EB hB hcomm Q q p hpb A y
  have : CharZero T.base := hB.charZero
  have : AlgebraicGeometry.Smooth pB := hB.smooth
  have : AlgebraicGeometry.Smooth q :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.Smooth) hpb.flip inferInstance
  exact ideal_order_at_smooth_comap T.base pB q A y

theorem field_extension_pullback_condition (hG : SmoothCenterHypotheses_1.{u}) (T : SchemeOverField.{u})
    (_hT : T.theta_value_entry_nonvanishing) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L) :
    compatible_scheme_morphism T (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) := by
  intro B b pB rational_matrix_size_bound EB hB hcomm Q q p hpb A y
  have h_loc_15676 : IsPullback q (p ≫ pullback.snd T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) pB
      (spec_map_of_field_hom T.base L f) := by
    rw [← hcomm]
    exact hpb.paste_vert (IsPullback.of_hasPullback T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
  have he : h_loc_15676.isoPullback.hom ≫ pullback.fst pB (spec_map_of_field_hom T.base L f) = q :=
    h_loc_15676.isoPullback_hom_fst
  have : IsOpenImmersion h_loc_15676.isoPullback.hom := inferInstance
  have hlo_102 := hG.normalized_gap_order (SchemeOverField.mk T.base B pB rational_matrix_size_bound T.mult EB) hB L f A
      (h_loc_15676.isoPullback.hom.base y)
  have hq : (pullback.fst pB (spec_map_of_field_hom T.base L f)).base (h_loc_15676.isoPullback.hom.base y)
      = q.base y := congrArg (fun m : Q ⟶ B => m.base y) he
  calc ideal_order_at (A.comap q) y
      = ideal_order_at (A.comap (h_loc_15676.isoPullback.hom ≫
          pullback.fst pB (spec_map_of_field_hom T.base L f))) y := by
        rw [he]
    _ = ideal_order_at ((A.comap (pullback.fst pB (spec_map_of_field_hom T.base L f))).comap
          h_loc_15676.isoPullback.hom) y := by
        rw [Scheme.IdealSheafData.comap_comp]
    _ = ideal_order_at (A.comap (pullback.fst pB (spec_map_of_field_hom T.base L f)))
          (h_loc_15676.isoPullback.hom.base y) :=
        ideal_order_open_immersion _ _ y
    _ = ideal_order_at A ((pullback.fst pB (spec_map_of_field_hom T.base L f)).base
          (h_loc_15676.isoPullback.hom.base y)) := hlo_102
    _ = ideal_order_at A (q.base y) := by rw [hq]

end SchemeGeometry_7

end
