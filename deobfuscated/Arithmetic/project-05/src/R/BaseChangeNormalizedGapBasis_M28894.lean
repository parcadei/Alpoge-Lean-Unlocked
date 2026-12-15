import Mathlib
import R.IdealEqTopOfRestrictEqTop_M66343
import R.MarkedTransformPullback_M86067
import R.StableUnderBaseChangedEndomorphism_M91027
import R.SmoothPushforward_M01475
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemeOverField

theorem base_change_normalized_gap_basis (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (L : Type u) [Field L]
    [CharZero L] (f : T.base →+* L) : (T.stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing := by
  have := hV.smooth
  have := hV.membership_eq
  have := hV.quasi_compact
  have exists_chain_preimage : AlgebraicGeometry.Flat (spec_map_of_field_hom T.base L f) :=
    flat_spec_map_field_hom T.base L f
  have hfst : AlgebraicGeometry.Flat (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) :=
    inferInstance
  refine
    { charZero := ‹CharZero L›
      membership_eq := ?_
      sheaf_membership_identity := ?_
      one_le_mult := hV.one_le_mult
      quasi_compact := ?_
      smooth := ?_
      scheme_compatibility := ?_ }
  · exact
      (inferInstance : AlgebraicGeometry.LocallyOfFiniteType
        (pullback.snd T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)))
  · exact hV.sheaf_membership_identity.ideal_sheaf_condition_flat_comap
      (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
  · exact
      (inferInstance : AlgebraicGeometry.QuasiCompact
        (pullback.snd T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)))
  · exact smooth_pullback_snd_field T.structure_morphism_to_spec (CommRingCat.ofHom f)
  · exact boundary_list_pullback T.structure_morphism_to_spec (CommRingCat.ofHom f) T.boundary hV.scheme_compatibility

end SchemeOverField

end SchemeGeometry_7
