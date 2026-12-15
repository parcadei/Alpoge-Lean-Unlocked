import Mathlib
import R.IdealSheafConditionFlatComap_M77542
import R.SmoothChartLift_M09307
import R.MarkedTransformPullback_M86067
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemeOverField

theorem pullback_scheme_valid (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q]
    (hq : h ≫ T.structure_morphism_to_spec = q) :
    (T.pullback_scheme_data Y q h).theta_value_entry_nonvanishing := by
  have := hV.charZero
  have := hV.smooth
  have := hV.membership_eq
  have hqc : AlgebraicGeometry.QuasiCompact q := inferInstance
  subst hq
  have : AlgebraicGeometry.Smooth (h ≫ T.structure_morphism_to_spec) := inferInstance
  have : AlgebraicGeometry.Flat h := inferInstance
  refine ⟨hV.charZero, ?_, ?_, hV.one_le_mult, hqc, ?_, ?_⟩
  · show AlgebraicGeometry.LocallyOfFiniteType (h ≫ T.structure_morphism_to_spec)
    infer_instance
  · exact hV.sheaf_membership_identity.ideal_sheaf_condition_flat_comap h
  · show AlgebraicGeometry.Smooth (h ≫ T.structure_morphism_to_spec)
    infer_instance
  · exact boundary_list_comap T.structure_morphism_to_spec h T.boundary hV.scheme_compatibility

end SchemeOverField

end SchemeGeometry_7
