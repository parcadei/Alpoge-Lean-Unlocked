import Mathlib
import R.SpanEqTopOfBasicOpenCover_M69892
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.BoundaryPrefixInvariance_M32825
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

theorem fiber_order_locus_eq_preimage (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing)
    (K : Type u) [Field K] (f : T.base →+* K)
    (E' : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData) (m : ℕ) :
    order_at_least_locus ((T.stable_under_base_changed_endomorphism K f).with_boundary E').ideal m =
      (base_field_fiber T K f) ⁻¹' order_at_least_locus T.ideal m := by
  have : CharZero T.base := hV.charZero
  have : CharZero K := (RingHom.charZero_iff f.injective).mp hV.charZero
  have : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := hV.smooth
  exact ideal_sheaf_field_extension T.structure_morphism_to_spec (CommRingCat.ofHom f) T.ideal m

end SchemeGeometry_7
