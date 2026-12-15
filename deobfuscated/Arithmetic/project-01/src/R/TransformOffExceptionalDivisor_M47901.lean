import Mathlib
import R.ComapSupportComplementEqTop_M17303
import R.SchemeResolutionProperty_M25534
import R.IdealSheafPullbackEqComap_M66304
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.NonemptyOrderLocus_M10459
import R.SmoothCenterHypotheses_M81442
import R.IntegralLieBracketBasis_M20838
import R.MapMaximalIdealLeOfRetraction_M17816
import R.CubicSplittingHeightTransfer_M17238
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry_7

theorem transform_off_exceptional_divisor
    (T : SchemeOverField.{u}) (_hT : T.theta_value_entry_nonvanishing) (Z : T.scheme.IdealSheafData)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hπ : ideal_morphism_condition π Z)
    (x' : X') (hx' : x' ∉ (pullback_ideal_sheaf π Z).support)
    (A : T.scheme.IdealSheafData) :
    ideal_order_at (A.comap π) x' = ideal_order_at A (π.base x') := by
  have hx : π.base x' ∉ Z.support := by
    intro hc
    apply hx'
    rw [ideal_sheaf_pullback_eq_comap]
    exact Scheme.IdealSheafData.mem_support_comap_of_mem_support.mpr hc
  have : IsIso (π.stalkMap x') := stalk_iso_off_center π Z hπ x' hx
  exact order_comap_of_stalk_iso π A x'

end SchemeGeometry_7
