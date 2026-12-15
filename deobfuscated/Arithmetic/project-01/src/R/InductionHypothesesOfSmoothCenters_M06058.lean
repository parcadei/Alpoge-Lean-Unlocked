import Mathlib
import R.SchemeResolutionProperty_M25534
import R.ContDiffClmApplyOfContDiff_M49707
import R.BoundaryResolutionStep_M24439
import R.BoundaryPowerDvdIdeal_M19442
import R.NoetherianSchemeCondition_M87560
import R.SmoothCenterHypotheses_M37205
import R.ResolutionBoundsOfHypotheses_M30118
import R.MarkedReductionOfResolution_M81549
import R.CubicSplittingHeightTransfer_M13722
import R.EventuallySiegelFamilyEstimate_M47355
import R.SchemeOverField_M99152

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

theorem induction_hypotheses_of_smooth_centers
    (hres : scheme_resolution_property_3.{u})
    (height_ratio_le : SchemeGeometry.BoundaryResolutionStep hres)
    (hG : SmoothCenterHypotheses_1.{u}) :
    (scheme_data_of_resolution hres).SchemeInductionHypotheses where
  height_bound_eq := marked_reduction_transfer hres height_ratio_le
  relative_height_bound_eq := marked_reduction_comparison hres height_ratio_le
  spectral_map_eq := fun n A L hspec =>
    IdealSheafPullback.marked_reduction_of_resolution hG hres n A L hspec
  resolution_bound_eq := SchemeGeometry_2.marked_reduction_boundary_compatibility hres

theorem induction_hypotheses_of_resolution
    (hres : scheme_resolution_property_3.{u}) :
    (scheme_data_of_resolution hres).SchemeInductionHypotheses :=
  induction_hypotheses_of_smooth_centers hres
    (boundary_step_of_resolution hres)
    smooth_center_hypotheses.{u}

end SchemeGeometry_7
