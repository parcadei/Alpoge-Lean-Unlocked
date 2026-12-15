import Mathlib
import R.SchemeResolutionProperty_M25534
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M49707
import R.NoetherianSchemeCondition_M87560
import R.SmoothCenterHypotheses_M37205
import R.SmoothCenterResolutionWithNormalizedGa_M25029
import R.SmoothCenterResolutionWithNormalizedGa_M69004
import R.SmoothCenterHypotheses_M62333
import R.SmoothCenterHypotheses_M81442
import R.ExistsLiftOfSpecialization_M36499
import R.GetTransformedBoundary_M08428
import R.SchemeOverField_M99152

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

theorem SmoothCenterResolutionBounds.resolution_bounds_of_hypotheses : SmoothCenterResolutionBounds.SmoothCenterResolutionWithNormalizedGap.{u} where
  normalized_gap_basis_criterion := boundary_component_transform
  normalized_gap_condition := boundary_resolution_induction

theorem smooth_center_hypotheses : SmoothCenterHypotheses_1.{u} :=
  smooth_hypotheses_of_bounds
    (SmoothCenterHypotheses_2.gap_bounds_of_smooth_hypotheses
      (AffineSchemes.smooth_hypotheses_of_resolution
        (SmoothCenterResolutionBounds.affine_resolution_of_bounds
          SmoothCenterResolutionBounds.resolution_bounds_of_hypotheses)))

theorem resolution_certificate_of_iteration
    (hres : scheme_resolution_property_3.{u})
    (n : ℕ) (A B : scheme_parameter_type.{u})
    (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B) :
    MarkedReductionCertificate (fun d => d ≤ n) ((scheme_data_of_resolution hres).specialization_step A) A :=
  SmoothCenterResolutionBounds.marked_reduction_of_resolution
    SmoothCenterResolutionBounds.resolution_bounds_of_hypotheses hres n A B hspec

end SchemeGeometry_7

end
