import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafPullbackEqComap_M66304
import R.EtaleCoordinateChart_M97060
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M49707
import R.NoetherianSchemeCondition_M87560
import R.MarkedReductionOfResolution_M81549
import R.SmoothCenterHypotheses_M62333
import R.SmoothCenterHypotheses_M81442
import R.ExistsIndependentLinearProjections_M37445
import R.BoundaryOrderEqOne_M83030
import R.LtSchemeComplexityOfStalk_M19971
import R.BoundaryIntersectionBounds_M42939
import R.TransformOffExceptionalDivisor_M47901
import R.CubicSplittingHeightTransfer_M17238
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

namespace SmoothCenterResolution

structure SmoothCenterResolutionWithNormalizedGap : Prop where
  smooth_boundary_strata :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ exists_independent_linear_projections T.boundary J,
          ∀ (pri_108 : IsOpen (⇑(indexed_ideal_product T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
            AlgebraicGeometry.Smooth
              ((boundary_open_ideal T.boundary J 𝒞 pri_108).subschemeι ≫ T.structure_morphism_to_spec)
  boundary_open_subscheme_property :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ exists_independent_linear_projections T.boundary J,
          ∀ (pri_108 : IsOpen (⇑(indexed_ideal_product T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
            boundary_resolution_condition T.structure_morphism_to_spec (boundary_open_ideal T.boundary J 𝒞 pri_108) T.boundary
  normalized_gap_basis_condition :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structure_morphism_to_spec) →
          boundary_resolution_condition T.structure_morphism_to_spec Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), ideal_morphism_condition π Z →
              ∀ D ∈ T.boundary,
                ∀ x' : ↥X',
                  ∃ (U' : X'.Opens) (ε : ℕ),
                    x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
                      (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
                        (Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)
                          ⊆ (D.support : Set ↥T.scheme)) ∧
                      (D.comap π).comap U'.ι =
                        (transform_ideal_sheaf π Z D).comap U'.ι *
                          (pullback_ideal_sheaf π Z).comap U'.ι ^ ε
  subset_boundary_support_iff :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ C ∈ exists_independent_linear_projections T.boundary J,
          ∀ i : Fin T.boundary.length,
            C ⊆ ((T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J
  normalized_gap_basis_criterion :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (J₀ : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ exists_independent_linear_projections T.boundary J₀,
          ∀ (pri_108 : IsOpen (⇑(indexed_ideal_product T.boundary J₀).subschemeι ⁻¹' ⋃₀ 𝒞))
            (X' : Scheme.{u}) (π : X' ⟶ T.scheme),
            ideal_morphism_condition π (boundary_open_ideal T.boundary J₀ 𝒞 pri_108) →
              ∀ (J : Finset (Fin T.boundary.length)),
                ∀ C' ∈ exists_independent_linear_projections
                    (transform_ideal_list_1 π (boundary_open_ideal T.boundary J₀ 𝒞 pri_108) T.boundary)
                    (Finset.image
                      (transformed_boundary_index π (boundary_open_ideal T.boundary J₀ 𝒞 pri_108) T.boundary) J),
                  ∀ coordinate_values : ↥X', IsGenericPoint coordinate_values C' →
                    coordinate_values ∉ (pullback_ideal_sheaf π
                        (boundary_open_ideal T.boundary J₀ 𝒞 pri_108)).support ∧
                      ∃ C ∈ exists_independent_linear_projections T.boundary J,
                        C ∉ 𝒞 ∧
                          C' = closure (⇑π ⁻¹' C \
                              ((pullback_ideal_sheaf π
                                (boundary_open_ideal T.boundary J₀ 𝒞 pri_108)).support :
                                  Set ↥X')) ∧
                            ∀ ξ : ↥T.scheme, IsGenericPoint ξ C → π coordinate_values = ξ

theorem boundary_intersection_bound_1 (h : SmoothCenterResolutionWithNormalizedGap.{u}) : BoundaryIntersectionBound.{u} where
  boundary_index_lt := SchemeOpen.card_lt_complexity_of_nonempty
  smooth_boundary_strata := h.smooth_boundary_strata
  boundary_open_subscheme_property := h.boundary_open_subscheme_property
  normalized_gap_basis_condition := h.normalized_gap_basis_condition
  subset_boundary_support_iff := h.subset_boundary_support_iff
  normalized_gap_basis_criterion := h.normalized_gap_basis_criterion
  smooth_boundary_intersection := IdealSheafPullback_1.smooth_boundary_intersection
  local_construction_eq := fun T hT X' π Z hπ x' hx' A =>
    transform_off_exceptional_divisor T hT Z X' π hπ x' hx' A
  boundary_order_eq_one := IdealSheafPullback_1.boundary_order_eq_one

end SmoothCenterResolution

namespace AffineSchemes

structure SmoothCenterResolutionWithNormalizedGap : Prop extends SmoothCenterResolution.SmoothCenterResolutionWithNormalizedGap.{u} where
  normalized_gap_condition :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structure_morphism_to_spec) →
          boundary_resolution_condition T.structure_morphism_to_spec Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), ideal_morphism_condition π Z →
              ∀ D ∈ T.boundary,
                ∀ C' : Set ↥X',
                  scheme_subset_condition C' ((transform_ideal_sheaf π Z D).support : Set ↥X') →
                    ∃ (coordinate_values : ↥X') (C : Set ↥T.scheme),
                      C' = closure ({coordinate_values} : Set ↥X') ∧
                        coordinate_values ∉ (pullback_ideal_sheaf π Z).support ∧
                          scheme_subset_condition C (D.support : Set ↥T.scheme) ∧
                            ¬ C ⊆ (Z.support : Set ↥T.scheme) ∧
                              C = closure ({π coordinate_values} : Set ↥T.scheme)

theorem smooth_hypotheses_of_resolution (h : SmoothCenterResolutionWithNormalizedGap.{u}) : SmoothCenterHypotheses.{u} where
  normalized_gap_condition := h.normalized_gap_condition
  monomial := SmoothCenterResolution.boundary_intersection_bound_1 h.toSmoothCenterResolutionWithNormalizedGap

theorem marked_reduction_of_resolution (h : SmoothCenterResolutionWithNormalizedGap.{u})
    (hres : scheme_resolution_property_3.{u})
    (n : ℕ) (A B : scheme_parameter_type.{u})
    (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B) :
    MarkedReductionCertificate (fun d => d ≤ n) ((scheme_data_of_resolution hres).specialization_step A) A :=
  marked_reduction_certificate_le
    (smooth_hypotheses_of_resolution h) hres n A B hspec

end AffineSchemes

end SchemeGeometry_7
