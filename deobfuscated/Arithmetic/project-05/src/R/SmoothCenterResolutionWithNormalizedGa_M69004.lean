import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafPullbackEqComap_M66304
import R.MemSupportRestrictIff_M03414
import R.EtaleCoordinateChart_M97060
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M49707
import R.NoetherianSchemeCondition_M87560
import R.SmoothCenterResolutionWithNormalizedGa_M25029
import R.SmoothCenterHypotheses_M62333
import R.ExistsIndependentLinearProjections_M37445
import R.BoundaryOpenSubschemeProperty_M64075
import R.SubsetBoundarySupportIff_M69943
import R.BoundaryIntersectionBounds_M42939
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SmoothCenterResolutionBounds

structure SmoothCenterResolutionWithNormalizedGap : Prop where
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

theorem affine_resolution_of_bounds (h : SmoothCenterResolutionWithNormalizedGap.{u}) :
    AffineSchemes.SmoothCenterResolutionWithNormalizedGap.{u} where
  smooth_boundary_strata := SchemeSections.smooth_boundary_strata
  boundary_open_subscheme_property := SchemeSections.boundary_open_subscheme_property
  normalized_gap_basis_condition := _root_.SchemeGeometry_7.boundary_transform_condition
  subset_boundary_support_iff := _root_.SchemeGeometry_7.subset_boundary_support_iff
  normalized_gap_basis_criterion := h.normalized_gap_basis_criterion
  normalized_gap_condition := h.normalized_gap_condition

theorem marked_reduction_of_resolution (h : SmoothCenterResolutionWithNormalizedGap.{u})
    (hres : scheme_resolution_property_3.{u})
    (n : ℕ) (A B : scheme_parameter_type.{u})
    (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B) :
    MarkedReductionCertificate (fun d => d ≤ n) ((scheme_data_of_resolution hres).specialization_step A) A :=
  AffineSchemes.marked_reduction_of_resolution
    (affine_resolution_of_bounds h) hres n A B hspec

end SmoothCenterResolutionBounds

end SchemeGeometry_7

end
