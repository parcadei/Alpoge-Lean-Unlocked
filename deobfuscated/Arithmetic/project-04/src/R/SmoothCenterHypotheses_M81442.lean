import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IsNoetherianOfIdealMorphism_M73586
import R.IdealSheafPullbackEqComap_M66304
import R.SchemeResolution_M84029
import R.LaurentCoefficientBound_M09965
import R.EtaleCoordinateChart_M97060
import R.IdealBoundaryOfSmoothCenter_M97966
import R.BlowupBoundaryTransform_M78106
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M49707
import R.NoetherianSchemeCondition_M87560
import R.SmoothCenterHypotheses_M62333
import R.BoundaryIntersectionBounds_M42939
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

theorem smooth_center_boundary_condition :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structure_morphism_to_spec) →
          boundary_resolution_condition T.structure_morphism_to_spec Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), ideal_morphism_condition π Z →
              ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
                (∀ x ∈ Z.support, ideal_order_at J x = (c : ℕ∞)) →
                  ∀ (J' : X'.IdealSheafData),
                    pullback_ideal_sheaf π Z ^ c * J' = J.comap π →
                      ∀ x' ∈ (pullback_ideal_sheaf π Z).support, ideal_order_at J' x' ≤ (c : ℕ∞) := by
  intro T hT Z h_loc_6603 h_arg_8553 X' π hπ J c blo_104 J' hJ' x' hx'
  have : CharZero T.base := hT.charZero
  have : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := hT.smooth
  have hN : AlgebraicGeometry.IsNoetherian T.scheme := hT.is_noetherian_of_ideal_morphism
  have h_loc_21568 : AlgebraicGeometry.IsLocallyNoetherian T.scheme := inferInstance
  have h_loc_5125 : AlgebraicGeometry.IsLocallyNoetherian X' :=
    locally_noetherian_of_ideal_morphism π Z hπ
  have hsub : (Z.support : Set ↥T.scheme) ⊆ order_at_least_locus J c := by
    intro x hx
    exact (mem_order_at_least_locus J c x).2 (blo_104 x hx).ge
  have hI : J ≤ Z ^ c :=
    ideal_boundary_of_smooth_center T.structure_morphism_to_spec Z J T.boundary h_arg_8553 c hsub
  have h_loc_16458 : J' = controlled_transform π Z J c hπ hI :=
    eq_controlled_transform π Z J c hπ hI J' hJ'
  rw [h_loc_16458]
  refine boundary_transform_local T.base T.structure_morphism_to_spec π Z T.boundary
    h_arg_8553 hπ J c hI x' ?_
  have h1 : π x' ∈ (Z.support : Set ↥T.scheme) :=
    AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_of_mem_support.1
      (by rw [← ideal_sheaf_pullback_eq_comap π Z]; exact hx')
  exact le_of_eq (blo_104 _ h1)

structure SmoothCenterHypotheses : Prop where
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
  monomial : BoundaryIntersectionBound.{u}

theorem SmoothCenterHypotheses_2.gap_bounds_of_smooth_hypotheses (h : SmoothCenterHypotheses.{u}) :
    SmoothCenterHypotheses_2.{u} where
  normalized_gap_basis_bound_2 := smooth_center_boundary_condition
  normalized_gap_condition := h.normalized_gap_condition
  monomial := h.monomial

theorem marked_reduction_certificate_le
    (h : SmoothCenterHypotheses.{u}) (hres : scheme_resolution_property_3.{u})
    (n : ℕ) (A B : scheme_parameter_type.{u})
    (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B) :
    MarkedReductionCertificate (fun d => d ≤ n) ((scheme_data_of_resolution hres).specialization_step A) A :=
  marked_reduction_of_sequence_certificate
    (SmoothCenterHypotheses_2.gap_bounds_of_smooth_hypotheses h) hres n A B hspec

end SchemeGeometry_7

end
