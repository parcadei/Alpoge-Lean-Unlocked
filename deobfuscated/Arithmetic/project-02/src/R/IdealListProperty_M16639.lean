import Mathlib
import R.SchemeResolutionProperty_M25534
import R.TransitionIsBlowup_M98547
import R.StalkDimOpenImmersion_M26566
import R.EtaleCoordinateChart_M97060
import R.TransformListTopCons_M72361
import R.StableUnderBaseChangedEndomorphism_M91027
import R.CoeIrreducibleClosedImage_M89387
import R.SchemeIdealPrinciple_M07460
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

private theorem scheme_complexity_iso_1 {X Y : Scheme.{u}} (e : X ≅ Y) :
    scheme_complexity X = scheme_complexity Y := by
  have f : ↥X ≃ₜ ↥Y := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)
  rw [scheme_complexity_eq, scheme_complexity_eq, krull_dim_eq_of_homeomorph f]

theorem scheme_center_condition_1 : scheme_comparison_property.{u} := by
  intro T hT s i
  induction i with
  | zero =>
      intro _
      exact le_of_eq (scheme_complexity_iso_1 s.toBlowupSequence_1.isoZero)
  | succ n ih =>
      intro hi
      have hlt : n < s.toBlowupSequence_1.length := hi
      have hn : n ≤ s.toBlowupSequence_1.length := Nat.le_of_lt hlt
      have hvalid := SchemeOverField.theta_value_entry_nonvanishing.hom_congruence_of_trace_nondegenerate scheme_ideal_principle hT s n hn
      have hft : AlgebraicGeometry.LocallyOfFiniteType (s.boundary_structure_morphism n) :=
        hvalid.membership_eq
      have hqc : AlgebraicGeometry.QuasiCompact (s.boundary_structure_morphism n) :=
        hvalid.quasi_compact
      have h_loc_23664 : boundary_resolution_condition (s.boundary_structure_morphism n) (s.toBlowupSequence_1.center n) (s.boundary n) := by
        rw [IdealBoundarySequence.boundary_structure_map_eq]
        exact s.boundary_open_subscheme_property n hlt
      have hb : scheme_complexity (s.toBlowupSequence_1.extend_by_product (n + 1)) ≤ scheme_complexity (s.toBlowupSequence_1.extend_by_product n) :=
        boundary_transform_quasi_compact (s.boundary_structure_morphism n) (s.toBlowupSequence_1.transition_map n)
          (s.toBlowupSequence_1.center n) (s.boundary n) h_loc_23664
          (s.toBlowupSequence_1.transition_is_blowup n hlt)
      exact le_trans hb (ih hn)

private theorem transform_sheaves_eq_transform_list {X : Scheme.{u}} (E : List X.IdealSheafData) :
    SchemeOverField.transform_ideal_sheaves E = transform_ideal_list E := by
  unfold SchemeOverField.transform_ideal_sheaves transform_ideal_list
  apply List.filter_congr
  intro D _
  simp

namespace SchemeOverField

theorem ideal_list_property : SchemeOverField.boundary_transform_property.{u} := by
  intro T E hV h_loc_5482
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := hV.smooth
  have h : transform_ideal_list T.boundary = transform_ideal_list E := by
    rw [← transform_sheaves_eq_transform_list, ← transform_sheaves_eq_transform_list]
    exact (SchemeOverField.boundary_relation_iff_transform_eq T.boundary E).mp h_loc_5482
  exact ⟨hV.charZero, hV.membership_eq, hV.sheaf_membership_identity, hV.one_le_mult,
    hV.quasi_compact, hV.smooth,
    ideal_sheaves_over_field_of_transform_eq T.structure_morphism_to_spec T.boundary E h hV.scheme_compatibility⟩

end SchemeOverField

end SchemeGeometry_7

end
