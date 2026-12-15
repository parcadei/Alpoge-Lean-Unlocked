import Mathlib
import R.SchemeResolutionProperty_M25534
import R.EtaleCoordinateChart_M97060
import R.PrimeIdealOfMap_M33914
import R.MemOrderAtLeastLocus_M29553
import R.LocallyNoetherianOfSmooth_M19112
import R.MatrixMeasureMulLe_M80962
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ResolutionClosedImmersionPullback_M73975
import R.ExistsBoundAfterMatrixMap_M56247
import R.IdentityBoundaryCondition_M00602
import R.BoundaryGetComap_M00479
import R.BoundaryIdealSheafEqTopOfMultEqOne_M66775
import R.IsClosedComponentSubsetLocus_M16020
import R.BoundarySpecializationOfResolution_M43961
import R.BoundarySupportPreimage_M52022
import R.CompatibleTowerOfCenters_M23342
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeReductionPrinciples_M51575
import R.FiniteResolutionCriterion_M97002
import R.BoundaryIdealsEq_M76172
import R.MemSupportOfMemComapSupport_M31421
import R.EventuallySiegelFamilyEstimate_M65616
import R.BoundaryComponentResolution_M19742
import R.BoundaryResolutionData_M68970
import R.MapComapId_M88980
import R.TowerAmbientEmbedding_M28606
import R.SchemeTowerOver_M88987
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

private theorem distinguished_ideal_eq_1 (T : SchemeOverField.{u}) :
    SchemeGeometry.distinguished_ideal T = T.ideal := by
  show T.ideal.comap (CategoryTheory.CategoryStruct.id T.scheme) = T.ideal
  exact Scheme.IdealSheafData.comap_id _

private theorem order_le_mult_of_admissible (T : SchemeOverField.{u}) (h_mem_1786 : T.admissible_scheme_with_ideal) :
    ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞) := h_mem_1786

private theorem ideal_sheaf_order_of_finite_type (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing)
    (h_loc_16078 : T.finite_type_ideal_condition hV.membership_eq) :
    ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec],
      ideal_sheaf_order_condition T.base T.structure_morphism_to_spec T.ideal T.mult := by
  intro _
  exact h_loc_16078

private theorem normalized_basis_membership (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (hlift : boundary_resolution_condition_2.{u})
    (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (h_loc_16078 : T.finite_type_ideal_condition hV.membership_eq)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    [AlgebraicGeometry.Smooth T.structure_morphism_to_spec]
    [AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec]
    [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (h_arg_5015 : (SchemeGeometry.boundary_stage_1 T j hj).theta_value_entry_nonvanishing)
    (s : (SchemeGeometry.boundary_stage_1 T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).admissible_scheme_tower) :
    SchemeGeometry.BoundaryResolutionData hres hno T j hj (SchemeGeometry.distinguished_ideal T)
      (SchemeGeometry.boundary_ideals T) s hpr s.length := by
  have h_loc_8994 : ideal_sheaf_order_condition T.base T.structure_morphism_to_spec (SchemeGeometry.distinguished_ideal T) T.mult := by
    rw [distinguished_ideal_eq_1]
    exact h_loc_16078
  have h_loc_16118 : ideal_sheaves_over_field T.structure_morphism_to_spec (SchemeGeometry.boundary_ideals T) := by
    rw [SchemeGeometry.boundary_ideals_eq]
    exact hV.scheme_compatibility
  have h_le_5530 : j < (SchemeGeometry.boundary_ideals T).length := by
    rw [SchemeGeometry.boundary_ideals_eq]
    exact hj
  have h_loc_13102 : (SchemeGeometry.boundary_ideals T)[j]'h_le_5530 = T.boundary[j]'hj := by
    simp [SchemeGeometry.boundary_ideals_eq T]
  have hlen : ((SchemeGeometry.boundary_ideals T).eraseIdx j).length = T.boundary.length - 1 := by
    rw [SchemeGeometry.boundary_ideals_eq]
    simp [List.length_eraseIdx, hj]
  have h_loc_22376 : List.take (T.boundary.length - 1) ((SchemeGeometry.boundary_ideals T).eraseIdx j)
      = (SchemeGeometry.boundary_ideals T).eraseIdx j := by
    rw [← hlen, List.take_length]
  exact SchemeGeometry.resolve_boundary_component hres hno T j hj (SchemeGeometry.distinguished_ideal T)
    (SchemeGeometry.boundary_ideals T) s hpr h_loc_8994 hV.one_le_mult h_arg_5015 hlift h_loc_16118 h_le_5530 h_loc_13102
    h_loc_22376 s.length le_rfl

theorem finite_resolution_criterion (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) : FiniteResolutionCriterion hres hno := by
  have hlift : boundary_resolution_condition_2.{u} := boundary_cons_restrict
  exact
    { normalized_basis_local_condition := by
        intro T hV h_mem_1786 h_loc_16078 j hj int_109 h_arg_5015 inst s hpr
        have := inst
        exact SchemeGeometry.marked_ideal_order_bound hres hno hlift T hV
          (order_le_mult_of_admissible T h_mem_1786) (ideal_sheaf_order_of_finite_type T hV h_loc_16078) j hj int_109 h_arg_5015 s hpr
      normalized_basis_ideal_condition := by
        intro T hV h_mem_1786 h_loc_16078 j hj int_109 hb h_arg_5015 inst s hpr
        have := inst
        exact SchemeGeometry.resolution_of_order_bound hres hno hlift T hV
          (order_le_mult_of_admissible T h_mem_1786) (ideal_sheaf_order_of_finite_type T hV h_loc_16078) j hj int_109 hb h_arg_5015
          s hpr
          (boundary_subscheme_smooth T hV j hj)
          (boundary_condition_of_normalized_gap_basis T hV j hj)
          (boundary_support_subset_order_locus T hV j hj)
          (exists_boundary_power_factor T hV j hj)
          (SchemeGeometry.boundary_support_preimage T j hj
            (SchemeGeometry.normalized_boundary_condition T hV j hj))
      normalized_gap_basis_criterion_1 := by
        intro T hV h_mem_1786 h_loc_16078 j hj int_109
        exact SchemeGeometry.boundary_stage_normalized T hV h_mem_1786 h_loc_16078 j hj int_109
      normalized_basis_chart_condition := by
        intro T hV h_mem_1786 h_loc_16078 j hj int_109 h_arg_5015 inst s hpr i hi x
        have := inst
        have := hV.charZero
        have := hV.smooth
        exact tower_conditions_initial_ideal T.base T.structure_morphism_to_spec T.ideal T.mult T.boundary
          (SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.distinguished_ideal T)
            (SchemeGeometry.boundary_ideals T) s hpr)
          (SchemeGeometry.marked_ideal_order_bound hres hno hlift T hV
            (order_le_mult_of_admissible T h_mem_1786) (ideal_sheaf_order_of_finite_type T hV h_loc_16078) j hj int_109 h_arg_5015
            s hpr)
          (order_le_mult_of_admissible T h_mem_1786) i
          (by rw [SchemeGeometry.replace_boundary_sequence_1]; exact hi) x
      normalized_basis_boundary_condition := by
        intro T hV h_mem_1786 h_loc_16078 j hj int_109 hb h_arg_5015 inst s hpr i hi x
        have := inst
        have := hV.charZero
        have := hV.smooth
        exact tower_conditions_initial_ideal T.base T.structure_morphism_to_spec T.ideal T.mult T.boundary
          (SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
            (SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.boundary_ideal T j hj)
              (SchemeGeometry.boundary_at_index T j hj) s hpr))
          (SchemeGeometry.resolution_of_order_bound hres hno hlift T hV
            (order_le_mult_of_admissible T h_mem_1786) (ideal_sheaf_order_of_finite_type T hV h_loc_16078) j hj int_109 hb h_arg_5015
            s hpr
            (boundary_subscheme_smooth T hV j hj)
            (boundary_condition_of_normalized_gap_basis T hV j hj)
            (boundary_support_subset_order_locus T hV j hj)
            (exists_boundary_power_factor T hV j hj)
            (SchemeGeometry.boundary_support_preimage T j hj
              (SchemeGeometry.normalized_boundary_condition T hV j hj)))
          (order_le_mult_of_admissible T h_mem_1786) i
          (by rw [SchemeTowerOver.extend_tower_length, SchemeGeometry.replace_boundary_sequence_1]; exact hi) x
      boundary_specialization_of_resolution := by
        intro T hV h_mem_1786 h_loc_16078 j hj int_109 h_arg_5015 inst s hpr hempty
        have := inst
        have := hV.charZero
        have := hV.smooth
        have := hV.membership_eq
        have h_loc_4811 := normalized_basis_membership hres hno hlift T hV h_loc_16078 j hj h_arg_5015 s hpr
        exact SchemeGeometry.boundary_specialization_of_resolution hres hno T j hj s hpr
          (fun i hi => h_loc_4811.boundary_resolution_of_smooth i hi) hempty
      boundary_identity_of_resolution := by
        intro T hV h_mem_1786 h_loc_16078 j hj int_109 hb h_arg_5015 inst s hpr hempty
        have := inst
        have := hV.charZero
        have := hV.smooth
        have := hV.membership_eq
        obtain ⟨U₀, hU, hsupp, h_arg_7686, hinv⟩ :=
          SchemeGeometry.resolution_of_bounded_order hres hno hlift T hV
            (order_le_mult_of_admissible T h_mem_1786) (ideal_sheaf_order_of_finite_type T hV h_loc_16078) j hj int_109 hb h_arg_5015
            s hpr
            (boundary_subscheme_smooth T hV j hj)
            (boundary_condition_of_normalized_gap_basis T hV j hj)
            (boundary_support_subset_order_locus T hV j hj)
            (exists_boundary_power_factor T hV j hj)
            (SchemeGeometry.boundary_support_preimage T j hj
              (SchemeGeometry.normalized_boundary_condition T hV j hj))
        exact SchemeGeometry.boundary_identity_of_resolution hres hno T j hj hb s hpr
          (fun i hi => (hinv s.length le_rfl).boundary_resolution_of_smooth i hi)
          (SchemeGeometry.resolution_boundary_sequence hres hno T j hj hb s hpr) hempty
      boundary_substitution_of_mult_one := by
        intro X Y S S' σ σ' φ ψ _ _ _ _ _ hsq d d' hc hc' hpb
        exact resolution_closed_immersion_compatibility hres hno σ σ' φ ψ hsq d d' hc hc' hpb
      scheme_morphism_compatibility := by
        intro X Y S S' σ σ' φ ψ _ _ _ _ _ hsq d d' hc hc' hpb
        exact resolution_closed_immersion_pullback hres hno σ σ' φ ψ hsq d d' hc hc' hpb
      normalized_basis_order_condition := by
        intro T hV h_mem_1786 h_loc_16078 j hj int_109 h_arg_5015 inst s hpr i hi
        have := inst
        exact SchemeGeometry.normalized_ideal_order_bound hres hno hlift T hV
          (order_le_mult_of_admissible T h_mem_1786) (ideal_sheaf_order_of_finite_type T hV h_loc_16078) j hj int_109 h_arg_5015
          s hpr i hi
      normalized_basis_global_condition := by
        intro T hV h_mem_1786 h_loc_16078 j hj int_109 hb h_arg_5015 inst s hpr i hi
        have := inst
        exact SchemeGeometry.normalized_basis_order_condition_1 hres hno hlift T hV
          (order_le_mult_of_admissible T h_mem_1786) (ideal_sheaf_order_of_finite_type T hV h_loc_16078) j hj int_109 hb h_arg_5015
          s hpr
          (boundary_subscheme_smooth T hV j hj)
          (boundary_condition_of_normalized_gap_basis T hV j hj)
          (boundary_support_subset_order_locus T hV j hj)
          (exists_boundary_power_factor T hV j hj)
          (SchemeGeometry.boundary_support_preimage T j hj
            (SchemeGeometry.normalized_boundary_condition T hV j hj))
          i hi
      of_normalized_gap_basis := by
        intro T hV L _ _ f hV' j hj hj'
        exact boundary_ideal_base_change T hV L f hV' j hj hj'
      normalized_gap_condition_2 := by
        intro T hV Y q h _ hq hV' j hj hj'
        exact boundary_basis_of_pullback T hV Y q h hq hV' j hj hj'
      boundary_ideal_sheaf_eq_top_of_mult_eq_one := by
        intro T hV j hj J hm hei_109 h_loc_12400
        exact SchemeGeometry.boundary_ideal_sheaf_eq_top_of_mult_eq_one T hV j hj J hm hei_109 h_loc_12400 }

end SchemeGeometry_7

end
