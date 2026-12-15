import Mathlib
import R.SchemeResolutionProperty_M25534
import R.MemOrderAtLeastLocus_M29553
import R.SupportKerClosedImmersion_M19899
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M49707
import R.BoundaryResolutionStep_M24439
import R.ExistsBoundAfterMatrixMap_M56247
import R.IdentityBoundaryCondition_M00602
import R.TowerPositiveMultiplicity_M24137
import R.BoundaryPrefixInvariance_M32825
import R.FiberOrderLocusEqPreimage_M67668
import R.IdealSheafComapLaws_M59391
import R.BoundaryRelationCongrRight_M73741
import R.DistinguishedIdealEq_M74315
import R.IsClosedComponentSubsetLocus_M16020
import R.OrderLeMultOfAdmissible_M85294
import R.AffineChartOfIdealSpan_M50338
import R.BoundaryPullbackConditions_M10522
import R.BoundaryReplacementProperty_M21219
import R.BoundaryStageSpecialization_M40780
import R.BoundaryOpennessCriterion_M48496
import R.BoundarySupportPreimage_M52022
import R.SchemeResolutionData_M40511
import R.SmoothOfIsPullback_M73022
import R.ContDiffClmApplyOfContDiff_M10244
import R.BoundaryStepSpec_M33294
import R.SchemeReductionPrinciples_M51575
import R.FiniteResolutionCriterion_M97002
import R.MapComapId_M86594
import R.BoundaryIdealsEq_M76172
import R.ComapNeTopOfNeTop_M41129
import R.BoundaryResolutionKernel_M20737
import R.NoetherianSchemeCondition_M87560
import R.BoundaryConditionOfIntersectionBounds_M41112
import R.TransformOffExceptionalDivisor_M47901
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.IdealListProperty_M16639
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

private theorem boundary_power_dvd_ideal : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    (∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      ∃ B : T.scheme.IdealSheafData, B * SchemeGeometry.boundary_ideal_sheaf T j hj ^ T.mult = T.ideal := by
  intro T hV _ j hj
  obtain ⟨J, blo_104⟩ := exists_boundary_power_factor T hV j hj
  refine ⟨J, ?_⟩
  rw [mul_comm]
  exact blo_104

private theorem scheme_ideal_property : ideal_order_comap_off_support.{u} := by
  delta ideal_order_comap_off_support
  exact fun T hT X' π Z hπ x' hx' A =>
    transform_off_exceptional_divisor T hT Z X' π hπ x' hx' A

private theorem ideal_sheaf_pullback_laws (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition) :
    SchemeGeometry.IdealSheafPullbackLaws.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact comap_ne_top_of_surjective
  · intro T hV Y q h inst hq m
    exact SchemeGeometry.order_locus_comap T hV Y q h hq m
  · exact SchemeGeometry.is_pullback_subscheme_comap
  · exact SchemeGeometry.smooth_of_is_pullback
  · exact SchemeGeometry.boundary_power_factorization boundary_power_dvd_ideal identity_boundary_condition
  · exact SchemeGeometry.boundary_power_divisibility boundary_power_dvd_ideal
      identity_boundary_condition
  · exact SchemeGeometry.smooth_pullback_criterion h_gt_5

private theorem fiber_ideal_order_laws (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition) :
    FiberIdealOrderLaws.{u} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hV K inst f E' m
    exact fiber_order_locus_eq_preimage T hV K f E' m
  · exact flat_base_field_fiber
  · exact surjective_base_field_fiber
  · exact normalized_basis_boundary_replacement h_gt_5 SchemeOverField.ideal_list_property

private theorem ideal_sheaf_comap_laws : SchemeGeometry.IdealSheafComapLaws.{u} := by
  refine ⟨comap_comap_1, comap_ne_top_of_ne_top, ?_, ?_, ?_, ?_, ?_⟩
  · intro T j hj K inst1 inst2 f E' h_le_5530 hD I₀ E₀ I₀' h_loc_9778 hI hE
    obtain ⟨E'', e, hs, finite_family_of_valuation_bound, h1, h2, h3, h4, h5, abv_100⟩ :=
      SchemeGeometry.boundary_entry_base_change T j hj K f E' h_le_5530 hD I₀ E₀ I₀' h_loc_9778 hI hE
    exact ⟨E'', e, hs, finite_family_of_valuation_bound, h1.symm, h2, h3, h4, h5, abv_100⟩
  · intro T K inst1 inst2 f E'
    exact distinguished_ideal_fiber T K f E'
  · intro T j hj K inst1 inst2 f E' h_loc_14001 h_loc_24431 h_le_5530
    exact SchemeGeometry.base_changed_boundary_relation T j hj K f E' h_loc_14001 h_loc_24431 h_le_5530
  · intro T hV hO j hj K inst1 inst2 f E' h_loc_14001 h_le_5530 h_loc_24431 hV' hpre
    exact SchemeGeometry.boundary_factorization_of_order_bound boundary_power_dvd_ideal identity_boundary_condition T hV
      hO j hj K f E' h_loc_14001.symm h_le_5530 h_loc_24431 hV' hpre
  · intro T hV hO j hj K inst1 inst2 f E' h_loc_14001 h_le_5530 h_loc_24431 hV' hpre
    exact SchemeGeometry.boundary_divisibility_of_order_bound boundary_power_dvd_ideal identity_boundary_condition T hV hO
      j hj K f E' h_loc_14001.symm h_le_5530 h_loc_24431 hV' hpre

private theorem boundary_pullback_conditions : SchemeGeometry.BoundaryPullbackConditions.{u} := by
  refine ⟨?_, ?_⟩
  · intro T hV hO j hj Y h htop
    exact SchemeGeometry.resolution_of_boundary_factorization boundary_power_dvd_ideal
      identity_boundary_condition T hV hO j hj Y h htop
  · intro T hV j hj Y h htop
    exact SchemeGeometry.boundary_step_of_factorization boundary_power_dvd_ideal
      identity_boundary_condition T hV j hj Y h htop

private theorem boundary_openness_criterion (hres : scheme_resolution_property_3.{u}) :
    BoundaryOpennessCriterion hres noetherian_scheme_condition := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hV j hj
    exact SchemeGeometry.boundary_support_preimage T j hj
      (SchemeGeometry.normalized_boundary_condition T hV j hj)
  · intro T inst j hj s hpr uniform_intermediate_valuation_condition_1
    exact SchemeGeometry.boundary_specialization_of_step hres noetherian_scheme_condition T j hj s hpr uniform_intermediate_valuation_condition_1
  · intro T inst j hj hb s hpr uniform_intermediate_valuation_condition_1
    exact SchemeGeometry.boundary_resolution_kernel hres noetherian_scheme_condition T j hj hb s hpr
      uniform_intermediate_valuation_condition_1
  · intro T hV j hj S
    exact SchemeGeometry.initial_boundary_comap T hV j hj S
  · intro T inst j hj s hpr uniform_intermediate_valuation_condition_1 t ht
    exact SchemeGeometry.resolve_boundary_specialization hres noetherian_scheme_condition T j hj s hpr
      uniform_intermediate_valuation_condition_1 t ht
  · intro T inst j hj hb s hpr uniform_intermediate_valuation_condition_1 t ht
    exact SchemeGeometry.resolve_fixed_boundary_specialization hres noetherian_scheme_condition T j hj hb s
      hpr uniform_intermediate_valuation_condition_1 t ht
  · intro T hV
    exact SchemeGeometry.one_le_multiplicity T hV
  · intro T hV h_mem_1786 h_loc_16078 j hj hpre hei_109 inst s hpr uniform_intermediate_valuation_condition_1 t ht
    exact SchemeGeometry.admissible_boundary_stage hres noetherian_scheme_condition T hV
      h_mem_1786 h_loc_16078 j hj hpre hei_109 s hpr uniform_intermediate_valuation_condition_1 t ht
  · intro T hV h_mem_1786 h_loc_16078 j hj eva_108 hb hei_109 inst s hpr uniform_intermediate_valuation_condition_1 t ht
    exact SchemeGeometry.boundary_stage_of_order_bound hres noetherian_scheme_condition
      scheme_ideal_property T hV h_mem_1786 j hj hb hei_109 s hpr uniform_intermediate_valuation_condition_1
      (fun t _ => SchemeGeometry.boundary_replacement_property hres
        noetherian_scheme_condition T j hj (SchemeGeometry.boundary_ideal T j hj)
        (SchemeGeometry.boundary_at_index T j hj) s hpr t) t ht
  · intro T inst j hj s hpr uniform_intermediate_valuation_condition_1 t
    exact SchemeGeometry.boundary_tower_specialization hres noetherian_scheme_condition T j hj s hpr uniform_intermediate_valuation_condition_1 t
  · intro T inst j hj hb s hpr uniform_intermediate_valuation_condition_1 t
    exact SchemeGeometry.fixed_boundary_tower_specialization hres noetherian_scheme_condition T j hj hb s hpr uniform_intermediate_valuation_condition_1 t
  · intro X Y f inst I
    exact ker_support_comp_subset I.subschemeι f
  · intro T hV j hj
    exact SchemeGeometry.support_subset_boundary T j hj

private theorem boundary_resolution_conditions (hres : scheme_resolution_property_3.{u}) :
    BoundaryResolutionConditions hres noetherian_scheme_condition :=
  (finite_resolution_criterion hres noetherian_scheme_condition).boundary_resolution_of_finite_criterion

theorem boundary_step_of_resolution (hres : scheme_resolution_property_3.{u}) :
    SchemeGeometry.BoundaryResolutionStep hres := by
  have h_loc_9143 := boundary_resolution_conditions hres
  have h_gt_5 := h_loc_9143.toWittCoordinateRelations
  refine
    { scheme_with_ideal_condition_1 := ?_
      baseChange := ideal_sheaf_pullback_laws hres h_gt_5
      morphism_instance_eq := ⟨fun X Y f hf => by have := hf; infer_instance⟩
      ideal_geometry_eq := boundary_pullback_conditions
      explicit_local_height_inequalities := fiber_ideal_order_laws hres h_gt_5
      scheme_resolution_data := SchemeGeometry.scheme_resolution_data
      ideal_sheaf_theorem_eq := ideal_sheaf_comap_laws
      core := h_loc_9143
      restricted_ideal_eq := boundary_openness_criterion hres }
  intro L j T hV hj Y q h inst hq E' hV' eva_108 hempty B' hB'
  exact SchemeSection.smooth_scheme_base_change hres L j T hV hj Y q h hq E' hV'
    eva_108 hempty B' hB'

theorem reduction_principles_of_resolution (hres : scheme_resolution_property_3.{u}) :
    SchemeReductionPrinciples hres noetherian_scheme_condition :=
  (boundary_step_of_resolution hres).toWittCoordinateRelations

theorem iterate_boundary_base_change (hres : scheme_resolution_property_3.{u}) :
    ∀ (n : ℕ) (L O : scheme_parameter_type.{u}),
      MarkedReductionCertificate (fun d => d < n) L O →
      ∀ (j : ℕ),
        BoundaryBaseChangeCompatibility (fun d => d ≤ n) j ((scheme_data_of_resolution hres).iterate_scheme_data L j) L :=
  marked_reduction_transfer hres (boundary_step_of_resolution hres)

theorem iterate_resolution_compatible (hres : scheme_resolution_property_3.{u}) :
    ∀ (n : ℕ) (L O : scheme_parameter_type.{u}),
      MarkedReductionCertificate (fun d => d < n) L O →
      IdealSheafShiftPrinciple (fun d => d ≤ n) fun j => (scheme_data_of_resolution hres).iterate_scheme_data L j :=
  marked_reduction_comparison hres (boundary_step_of_resolution hres)

end SchemeGeometry_7
