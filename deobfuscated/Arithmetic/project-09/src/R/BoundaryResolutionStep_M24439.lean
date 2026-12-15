import Mathlib
import R.SchemeResolutionProperty_M25534
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M49707
import R.ExistsBoundAfterMatrixMap_M56247
import R.BoundaryPrefixInvariance_M32825
import R.IdealSheafComapLaws_M59391
import R.CompatibleOfLengthZero_M74160
import R.BoundaryPullbackConditions_M10522
import R.CompatibleOfCenterTowers_M49311
import R.PowerSeriesLiftStep_M05604
import R.BoundaryOpennessCriterion_M48496
import R.MapComapId_M17065
import R.MarkedReductionSuccessor_M25829
import R.CompatibleTowerOfCenters_M23342
import R.BoundaryStepSpec_M33294
import R.SchemeReductionPrinciples_M51575
import R.NoetherianSchemeCondition_M87560
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemeGeometry

structure BoundaryResolutionStep (hres : scheme_resolution_property_3.{u}) : Prop where
  scheme_with_ideal_condition_1 :
    ∀ (L : scheme_parameter_type.{u}) (j : ℕ) (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      j < T.boundary.length →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h],
        h ≫ T.structure_morphism_to_spec = q →
        ∀ (E' : List Y.IdealSheafData),
          ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing →
          (order_at_least_locus T.ideal T.mult).Nonempty →
          order_at_least_locus ((T.pullback_scheme_data Y q h).with_boundary E').ideal T.mult = ∅ →
          ∀ (B' : BlowupSequence_1 Y), B'.length = 0 →
            compatible_blowup_sequences h B' (((scheme_data_of_resolution hres).iterate_scheme_data L j T).toBlowupSequence_1)
  baseChange : IdealSheafPullbackLaws.{u}
  morphism_instance_eq : SmoothFlatness.{u}
  ideal_geometry_eq : BoundaryPullbackConditions.{u}
  explicit_local_height_inequalities : FiberIdealOrderLaws.{u}
  scheme_resolution_data : SchemeIdealListLaws.{u}
  ideal_sheaf_theorem_eq : IdealSheafComapLaws.{u}
  core : BoundaryResolutionConditions hres noetherian_scheme_condition
  restricted_ideal_eq : BoundaryOpennessCriterion hres noetherian_scheme_condition

theorem BoundaryResolutionStep.toWittCoordinateRelations {hres : scheme_resolution_property_3.{u}}
    (combine_arithmetic_bounds : BoundaryResolutionStep hres) :
    SchemeReductionPrinciples hres noetherian_scheme_condition :=
  combine_arithmetic_bounds.core.toWittCoordinateRelations

theorem BoundaryResolutionStep.boundary_pullback_resolution {hres : scheme_resolution_property_3.{u}}
    (combine_arithmetic_bounds : BoundaryResolutionStep hres) (L : scheme_parameter_type.{u}) (j : ℕ) :
    BoundaryPullbackResolution hres L j :=
  smooth_boundary_pullback hres L j
    (fun T hV hj Y q h _ hq E' hV' hcs hcs' B' hB' =>
      combine_arithmetic_bounds.scheme_with_ideal_condition_1 L j T hV hj Y q h hq E' hV' hcs hcs' B' hB')

theorem BoundaryResolutionStep.boundary_estimate_of_admissible {hres : scheme_resolution_property_3.{u}}
    (combine_arithmetic_bounds : BoundaryResolutionStep hres) (n : ℕ) (L O : scheme_parameter_type.{u})
    (_hL : MarkedReductionCertificate (fun d => d < n) L O) :
    ∀ (j : ℕ) (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hj : j < T.boundary.length),
      T.dim ≤ n → T.admissible_scheme_with_ideal → T.finite_type_ideal_condition hV.membership_eq →
      (order_at_least_locus T.ideal T.mult).Nonempty → boundary_component_condition hres L j T hV hj := by
  intro j T hV hj h_arg_1931 hO hD hcs
  have : AlgebraicGeometry.IsNoetherian T.scheme := scheme_noetherian T hV
  have h := boundary_component_of_normalized_gap_basis hres combine_arithmetic_bounds.toWittCoordinateRelations L j T hV hj hO hD hcs.ne_empty
  rcases h with ⟨int_109, hpr, uniform_intermediate_valuation_condition_1, exists_square_parameter_configuration⟩ | ⟨int_109, hb, hpr, uniform_intermediate_valuation_condition_1, exists_square_parameter_configuration⟩
  · exact Or.inl ⟨int_109, hpr, uniform_intermediate_valuation_condition_1, exists_square_parameter_configuration uniform_intermediate_valuation_condition_1⟩
  · exact Or.inr ⟨int_109, hb, hpr, uniform_intermediate_valuation_condition_1, exists_square_parameter_configuration uniform_intermediate_valuation_condition_1⟩

end SchemeGeometry

private theorem boundary_reduction_of_certificate
    (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (hbc : SchemeGeometry.IdealSheafPullbackLaws.{u}) (n : ℕ) (L O : scheme_parameter_type.{u})
    (hL : MarkedReductionCertificate (fun d => d < n) L O) (j : ℕ) :
    SchemeGeometry.BoundaryOrderInduction n L j := by
  constructor
  · intro T hV hdim hO h_loc_16078 hj hcs Y q h _ _ hq E' h_loc_14001 h_loc_24431 hV' h_le_52 h_loc_12522 h_loc_14862 h_le_5530 hcs' int_109 hZ'
    exact SchemeGeometry.normalized_gap_basis_induction hres h_gt_5 n L O hL j hbc T hV hdim hO h_loc_16078
      hj hcs Y q h hq E' h_loc_14001 h_loc_24431 hV' h_le_52 h_loc_12522 h_loc_14862 h_le_5530 hcs' int_109 hZ'
  · intro T hV hdim hO h_loc_16078 hj hcs Y q h _ _ hq E' h_loc_14001 h_loc_24431 hV' h_le_52 h_loc_12522 h_loc_14862 h_le_5530 hcs' int_109 hZ'
    exact SchemeGeometry.normalized_gap_basis_step hres h_gt_5 n L O hL j hbc T hV hdim hO h_loc_16078
      hj hcs Y q h hq E' h_loc_14001 h_loc_24431 hV' h_le_52 h_loc_12522 h_loc_14862 h_le_5530 hcs' int_109 hZ'

theorem marked_reduction_transfer
    (hres : scheme_resolution_property_3.{u})
    (combine_arithmetic_bounds : SchemeGeometry.BoundaryResolutionStep hres) :
    ∀ (n : ℕ) (L O : scheme_parameter_type.{u}),
      MarkedReductionCertificate (fun d => d < n) L O →
      ∀ (j : ℕ),
        BoundaryBaseChangeCompatibility (fun d => d ≤ n) j ((scheme_data_of_resolution hres).iterate_scheme_data L j) L := by
  intro n L O hL j
  have h_loc_6450 : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hj : j < T.boundary.length),
      T.dim ≤ n → T.admissible_scheme_with_ideal → T.finite_type_ideal_condition hV.membership_eq →
      (order_at_least_locus T.ideal T.mult).Nonempty → SchemeGeometry.boundary_component_condition hres L j T hV hj :=
    fun T hV hj hdim hO h_loc_16078 hcs => combine_arithmetic_bounds.boundary_estimate_of_admissible n L O hL j T hV hj hdim hO h_loc_16078 hcs
  have h_loc_12068 : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hj : j < T.boundary.length),
      T.dim ≤ n → T.admissible_scheme_with_ideal → T.finite_type_ideal_condition hV.membership_eq →
      order_at_least_locus T.ideal T.mult ≠ ∅ → SchemeGeometry.boundary_component_condition hres L j T hV hj :=
    fun T hV hj hdim hO h_loc_16078 hcs =>
      h_loc_6450 T hV hj hdim hO h_loc_16078 (Set.nonempty_iff_ne_empty.mpr hcs)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hV hdim hO h_loc_16078 hj K _ _ f E' h_loc_14001 h_loc_24431 hV' h_le_52 h_loc_12522 h_loc_14862 h_le_5530
    have h_lt_114 : j < E'.length := h_le_5530
    exact SchemeGeometry.marked_reduction_comap hres combine_arithmetic_bounds.toWittCoordinateRelations combine_arithmetic_bounds.baseChange
      combine_arithmetic_bounds.explicit_local_height_inequalities combine_arithmetic_bounds.ideal_sheaf_theorem_eq n L O hL j h_loc_12068 T hV hdim hO h_loc_16078 hj K f E' h_loc_14001 h_loc_24431
      hV' h_le_52 h_loc_12522 h_loc_14862 h_lt_114
  · intro T hV hdim hO h_loc_16078 hj K _ _ f E' h_loc_14001 h_loc_24431 hV' h_le_52 h_loc_12522 h_loc_14862 h_le_5530
    have h_lt_114 : j < E'.length := h_le_5530
    exact SchemeGeometry.marked_reduction_compatibility hres combine_arithmetic_bounds.toWittCoordinateRelations
      combine_arithmetic_bounds.baseChange combine_arithmetic_bounds.explicit_local_height_inequalities combine_arithmetic_bounds.ideal_sheaf_theorem_eq n L O hL j h_loc_12068 T hV hdim hO h_loc_16078 hj K f E'
      h_loc_14001 h_loc_24431 hV' h_le_52 h_loc_12522 h_loc_14862 h_lt_114
  · intro T hV hdim hO h_loc_16078 hj i hi x
    exact boundary_entry_specialization hres combine_arithmetic_bounds.toWittCoordinateRelations n L j T hV hdim hO h_loc_16078 hj i hi x
  · intro T hV hdim hO h_loc_16078 hj i hi
    exact normalized_gap_basis_reduction hres combine_arithmetic_bounds.toWittCoordinateRelations n L O hL j T hV hdim hO h_loc_16078
      hj i hi
  · intro T hV hdim hO h_loc_16078 hj hm J h_mem_788 h_arg_4233 has_fderiv_at_im_of_has_deriv_at
    exact admissible_dimension_bound hres combine_arithmetic_bounds.toWittCoordinateRelations n L O hL j T hV hdim hO
      (fun _ => h_loc_16078) hj hm J h_mem_788 h_arg_4233 has_fderiv_at_im_of_has_deriv_at
  · intro T hV hdim hO h_loc_16078 hj
    obtain ⟨D, b, h1, h2, h3, h4, h5, abv_100, h7⟩ :=
      marked_reduction_of_principles hres combine_arithmetic_bounds.toWittCoordinateRelations combine_arithmetic_bounds.restricted_ideal_eq n L O hL j T hV hdim hO
        h_loc_16078 hj
    refine ⟨D, b, h1, h2, h3, h4, ?_, abv_100, ?_⟩
    · intro t ht hb
      exact h5 t ht (fun hbt h0 => hb ⟨hbt, h0⟩)
    · intro t ht hb
      exact h7 t ht (fun hbt h0 => hb ⟨hbt, h0⟩)
  · intro T hV hdim hO h_loc_16078 hj Y q h _ hq E' h_loc_14001 h_loc_24431 hV' h_le_52 h_loc_12522 h_loc_14862 h_le_5530
    have h_lt_114 : j < E'.length := h_le_5530
    exact SchemeGeometry.resolution_of_boundary_order_bound hres combine_arithmetic_bounds.toWittCoordinateRelations combine_arithmetic_bounds.baseChange
      combine_arithmetic_bounds.morphism_instance_eq n L j (combine_arithmetic_bounds.boundary_pullback_resolution L j)
      (boundary_pullback_of_ideal_laws hres combine_arithmetic_bounds.toWittCoordinateRelations combine_arithmetic_bounds.baseChange
        combine_arithmetic_bounds.ideal_geometry_eq n L O hL j)
      h_loc_6450 T hV hdim hO h_loc_16078 hj Y q h hq E' h_loc_14001 h_loc_24431 hV' h_le_52 h_loc_12522 h_loc_14862 h_lt_114
  · intro T hV hdim hO h_loc_16078 hj Y q h _ _ hq E' h_loc_14001 h_loc_24431 hV' h_le_52 h_loc_12522 h_loc_14862 h_le_5530
    have h_lt_114 : j < E'.length := h_le_5530
    exact SchemeGeometry.boundary_index_reduction hres combine_arithmetic_bounds.toWittCoordinateRelations combine_arithmetic_bounds.baseChange
      combine_arithmetic_bounds.morphism_instance_eq n L j
      (boundary_reduction_of_certificate hres combine_arithmetic_bounds.toWittCoordinateRelations combine_arithmetic_bounds.baseChange n L O hL j)
      h_loc_6450 T hV hdim hO h_loc_16078 hj Y q h hq E' h_loc_14001 h_loc_24431 hV' h_le_52 h_loc_12522 h_loc_14862 h_lt_114
  · intro T hV hdim hO h_loc_16078 hj hcs
    exact resolution_at_boundary_component hres n L j T hV hdim hO h_loc_16078 hj hcs

theorem marked_reduction_comparison
    (hres : scheme_resolution_property_3.{u})
    (combine_arithmetic_bounds : SchemeGeometry.BoundaryResolutionStep hres) :
    ∀ (n : ℕ) (L O : scheme_parameter_type.{u}),
      MarkedReductionCertificate (fun d => d < n) L O →
      IdealSheafShiftPrinciple (fun d => d ≤ n) fun j => (scheme_data_of_resolution hres).iterate_scheme_data L j :=
  fun n L O hL =>
    marked_reduction_induction hres combine_arithmetic_bounds.toWittCoordinateRelations combine_arithmetic_bounds.baseChange combine_arithmetic_bounds.scheme_resolution_data
      n L O hL (combine_arithmetic_bounds.boundary_estimate_of_admissible n L O hL)

end SchemeGeometry_7

end
