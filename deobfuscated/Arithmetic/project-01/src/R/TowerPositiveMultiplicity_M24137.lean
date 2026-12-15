import Mathlib
import R.SchemeResolutionProperty_M25534
import R.TransitionIsBlowup_M98547
import R.IdealSheafPullbackEqComap_M66304
import R.LaurentCoefficientBound_M09965
import R.EtaleCoordinateChart_M97060
import R.IdealBoundaryOfSmoothCenter_M97966
import R.BlowupBoundaryTransform_M78106
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.FiniteBlowupSequenceOfRelation_M78985
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M49707
import R.NoetherianSchemeCondition_M87560
import R.ResolutionBoundsOfHypotheses_M30118
import R.LintegralWeightedMeasureLe_M77298
import R.ExistsPrimeLeOfDerivativeDetNotMem_M16430
import R.TowerOfCentersLength_M04346
import R.IntegralLieBracketBasis_M20838
import R.SchemeTowerOver_M88987
import R.SchemeIdealPrinciple_M07460
import R.EventuallySiegelFamilyEstimate_M47355
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemeSection

private theorem tower_positive_multiplicity {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : IdealBoundarySequence p I m E) (hm : 1 ≤ m)
    (eval2_smul_of_is_homogeneous : ∀ i, i ≤ s.length → AlgebraicGeometry.Smooth (IdealBoundarySequence.boundary_structure_morphism s i))
    (hno : ∀ i, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.extend_by_product i))
    (i : ℕ) (hi : i < s.length) (z : s.extend_by_product (i + 1))
    (hz : z ∈ order_at_least_locus (s.ideal (i + 1)) m) :
    (s.transition_map i) z ∈ order_at_least_locus (s.ideal i) m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos hm).symm⟩
  have := eval2_smul_of_is_homogeneous i hi.le
  have := hno (i + 1) hi
  have h_loc_23664 : boundary_resolution_condition (IdealBoundarySequence.boundary_structure_morphism s i) (s.center i) (s.boundary i) := by
    rw [IdealBoundarySequence.boundary_structure_map_eq]
    exact s.boundary_open_subscheme_property i hi
  have h_loc_11950 : (↑(s.center i).support : Set (s.extend_by_product i)) ⊆ order_at_least_locus (s.ideal i) n :=
    (s.invariant_boundary_lt_eq i hi).trans
      (order_locus_antitone (s.ideal i) (Nat.le_succ n))
  have hI : s.ideal i ≤ s.center i ^ n :=
    ideal_boundary_of_smooth_center (IdealBoundarySequence.boundary_structure_morphism s i) (s.center i) (s.ideal i)
      (s.boundary i) h_loc_23664 n h_loc_11950
  have hpb : ideal_morphism_condition (s.transition_map i) (s.center i) := s.transition_is_blowup i hi
  have key := boundary_transform_filtration k
      (IdealBoundarySequence.boundary_structure_morphism s i) (s.transition_map i) (s.center i) (s.boundary i) h_loc_23664 hpb
      (s.ideal i) n hI
  have hmul : pullback_ideal_sheaf (s.transition_map i) (s.center i) ^ n *
      (pullback_ideal_sheaf (s.transition_map i) (s.center i) * s.ideal (i + 1))
      = (s.ideal i).comap (s.transition_map i) := by
    rw [← mul_assoc, ← pow_succ]
    exact s.boundary_index_lt_1 i hi
  have heq := eq_controlled_transform (s.transition_map i) (s.center i) (s.ideal i) n hpb hI
      (pullback_ideal_sheaf (s.transition_map i) (s.center i) * s.ideal (i + 1)) hmul
  have hz' : z ∈ order_at_least_locus
      (pullback_ideal_sheaf (s.transition_map i) (s.center i) * s.ideal (i + 1)) (n + 1) := by
    rw [mem_order_at_least_locus] at hz ⊢
    exact hz.trans ((self_le_add_left _ _).trans
      (order_add_le_order_mul (pullback_ideal_sheaf (s.transition_map i) (s.center i))
        (s.ideal (i + 1)) z))
  rw [heq] at hz'
  exact key hz'

private theorem center_maps_into_order_locus {T : SchemeOverField.{u}} (hV : T.theta_value_entry_nonvanishing) (s : T.UltrafilterSpecialization) :
    ∀ i, i ≤ s.length → ∀ z : s.extend_by_product i,
      z ∈ order_at_least_locus (s.ideal i) T.mult → (s.structure_morphism_to_spec i) z ∈ order_at_least_locus T.ideal T.mult := by
  have := hV.charZero
  intro i
  induction i with
  | zero =>
      intro _ z hz
      rw [ideal_zero s, IdealBoundarySequence.structure_morphism_zero s, order_locus_comap_iso] at hz
      rw [IdealBoundarySequence.structure_morphism_zero s]
      exact hz
  | succ i ih =>
      intro hi z hz
      rw [IdealBoundarySequence.transition_projection_apply]
      refine ih (Nat.le_of_succ_le hi) _ ?_
      exact tower_positive_multiplicity s hV.one_le_mult
        (fun j hj => IdealBoundarySequence.smooth_boundary_morphism scheme_ideal_principle hV s j hj)
        (fun j hj => IdealBoundarySequence.is_noetherian_extend_by_product scheme_ideal_principle hV s j hj)
        i (Nat.lt_of_succ_le hi) z hz

theorem center_disjoint_from_image
    {T : SchemeOverField.{u}} (hV : T.theta_value_entry_nonvanishing) {Y : Scheme.{u}} (h : Y ⟶ T.scheme)
    (hempty : (⇑h ⁻¹' order_at_least_locus T.ideal T.mult) = ∅) (s : T.UltrafilterSpecialization) :
    ∀ i < s.length, ∀ z : s.extend_by_product i, z ∈ (s.center i).support →
      ∀ y : Y, h y ≠ (s.structure_morphism_to_spec i) z := by
  intro i hi z hz y hy
  have hz' : z ∈ (↑((s.center i).support) : Set (s.extend_by_product i)) := hz
  have bounded_integral_weighted_coeff : z ∈ order_at_least_locus (s.ideal i) T.mult := s.invariant_boundary_lt_eq i hi hz'
  have h_loc_2541 := center_maps_into_order_locus hV s i hi.le z bounded_integral_weighted_coeff
  rw [← hy] at h_loc_2541
  have hmem : y ∈ (⇑h ⁻¹' order_at_least_locus T.ideal T.mult) := h_loc_2541
  rw [hempty] at hmem
  simp at hmem

theorem compatibility_of_empty_blowup
    {T : SchemeOverField.{u}} (hV : T.theta_value_entry_nonvanishing) {Y : Scheme.{u}} (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Flat h]
    (hempty : (⇑h ⁻¹' order_at_least_locus T.ideal T.mult) = ∅) (s : T.UltrafilterSpecialization)
    (B' : BlowupSequence_1 Y) (hB' : B'.length = 0) :
    compatible_blowup_sequences h B' s.toBlowupSequence_1 := by
  have h_loc_24891 := center_disjoint_from_image hV h hempty s
  refine (ReindexedSchemeTowerMap.polynomial_system
      (ReindexedSchemeTowerMap.tower_map_avoiding_centers h (SchemeTowerOver.to_scheme_tower s.toBlowupSequence_1) ?_
        (SchemeTowerOver.to_scheme_tower B') ?_)).compatible_blowups_of_reindexed_map
  · intro i hi z hz y
    rw [SchemeTowerOver.to_tower_proj_eq]
    exact h_loc_24891 i hi z hz y
  · exact hB'

theorem smooth_scheme_base_change
    (hres : scheme_resolution_property_3.{u})
    (L : scheme_parameter_type.{u}) (j : ℕ) (T : SchemeOverField.{u})
    (hV : T.theta_value_entry_nonvanishing) (_hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h]
    (_hq : h ≫ T.structure_morphism_to_spec = q) (E' : List Y.IdealSheafData)
    (h_arg_73 : ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing)
    (_hne : (order_at_least_locus T.ideal T.mult).Nonempty)
    (hempty : order_at_least_locus ((T.pullback_scheme_data Y q h).with_boundary E').ideal T.mult = ∅)
    (B' : BlowupSequence_1 Y) (hB' : B'.length = 0) :
    compatible_blowup_sequences h B' ((scheme_data_of_resolution hres).iterate_scheme_data L j T).toBlowupSequence_1 := by
  have := hV.charZero
  have := hV.smooth
  have hsub : (⇑h ⁻¹' order_at_least_locus T.ideal T.mult) ⊆ ∅ := by
    intro y hy
    have hy' : y ∈ order_at_least_locus (T.ideal.comap h) T.mult := by
      rw [order_at_least_locus_comap_smooth T.base T.structure_morphism_to_spec h T.ideal T.mult]
      exact hy
    have hy2 : y ∈ order_at_least_locus ((T.pullback_scheme_data Y q h).with_boundary E').ideal T.mult := hy'
    rw [hempty] at hy2
    exact hy2
  exact compatibility_of_empty_blowup hV h (Set.subset_empty_iff.mp hsub)
    ((scheme_data_of_resolution hres).iterate_scheme_data L j T) B' hB'

end SchemeSection

end SchemeGeometry_7

end
