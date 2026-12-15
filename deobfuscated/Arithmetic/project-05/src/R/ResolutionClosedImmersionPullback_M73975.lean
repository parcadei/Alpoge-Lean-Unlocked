import Mathlib
import R.SchemeConstructionAux_M59081
import R.SchemeResolutionProperty_M25534
import R.IsNoetherianOfIdealMorphism_M73586
import R.CompatibleBlowupStep_M30114
import R.IdealSheafImageEqKernel_M61719
import R.TransitionIsBlowup_M98547
import R.FlatBaseChangeCompatible_M04576
import R.CompatibleBlowupStep_M84508
import R.FiniteBlowupSequenceOfRelation_M78985
import R.PlaneInterpolationBound_M40628
import R.TransitionCompStructureMorphism_M86017
import R.CompatibleOfSequenceEquiv_M14736
import R.FlatOfPullback_M69620
import R.NonemptyBlowupComparison_M70941
import R.ContDiffClmApplyOfContDiff_M10244
import R.TowerAmbientEmbedding_M28606
import R.SchemeTowerOver_M88987
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemeGeometry_7

theorem resolution_closed_immersion_pullback
    (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u})
    {X Y S S' : Scheme.{u}} (ι : S ⟶ X) (ι' : S' ⟶ Y) (h : Y ⟶ X) (h' : S' ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι']
    [AlgebraicGeometry.Flat h]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (hsq : IsPullback ι' h' h ι)
    (s : SchemeTowerOver S) (s' : SchemeTowerOver S')
    (hs : s.admissible_scheme_tower) (hs' : s'.admissible_scheme_tower)
    (hpb : scheme_data_compatible h' s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers) :
    scheme_data_compatible h (lift_closed_immersion_tower ι' s' hres hno hs').blowup_sequence_of_tower_with_centers
      (lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers := by
  have hstrict : scheme_data_compatible h
      (((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers).flat_pullback h)
      ((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers) :=
    flat_base_change_compatible ((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers) h
  have hN : ∀ i : ℕ, i ≤ ((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers).length →
      AlgebraicGeometry.IsLocallyNoetherian (((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers).extend_by_product i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian (((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers).extend_by_product i) :=
      tower_resolution_of_center_condition ι s hres hno hs i hi
    infer_instance
  have hN' : ∀ i : ℕ, i ≤ (((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers).flat_pullback h).length →
      AlgebraicGeometry.IsLocallyNoetherian
        ((((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers).flat_pullback h).extend_by_product i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian
        ((((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers).flat_pullback h).extend_by_product i) :=
      noetherian_extend_by_product
        (((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers).flat_pullback h) i hi
    infer_instance
  have h_loc_3264 : blowup_sequences_compatible ι' s'.blowup_sequence_of_tower_with_centers
      (((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers).flat_pullback h) :=
    blowup_sequences_compatible.blowup_sequence_pullback_compatible ι ι' h h' hsq s.blowup_sequence_of_tower_with_centers
      ((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers) s'.blowup_sequence_of_tower_with_centers
      (((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers).flat_pullback h) hN hN'
      (closed_immersion_resolution_comparison ι s hres hno hs) hpb hstrict
  have hequiv : ((((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers).flat_pullback h)).isomorphic_blowup_sequences
      ((lift_closed_immersion_tower ι' s' hres hno hs').blowup_sequence_of_tower_with_centers) :=
    blowup_sequences_compatible.blowup_sequence_compatible_of_restriction ι' h_loc_3264
      (closed_immersion_resolution_comparison ι' s' hres hno hs')
  exact scheme_data_compatible.scheme_data_compatible_of_equivalent hstrict hequiv

theorem resolution_closed_immersion_compatibility
    (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u})
    {X Y S S' : Scheme.{u}} (ι : S ⟶ X) (ι' : S' ⟶ Y) (h : Y ⟶ X) (h' : S' ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι']
    [AlgebraicGeometry.Flat h]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (hsq : IsPullback ι' h' h ι)
    (s : SchemeTowerOver S) (s' : SchemeTowerOver S')
    (hs : s.admissible_scheme_tower) (hs' : s'.admissible_scheme_tower)
    (hpb : compatible_blowup_sequences h' s'.blowup_sequence_of_tower_with_centers s.blowup_sequence_of_tower_with_centers) :
    compatible_blowup_sequences h (lift_closed_immersion_tower ι' s' hres hno hs').blowup_sequence_of_tower_with_centers
      (lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers := by
  have : AlgebraicGeometry.Flat h' := by
    rw [← hsq.isoPullback_hom_snd]
    infer_instance
  have h_loc_22969 : scheme_data_compatible h' (s.blowup_sequence_of_tower_with_centers.flat_pullback h') s.blowup_sequence_of_tower_with_centers :=
    flat_base_change_compatible s.blowup_sequence_of_tower_with_centers h'
  have hstrict : scheme_data_compatible h
      (((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers).flat_pullback h)
      ((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers) :=
    flat_base_change_compatible ((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers) h
  have hN : ∀ i : ℕ, i ≤ ((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers).length →
      AlgebraicGeometry.IsLocallyNoetherian (((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers).extend_by_product i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian (((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers).extend_by_product i) :=
      tower_resolution_of_center_condition ι s hres hno hs i hi
    infer_instance
  have hN' : ∀ i : ℕ, i ≤ (((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers).flat_pullback h).length →
      AlgebraicGeometry.IsLocallyNoetherian
        ((((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers).flat_pullback h).extend_by_product i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian
        ((((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers).flat_pullback h).extend_by_product i) :=
      noetherian_extend_by_product
        (((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers).flat_pullback h) i hi
    infer_instance
  have h_loc_3264 : blowup_sequences_compatible ι' (s.blowup_sequence_of_tower_with_centers.flat_pullback h')
      (((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers).flat_pullback h) :=
    blowup_sequences_compatible.blowup_sequence_pullback_compatible ι ι' h h' hsq s.blowup_sequence_of_tower_with_centers
      ((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers) (s.blowup_sequence_of_tower_with_centers.flat_pullback h')
      (((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers).flat_pullback h) hN hN'
      (closed_immersion_resolution_comparison ι s hres hno hs) h_loc_22969 hstrict
  have h_loc_16178 : blowup_sequences_compatible ι' (s.blowup_sequence_of_tower_with_centers.flat_pullback h').compatible_blowup_step
      ((((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers).flat_pullback h)).compatible_blowup_step :=
    compatible_blowup_step_of_sequence ι' (s.blowup_sequence_of_tower_with_centers.flat_pullback h')
      (((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers).flat_pullback h) hN' h_loc_3264
  have heq : ((s.blowup_sequence_of_tower_with_centers.flat_pullback h').compatible_blowup_step).isomorphic_blowup_sequences s'.blowup_sequence_of_tower_with_centers :=
    compatible_blowup_sequences.option_equiv_marked_label h_loc_22969.compatible_blowup_step_1 hpb
  have h_loc_1973 : blowup_sequences_compatible ι' s'.blowup_sequence_of_tower_with_centers
      ((((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers).flat_pullback h)).compatible_blowup_step :=
    blowup_sequences_compatible.compatible_of_sequence_equiv ι' heq h_loc_16178
  have h_loc_24693 : (((((lift_closed_immersion_tower ι s hres hno hs).blowup_sequence_of_tower_with_centers).flat_pullback h)).compatible_blowup_step).isomorphic_blowup_sequences
      ((lift_closed_immersion_tower ι' s' hres hno hs').blowup_sequence_of_tower_with_centers) :=
    blowup_sequences_compatible.blowup_sequence_compatible_of_restriction ι' h_loc_1973
      (closed_immersion_resolution_comparison ι' s' hres hno hs')
  exact compatible_blowup_sequences.finite_blowup_sequence_of_relation hstrict.compatible_blowup_step_1 h_loc_24693

end SchemeGeometry_7
