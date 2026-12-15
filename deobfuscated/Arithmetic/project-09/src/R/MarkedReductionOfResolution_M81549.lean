import Mathlib
import R.SchemeResolutionProperty_M25534
import R.MemOrderAtLeastLocus_M29553
import R.BlowupSequencePullbackCompatibility_M16510
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M49707
import R.NoetherianSchemeCondition_M87560
import R.BoundaryAdjustedIdealEqOfUnique_M38837
import R.SmoothCenterHypotheses_M37205
import R.TowerCenterCertificate_M72912
import R.NoetherianTowerStage_M68916
import R.AppendIdealTowerCompatibility_M60115
import R.BoundaryIdealFactorization_M28420
import R.TowerDimLe_M81764
import R.TowerOfCentersLength_M04346
import R.SmoothLeft_M87899
import R.EventuallySiegelFamilyEstimate_M85715
import R.FieldExtensionWithBoundary_M16094
import R.SmoothPushforward_M01475
import R.IdealMorphismTransport_M04054
import R.EventuallySiegelFamilyEstimate_M47355
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace IdealSheafPullback

private theorem ideal_condition_of_smooth_centers (hG : SmoothCenterHypotheses_1.{u}) :
    flat_specialization_principle.{u} := by
  intro T hT L _ _ f B b pB h_monic_25 rational_matrix_size_bound EB h_loc_17789 Q a b' hpb A y
  subst h_monic_25
  have hQ : IsPullback
      (Limits.pullback.fst b (Limits.pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)))
      (Limits.pullback.snd b (Limits.pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))) b
      (Limits.pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) :=
    IsPullback.of_hasPullback _ _
  let E : Q ≅ Limits.pullback (b ≫ T.structure_morphism_to_spec) (spec_map_of_field_hom T.base L f) :=
    hpb.isoIsPullback B (Limits.pullback T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) hQ ≪≫
      Limits.pullbackRightPullbackFstIso T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f) b
  have he : E.hom ≫ Limits.pullback.fst (b ≫ T.structure_morphism_to_spec) (spec_map_of_field_hom T.base L f) = a := by
    simp [E, Iso.trans_hom]
  have hcomp : A.comap a =
      (A.comap
        (Limits.pullback.fst (b ≫ T.structure_morphism_to_spec) (spec_map_of_field_hom T.base L f))).comap E.hom := by
    rw [← he]
    simp [Scheme.IdealSheafData.comap_comp]
  have h1 : ideal_order_at (A.comap a) y
      = ideal_order_at (A.comap (Limits.pullback.fst (b ≫ T.structure_morphism_to_spec) (spec_map_of_field_hom T.base L f)))
          (E.hom.base y) := by
    rw [hcomp]
    exact SchemeGeometry_7.order_comap_eq E.hom _ y
  have h2 := hG.normalized_gap_order
    (SchemeOverField.mk T.base B (b ≫ T.structure_morphism_to_spec) rational_matrix_size_bound T.mult EB) h_loc_17789 L f A (E.hom.base y)
  have h3 : ideal_order_at A
      ((Limits.pullback.fst (b ≫ T.structure_morphism_to_spec) (spec_map_of_field_hom T.base L f)).base (E.hom.base y))
      = ideal_order_at A (a y) := by
    rw [← he]
    simp
  exact h1.trans (h2.trans h3)

theorem tower_center_certificate (hG : SmoothCenterHypotheses_1.{u})
    (hinv : IdealSheafLocusInvariance.{u}) : TowerCenterCertificate hinv := by
  have h := centers_in_boundary_by_dimension hG.scheme_data_4 hinv
      (ideal_condition_of_smooth_centers hG) (fun _ => True)
  exact
    { cert := fun T hTm i hi => h.cert T hTm trivial i hi
      center_nonempty := fun T hTm i hi => h.center_nonempty T hTm trivial i hi
      smooth_scheme_of_char_zero := fun T hTm => h.smooth_scheme_of_char_zero T hTm trivial
      scheme_with_ideal_condition_1 := fun T hTm hc => h.scheme_with_ideal_condition_1 T hTm trivial hc }

theorem dimension_induction_certificate (hG : SmoothCenterHypotheses_1.{u}) (hinv : IdealSheafLocusInvariance.{u}) (n : ℕ)
    (A B : scheme_parameter_type.{u}) (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B) :
    MarkedReductionCertificate (fun d => d ≤ n) (fun T => specialization_of_locus_invariance hinv T (dimension_induction_specialization T A)) A := by
  have h_monic_17 : TowerCenterCertificate hinv := tower_center_certificate hG hinv
  refine
    { cert := fun T hT hdim i hi => specialization_stage_condition_1 hG hinv h_monic_17 hspec hT hdim i hi
      dimension_reduction_eq := fun T hT hdim hE h_loc_11950 =>
        certificate_of_bounded_dim_empty_boundary hG hinv h_monic_17 hspec hT hdim hE h_loc_11950
      center_nonempty := fun T hT hdim i hi =>
        specialization_stage_bound hG hinv h_monic_17 hspec hT hdim i hi
      smooth_scheme_of_char_zero := fun T hT hdim => specialization_sequence_condition hG hinv h_monic_17 hspec hT hdim
      scheme_with_ideal_condition_1 := fun T hT hdim hc =>
        specialization_length_zero_of_empty hinv T A hc
      base_change := ?_
      char_zero_scheme_condition_3 := ?_
      char_zero_scheme_condition_2 := ?_
      char_zero_scheme_condition := ?_ }
  · intro T hT hdim L _ _ f E' hE hT' h_le_52
    exact normalized_basis_pullback_bound hG hinv n A B hspec T hT hdim L
      (base_changed_structure_morphism T L f) (base_change_projection_1 T L f) E' hE.symm hT' h_le_52
      (normalized_gap_basis_field_extension hG hinv n A B hspec T hT hdim L f)
  · intro T hT hdim L _ _ f E' hE hT' h_le_52
    have hp := normalized_basis_pullback_bound hG hinv n A B hspec T hT hdim L
      (base_changed_structure_morphism T L f) (base_change_projection_1 T L f) E' hE.symm hT' h_le_52
      (normalized_gap_basis_field_extension hG hinv n A B hspec T hT hdim L f)
    have hsurj : AlgebraicGeometry.Surjective (base_change_projection_1 T L f) :=
      surjective_field_base_change T.base L f T.scheme T.structure_morphism_to_spec
    exact hp.scheme_data_compatible_of_proper_centers fun i hi =>
      (Scheme.IdealSheafData.support_nonempty_iff_ne_top _).mp
        (specialization_stage_bound hG hinv h_monic_17 hspec hT hdim i hi)
  · intro T hT hdim Y q h eval2_smul_of_is_homogeneous hq E' hE hT' h_le_52
    have := eval2_smul_of_is_homogeneous
    exact normalized_basis_pullback_bound hG hinv n A B hspec T hT hdim T.base q h E'
      hE.symm hT' h_le_52 (tower_certificate_pullback hG hinv n A B hspec T hT hdim h q hq)
  · intro T hT hdim Y q h eval2_smul_of_is_homogeneous hsurj hq E' hE hT' h_le_52
    have := eval2_smul_of_is_homogeneous
    have := hsurj
    have hp := normalized_basis_pullback_bound hG hinv n A B hspec T hT hdim T.base q h E'
      hE.symm hT' h_le_52 (tower_certificate_pullback hG hinv n A B hspec T hT hdim h q hq)
    exact hp.scheme_data_compatible_of_proper_centers fun i hi =>
      (Scheme.IdealSheafData.support_nonempty_iff_ne_top _).mp
        (specialization_stage_bound hG hinv h_monic_17 hspec hT hdim i hi)

theorem marked_reduction_of_resolution (hG : SmoothCenterHypotheses_1.{u})
    (hres : scheme_resolution_property_3.{u}) (n : ℕ) (A B : scheme_parameter_type.{u})
    (hspec : IdealSequenceCertificate (fun d => d ≤ n) A B) :
    MarkedReductionCertificate (fun d => d ≤ n) ((scheme_data_of_resolution hres).specialization_step A) A :=
  dimension_induction_certificate hG ideal_locus_invariance n A B hspec

end IdealSheafPullback

end SchemeGeometry_7

end
