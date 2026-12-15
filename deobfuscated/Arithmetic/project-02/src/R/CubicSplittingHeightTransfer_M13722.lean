import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IsNoetherianOfIdealMorphism_M73586
import R.IdealSheafImageEqKernel_M61719
import R.EtaleCoordinateChart_M97060
import R.TransformListTopCons_M72361
import R.SmoothChartLift_M09307
import R.ExistsBoundaryCoordinateChart_M37355
import R.SpanEqTopOfBasicOpenCover_M69892
import R.OpenLePreimageTop_M26590
import R.MemOrderAtLeastLocus_M29553
import R.SmoothPullbackDifferentialIdeal_M29073
import R.BaseChangeNormalizedGapBasis_M28894
import R.CompatibleBlowupStep_M84508
import R.CompatibleBlowupStep_M64734
import R.PlaneInterpolationBound_M40628
import R.PullbackSchemeValid_M50573
import R.BlowupSequencePullbackCompatibility_M16510
import R.MemSupportComapOfMemSupport_M17658
import R.ExistsAffineOpenNeighborhood_M21671
import R.IdealLocusRules_M11020
import R.OrderLocusSubsetSupport_M99909
import R.MatrixMeasureMulLe_M80962
import R.ComapCompOpen_M77607
import R.NonemptyOrderLocus_M10459
import R.IdealSheafPairBound_M22405
import R.WeightedIdealBelowGapIdeal_M10864
import R.CenterExtensionConditionHolds_M13973
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsAlgebraicallyClosedLift_M67285
import R.MarkedIdealReductionOfTwoLe_M44920
import R.DimensionLeOfEtale_M38711
import R.KrullDimensionLtTop_M30102
import R.ContDiffClmApplyOfContDiff_M49707
import R.NoetherianSchemeCondition_M87560
import R.IntegralLieBracketBasis_M20838
import R.ExistsBoundAfterMatrixMap_M81686
import R.EventuallySiegelFamilyEstimate_M85715
import R.FieldExtensionBaseChange_M09311
import R.RestrictComapComm_M44489
import R.EventuallySiegelFamilyEstimate_M11996
import R.SchemeWithIdealCongr_M47791
import R.ComapOpenImageIso_M20382
import R.IdealSpecializationAxioms_M37858
import R.LocallyNoetherianTowerObj_M85040
import R.SmoothTowerStages_M86199
import R.CubicSplittingHeightTransfer_M17238
import R.FiniteTypeSchemeReduction_M23214
import R.CubicSplittingHeightTransfer_M97270
import R.ProjectionLocallyOfFiniteType_M62783
import R.CubicSplittingHeightData_M29989
import R.SchemeWithIdealCongr_M37521
import R.SpecializationOfShift_M95533
import R.TerminalBoundaryBound_M96559
import R.EmptyOrderLocusComap_M47902
import R.FieldExtensionProjectionSurjective_M30253
import R.CubicSplittingHeightTransfer_M15555
import R.SchemeWithIdealCongr_M92732
import R.SmoothCompatibilityOfLengthZero_M76523
import R.GapIdealCenterAdmissibility_M35643
import R.PullbackFstSelfProperty_M05647
import R.BlowupCompatibleOfIso_M24361
import R.GapBasisIdealEqFiltration_M82749
import R.ProperCenterCondition_M47130
import R.LocallyNoetherianTowerObj_M62695
import R.MarkedIdealReductionCongr_M79498
import R.BoundaryBaseChangeAll_M31461
import R.IdealTowerBaseChange_M22408
import R.BoundaryLengthLeTerminal_M44925
import R.SchemeTowerIso_M17476
import R.SmoothPushforward_M01475
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.SchemeTowerIdealConditions_M49967
import R.EventuallySiegelFamilyEstimate_M47355
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.IdealListProperty_M16639
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SchemeGeometry_7.SchemeGeometry_2

theorem scheme_resolution_principles : SchemeResolutionPrinciples.{u} :=
  resolution_principles_of_hypotheses scheme_resolution_property.{u} ideal_sheaf_pair_bound.{u}

theorem scheme_resolution_step : boundary_normalization_principle.{u} := by
  apply SchemeGeometry_7.ideal_invariant_positive_multiplicity

theorem specialization_of_ideal_axioms : SchemeMorphisms.scheme_center_condition.{u} := by
  rw [SchemeMorphisms.smooth_base_change_resolution]
  intro T hV Y q h eval2_smul_of_is_homogeneous hqc hq
  have : AlgebraicGeometry.Smooth h := eval2_smul_of_is_homogeneous
  have : AlgebraicGeometry.QuasiCompact q := hqc
  exact SchemeOverField.pullback_scheme_valid T hV Y q h hq

theorem blowup_field_compatibility : SchemeBlowups.scheme_tower_condition.{u} := by
  unfold SchemeGeometry_7.SchemeBlowups.scheme_tower_condition
  intros
  apply SchemeOverField.base_change_normalized_gap_basis
  all_goals assumption

theorem blowup_field_extension_principle : SchemeBlowups.scheme_boundary_condition.{u} := by
  intro T L _ _ f hV y
  have : CharZero T.base := f.charZero
  cases hV
  have : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := by assumption
  exact SchemeGeometry_7.ideal_order_field_extension T.structure_morphism_to_spec (CommRingCat.ofHom f) T.ideal y

private theorem smooth_field_extension_square
    {k L : Type u} [Field k] [Field L]
    {X Y : Scheme.{u}} (elimination_ideal : X ⟶ Spec (CommRingCat.of k))
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of L))
    [AlgebraicGeometry.Smooth elimination_ideal] [AlgebraicGeometry.Smooth self_adjoint_lie_projection_reindex]
    (f : k →+* L) (q : Y ⟶ X)
    (hq : IsPullback q self_adjoint_lie_projection_reindex elimination_ideal (spec_map_of_field_hom k L f))
    (I : X.IdealSheafData) (r : ℕ) :
    iterate_ideal_sheaf_1 L self_adjoint_lie_projection_reindex r (I.comap q)
      = (iterate_ideal_sheaf_1 k elimination_ideal r I).comap q := by
  have hspec : spec_map_of_field_hom k L f = Spec.map (CommRingCat.ofHom f) := rfl
  rw [hspec] at hq
  obtain ⟨e, hfst, hsnd⟩ :
      ∃ e : Y ≅ pullback elimination_ideal (Spec.map (CommRingCat.ofHom f)),
        e.hom ≫ pullback.fst elimination_ideal (Spec.map (CommRingCat.ofHom f)) = q ∧
          e.hom ≫ pullback.snd elimination_ideal (Spec.map (CommRingCat.ofHom f)) = self_adjoint_lie_projection_reindex :=
    ⟨hq.isoPullback, hq.isoPullback_hom_fst, hq.isoPullback_hom_snd⟩
  clear hq
  subst hfst
  subst hsnd
  have : AlgebraicGeometry.Smooth e.hom := inferInstance
  have key := iterate_ideal_field_extension elimination_ideal (CommRingCat.ofHom f) r I
  have h2 := smooth_pullback_differential_ideal L
      (pullback.snd elimination_ideal (Spec.map (CommRingCat.ofHom f))) e.hom r
      (I.comap (pullback.fst elimination_ideal (Spec.map (CommRingCat.ofHom f))))
  have hc1 : I.comap (e.hom ≫ pullback.fst elimination_ideal (Spec.map (CommRingCat.ofHom f)))
      = (I.comap (pullback.fst elimination_ideal (Spec.map (CommRingCat.ofHom f)))).comap e.hom := by
    simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]
  have nor_101 : (iterate_ideal_sheaf_1 k elimination_ideal r I).comap
        (e.hom ≫ pullback.fst elimination_ideal (Spec.map (CommRingCat.ofHom f)))
      = ((iterate_ideal_sheaf_1 k elimination_ideal r I).comap
          (pullback.fst elimination_ideal (Spec.map (CommRingCat.ofHom f)))).comap e.hom := by
    simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]
  rw [hc1, nor_101, h2, key]

theorem scheme_base_change_principle : scheme_with_ideal_resolution_condition.{u} := by
  unfold scheme_with_ideal_resolution_condition
  intros
  apply smooth_field_extension_square <;> assumption

theorem finite_type_ideal_condition_base_change (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (T.stable_under_base_changed_endomorphism K f).structure_morphism_to_spec)
    (hB : T.finite_type_ideal_condition hV.membership_eq) :
    (T.stable_under_base_changed_endomorphism K f).finite_type_ideal_condition hft := by
  have : CharZero T.base := f.charZero
  have h_finite_134 : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec := hV.membership_eq
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := by
    clear hB
    cases hV
    assumption
  have h_finite_90 : AlgebraicGeometry.LocallyOfFiniteType
      (CategoryTheory.Limits.pullback.snd T.structure_morphism_to_spec
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f))) := hft
  have hB' : SchemeGeometry_7.ideal_sheaf_order_condition T.base T.structure_morphism_to_spec T.ideal T.mult := hB
  have hgoal : SchemeGeometry_7.ideal_sheaf_order_condition K
      (CategoryTheory.Limits.pullback.snd T.structure_morphism_to_spec
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f)))
      (T.ideal.comap (CategoryTheory.Limits.pullback.fst T.structure_morphism_to_spec
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f)))) T.mult := by
    apply SchemeGeometry_7.order_condition_of_iterate_pow_le
    intro i hi
    rw [SchemeGeometry_7.iterate_ideal_field_extension (L := K) T.structure_morphism_to_spec
        (CommRingCat.ofHom f) i T.ideal,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_pow,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
    apply AlgebraicGeometry.Scheme.IdealSheafData.comap_mono
    exact SchemeGeometry_7.ideal_sheaf_order_condition.pow_le_span_bounded_monomials T.base T.structure_morphism_to_spec hB' hi
  exact hgoal

theorem cubic_splitting_height_transfer_1 : SchemeConstructions_1.normalized_gap_basis_transfer.{u} := by
  intro T hV
  have key : ∀ L : List T.scheme.IdealSheafData,
      SchemeOverField.boundary_list_relation T.boundary L → (T.with_boundary L).theta_value_entry_nonvanishing := by
    intro L hL
    have hL' := hL.symm
    apply SchemeOverField.ideal_list_property <;> assumption
  rw [SchemeGeometry_1.normalize_boundary_eq_filter]
  apply key
  rw [SchemeOverField.boundary_relation_iff_transform_eq]
  simp [SchemeOverField.transform_ideal_sheaves, List.filter_filter]
  congr 1
  funext D
  by_cases hD : D = ⊤ <;> simp [hD]

private theorem transform_list_top_cons {X : Scheme.{u}}
    (L : List X.IdealSheafData) :
    SchemeGeometry_7.transform_ideal_list ((⊤ : X.IdealSheafData) :: L) = SchemeGeometry_7.transform_ideal_list L := by
  simp [SchemeGeometry_7.transform_ideal_list]

private theorem transform_ideal_list_cons {X : Scheme.{u}}
    {D : X.IdealSheafData} (hD : D ≠ ⊤) (L : List X.IdealSheafData) :
    SchemeGeometry_7.transform_ideal_list (D :: L) = D :: SchemeGeometry_7.transform_ideal_list L := by
  simp [SchemeGeometry_7.transform_ideal_list, hD]

private theorem transform_list_filter_top_append {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤)
    (p : X.IdealSheafData → Bool)
    (hp : ∀ D : X.IdealSheafData, p D = false → D = ⊤)
    (R : List Y.IdealSheafData) (L : List X.IdealSheafData) :
    SchemeGeometry_7.transform_ideal_list (List.map f (List.filter p L) ++ R)
      = SchemeGeometry_7.transform_ideal_list (List.map f L ++ R) := by
  induction L with
  | nil => rfl
  | cons D L ih =>
      by_cases h_loc_2611 : p D = true
      · rw [List.filter_cons, if_pos h_loc_2611, List.map_cons, List.map_cons,
          List.cons_append, List.cons_append]
        by_cases h_loc_4093 : f D = ⊤
        · rw [h_loc_4093, transform_list_top_cons, transform_list_top_cons]
          exact ih
        · rw [transform_ideal_list_cons h_loc_4093, transform_ideal_list_cons h_loc_4093, ih]
      · have h_loc_309 : D = ⊤ := hp D (by simpa using h_loc_2611)
        rw [List.filter_cons, if_neg h_loc_2611, List.map_cons, List.cons_append, h_loc_309, hf,
          transform_list_top_cons]
        exact ih

private theorem tower_transform_filter_top {X : Scheme.{u}}
    (d : SchemeTowerOver X) (p : X.IdealSheafData → Bool)
    (hp : ∀ D : X.IdealSheafData, p D = false → D = ⊤)
    (L : List X.IdealSheafData) (i : ℕ) :
    SchemeGeometry_7.transform_ideal_list (d.transform_ideal_list_2 (List.filter p L) i)
      = SchemeGeometry_7.transform_ideal_list (d.transform_ideal_list_2 L i) := by
  rw [SchemeTowerOver.tower_transform_list_eq_append d (List.filter p L) i,
    SchemeTowerOver.tower_transform_list_eq_append d L i]
  exact transform_list_filter_top_append (d.eventually_siegel_family_estimate i)
    (d.tower_transform_top i) p hp (d.transform_ideal_list_2 [] i) L

theorem tower_conditions_of_filtered_boundary (T : SchemeOverField.{u}) (_hV : T.theta_value_entry_nonvanishing)
    (d : SchemeTowerOver T.scheme) (I : T.scheme.IdealSheafData) (m : ℕ)
    (h : d.SchemeTowerIdealConditions T.structure_morphism_to_spec I m (SchemeGeometry_1.cubic_splitting_height_transfer T).boundary) :
    d.SchemeTowerIdealConditions T.structure_morphism_to_spec I m T.boundary := by
  refine ⟨h.exists_pow_eq_point, h.invariant_boundary_lt_eq, h.smooth_boundary_strata, ?_⟩
  intro i hi
  have key : SchemeGeometry_7.transform_ideal_list (d.transform_ideal_list_2 (SchemeGeometry_1.cubic_splitting_height_transfer T).boundary i)
      = SchemeGeometry_7.transform_ideal_list (d.transform_ideal_list_2 T.boundary i) := by
    rw [SchemeGeometry_1.reduced_boundary_eq_filter]
    refine tower_transform_filter_top d _ ?_ T.boundary i
    intro D hD
    simpa using hD
  exact boundary_resolution_of_transform_eq _ _ _ _ key (h.boundary_open_subscheme_property i hi)

theorem scheme_construction_property : SchemeConstructions_1.proper_center_hypothesis.{u} := by
  intro T hV d h
  exact tower_conditions_of_filtered_boundary T hV d T.ideal T.mult h

theorem ideal_sheaf_resolution_principle : singleton_boundary_principle.{u} := by
  intro k _ W p N μ Mem Z h
  exact SchemeGeometry_7.MarkedIdealReduction.x_loc_6 (fun z _ => (h z).choose)
    (fun z _ => (h z).choose_spec.1) (fun z _ => (h z).choose_spec.2)

theorem scheme_modification_principle : scheme_resolution_hypothesis_1.{u} := by
  unfold SchemeGeometry_7.scheme_resolution_hypothesis_1
  intros
  exact SchemeGeometry_7.boundary_member_comap _ _ _
      (SchemeGeometry_7.singleton_boundary_of_ideal_condition _ _ (by assumption)) _
      (List.mem_singleton_self _)

theorem scheme_modification_property : SchemeModification.boundary_resolution_condition_1.{u} :=
  modification_rule_of_scheme_principle scheme_modification_principle.{u}

theorem scheme_reduction_principle_1 : scheme_reduction_principle.{u} := by
  unfold scheme_reduction_principle
  intros
  apply SchemeGeometry_7.ideal_sheaf_order_condition_1.etale_ideal_pullback
  assumption

private theorem positive_marked_ideal_transform (htf : SchemeResolutionPrinciples.{u})
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ)
    (hm : 1 ≤ m) (hmax : SchemeGeometry_7.NonemptyOrderLocus I m) :
    SchemeGeometry_7.ideal_multiplicity_condition k p (SchemeGeometry_7.relative_ideal_filtration k p I m) (SchemeGeometry_7.multiplicity_bound m) := by
  apply SchemeGeometry_7.ideal_invariant_of_transform_mul_le
  rw [SchemeGeometry_7.ideal_transform_eq_iterate, SchemeGeometry_7.relative_filtration_eq_coefficient_ideal]
  exact htf.boundary_descent_principle_holds k X p I m hm hmax
    (SchemeGeometry_7.multiplicity_bound m) (SchemeGeometry_7.one_le_multiplicity_bound m)

theorem modification_of_resolution_principles (htf : SchemeResolutionPrinciples.{u}) :
    SchemeModification.tower_scheme_resolution_condition.{u} := by
  unfold SchemeGeometry_7.SchemeModification.tower_scheme_resolution_condition
  intros
  apply positive_marked_ideal_transform htf
  all_goals assumption

theorem normalized_gap_basis_singleton_ker (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (hD : ideal_sheaf_over_field_condition T.structure_morphism_to_spec (Scheme.Hom.ker e)) :
    (T.with_boundary [Scheme.Hom.ker e]).theta_value_entry_nonvanishing := by
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := by
    cases hV
    assumption
  have hcz : CharZero T.base := by
    cases hV
    assumption
  have h_loc_23664 : SchemeGeometry_7.ideal_sheaves_over_field T.structure_morphism_to_spec [Scheme.Hom.ker e] :=
    SchemeGeometry_7.singleton_boundary_of_ideal_condition T.structure_morphism_to_spec (Scheme.Hom.ker e) hD
  cases hV
  constructor <;> assumption

private theorem transform_ideal_sheaves_eq {X : Scheme.{u}} (L : List X.IdealSheafData) :
    SchemeGeometry_7.SchemeConstructions_1.transform_ideal_sheaves_1 L = SchemeGeometry_7.SchemeOverField.transform_ideal_sheaves L := by
  unfold SchemeGeometry_7.SchemeConstructions_1.transform_ideal_sheaves_1 SchemeGeometry_7.SchemeOverField.transform_ideal_sheaves
  congr 1
  funext D
  by_cases hD : D = ⊤ <;> simp [hD]

private theorem pullback_scheme_with_ideal_eq (S : SchemeGeometry_7.SchemeOverField.{u})
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q] :
    SchemeGeometry_7.SchemeConstructions_1.pullback_scheme_with_ideal_1 S q = SchemeGeometry_7.SchemeGeometry_3.pullback_scheme_with_ideal S q := by
  unfold SchemeGeometry_7.SchemeConstructions_1.pullback_scheme_with_ideal_1 SchemeGeometry_7.SchemeGeometry_3.pullback_scheme_with_ideal
  rw [transform_ideal_sheaves_eq]
  rfl

theorem ideal_locus_dimension_induction_1 (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop)
    (A : ℕ → scheme_parameter_type.{u}) :
    SchemeConstructions_1.ideal_locus_dimension_induction hinv P A := by
  unfold SchemeGeometry_7.SchemeConstructions_1.ideal_locus_dimension_induction
  intro h_loc_6437 combine_arithmetic_bounds h_le_66 h_loc_5708 hmono B hspec hshift T T' h_le_7061 h_loc_23183 S hV hO h_loc_13833 H hH h_arg_9574 h_loc_9472
    X' q eval2_smul_of_is_homogeneous hV' h_le_52 h_le_7456 h_arg_14400
  have : AlgebraicGeometry.Smooth q := eval2_smul_of_is_homogeneous
  have heq : SchemeGeometry_7.SchemeConstructions_1.pullback_scheme_with_ideal_1 S q = SchemeGeometry_7.SchemeGeometry_3.pullback_scheme_with_ideal S q :=
    pullback_scheme_with_ideal_eq S q
  have hV2 : (SchemeGeometry_7.SchemeGeometry_3.pullback_scheme_with_ideal S q).theta_value_entry_nonvanishing := by
    rw [← heq]; exact hV'
  have h_le_2497 : (SchemeGeometry_7.SchemeGeometry_3.pullback_scheme_with_ideal S q).dim ≤ T'.dim := by
    rw [← heq]; exact h_le_52
  have hle_122 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (SchemeGeometry_7.SchemeGeometry_3.pullback_scheme_with_ideal S q).structure_morphism_to_spec],
      SchemeGeometry_7.ideal_sheaf_order_condition_1 (SchemeGeometry_7.SchemeGeometry_3.pullback_scheme_with_ideal S q).base
        (SchemeGeometry_7.SchemeGeometry_3.pullback_scheme_with_ideal S q).structure_morphism_to_spec (SchemeGeometry_7.SchemeGeometry_3.pullback_scheme_with_ideal S q).ideal
        (SchemeGeometry_7.SchemeGeometry_3.pullback_scheme_with_ideal S q).mult (H.comap q) := by
    intro inst
    have h_finite_74 : AlgebraicGeometry.LocallyOfFiniteType
        (SchemeGeometry_7.SchemeConstructions_1.pullback_scheme_with_ideal_1 S q).structure_morphism_to_spec := inst
    exact SchemeGeometry_7.SchemeConstructions_1.compare_ideals_over_field heq.symm inst h_finite_74
      (H.comap q) (H.comap q) HEq.rfl h_le_7456
  have h_loc_2079 : SchemeGeometry_7.ideal_sheaves_over_field (SchemeGeometry_7.SchemeGeometry_3.pullback_scheme_with_ideal S q).structure_morphism_to_spec
      [H.comap q] :=
    SchemeGeometry_7.SchemeConstructions_1.ideal_list_property_of_comparison heq.symm [H.comap q] [H.comap q]
      HEq.rfl h_arg_14400
  have h_loc_3471 := SchemeGeometry_7.SchemeConstructions_1.scheme_induction_of_modification.{u, u} h_loc_6437
    combine_arithmetic_bounds h_le_66 h_loc_5708 hinv P hmono A B hspec hshift T T' h_le_7061 h_loc_23183 S hV hO h_loc_13833 h_loc_9472 H hH h_arg_9574 q hV2
    h_le_2497 hle_122 h_loc_2079
  have exists_square_parameter_configuration : (SchemeGeometry_7.SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T'
        (SchemeGeometry_7.SchemeConstructions_1.specialization_by_dimension A T')
        (SchemeGeometry_7.SchemeConstructions_1.pullback_scheme_with_ideal_1 S q) (H.comap q)).boundary_tower_of_maximal.toBlowupSequence_1
      = (SchemeGeometry_7.SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T' (SchemeGeometry_7.SchemeConstructions_1.specialization_by_dimension A T')
        (SchemeGeometry_7.SchemeGeometry_3.pullback_scheme_with_ideal S q) (H.comap q)).boundary_tower_of_maximal.toBlowupSequence_1 :=
    eq_of_heq (SchemeGeometry_7.SchemeConstructions_1.ideal_transport_heq hinv T'
      (SchemeGeometry_7.SchemeConstructions_1.specialization_by_dimension A T') heq (H.comap q) (H.comap q) HEq.rfl)
  exact Eq.mpr (congrArg (fun z => SchemeGeometry_7.compatible_blowup_sequences q z
    (SchemeGeometry_7.SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T (SchemeGeometry_7.SchemeConstructions_1.specialization_by_dimension A T) S
      H).boundary_tower_of_maximal.toBlowupSequence_1) exists_square_parameter_configuration) h_loc_3471

theorem ideal_specialization_axioms : SchemeMorphisms.IdealSpecializationAxioms.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact SchemeGeometry_7.SchemeResolution_1.scheme_induction_step.{u}
  · exact SchemeGeometry_7.SchemeResolution_1.center_maps_to_order_at_least_locus
  · exact SchemeGeometry_7.SchemeResolution_1.smooth_over_base_of_normalized_gap
  · intro V W f hf hN hdim
    have : AlgebraicGeometry.Etale f := hf
    have : AlgebraicGeometry.IsLocallyNoetherian W := hN
    exact SchemeGeometry_7.dimension_le_of_etale f hdim
  · exact SchemeGeometry_7.SchemeResolution_1.locally_noetherian_tower_obj
  · exact SchemeGeometry_7.SchemeResolution_1.ideal_resolution_condition_holds.{u}
  · exact SchemeGeometry_7.SchemeResolution_1.smooth_center_support_inclusion
  · exact scheme_resolution_step.{u}
  · exact SchemeGeometry_7.SchemeResolution_1.blowup_sequence_pullback_compatibility
  · intro T hV Y q h eval2_smul_of_is_homogeneous hqc hq
    have : AlgebraicGeometry.Smooth h := eval2_smul_of_is_homogeneous
    have : AlgebraicGeometry.QuasiCompact q := hqc
    exact SchemeOverField.pullback_scheme_valid T hV Y q h hq

theorem proper_center_condition : ProperCenterCondition.{u} :=
  SchemeGeometry_7.SchemeMorphisms.proper_center_of_pullback.{u} scheme_resolution_principles.{u} SchemeGeometry_7.scheme_center_condition_1.{u}
    specialization_of_ideal_axioms.{u}

theorem field_induction_property (P : ℕ → Prop) : induction_condition.{u} P := by
  unfold SchemeGeometry_7.induction_condition
  intro T L _ _ f hV hP hO hB
  have : CharZero T.base := f.charZero
  refine ⟨SchemeOverField.base_change_normalized_gap_basis T hV L f, ?_, ?_, ?_⟩
  · rw [SchemeOverField.base_change_dim T hV L f]
    exact hP
  · intro y
    have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := by
      cases hV
      assumption
    have := eval2_smul_of_is_homogeneous
    have key := SchemeGeometry_7.ideal_order_field_extension (k := T.base) (L := L) T.structure_morphism_to_spec
      (CommRingCat.ofHom f) T.ideal y
    exact key.trans_le (hO _)
  · intro hft
    exact finite_type_ideal_condition_base_change T hV L f hft (hB _)

theorem proper_center_of_stagewise (hinv : IdealSheafLocusInvariance.{u}) (n : ℕ)
    (A : ℕ → scheme_parameter_type.{u}) (L : scheme_parameter_type.{u})
    (height_ratio_le : ∀ j : ℕ, BoundaryBaseChangeCompatibility (fun d => d ≤ n) j (A j) L) :
    SchemeConstructions_1.ProperCenterCondition hinv (fun d => d ≤ n) A := by
  have hmono : ∀ a b : ℕ, a ≤ b → b ≤ n → a ≤ n := fun _ _ hab hb => le_trans hab hb
  have h_loc_6437 : ProperCenterCondition.{u} := proper_center_condition
  have combine_arithmetic_bounds : SchemeMorphisms.IdealSpecializationAxioms.{u} := ideal_specialization_axioms
  have hopen : ∀ (k : Type u) [Field k], SchemeGeometry_7.IdealRestrictionRules k :=
    fun k inst => @SchemeGeometry_7.ideal_restriction_rules k inst
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T h i hi
    exact SchemeGeometry_7.BlowupSequence_2.boundary_compatibility_of_height_data h_loc_6437 hinv (fun d => d ≤ n) hmono A L
      height_ratio_le T h i hi
  · intro T h h_loc_2456 i hi
    exact SchemeGeometry_7.BlowupSequence_2.boundary_compatibility_induction h_loc_6437 hopen hinv
      (fun d => d ≤ n) hmono A L height_ratio_le T h h_loc_2456 i hi
  · intro T h
    exact SchemeGeometry_7.SchemeMorphism.boundary_base_change_of_stagewise h_loc_6437 combine_arithmetic_bounds hinv
      (fun d => d ≤ n) hmono A L height_ratio_le
      (modification_of_resolution_principles scheme_resolution_principles.{u}) scheme_modification_property.{u} T h
  · intro T h noe_100 h_loc_2456 Y q e five_dimensional_bracket _hq hD J h_arg_9500 blo_104
    have : AlgebraicGeometry.IsClosedImmersion e := five_dimensional_bracket
    exact SchemeGeometry_7.SchemeAlgebra.boundary_compatibility_shift h_loc_6437 combine_arithmetic_bounds hinv
      (fun d => d ≤ n) hmono A L height_ratio_le T h noe_100 h_loc_2456 e hD J blo_104
      (normalized_gap_basis_singleton_ker T h.valid e hD)
  · intro T h
    exact SchemeGeometry_7.BlowupSequence_2.height_data_boundary_transform h_loc_6437 hinv (fun d => d ≤ n) hmono
      A L height_ratio_le T h

theorem specialization_of_locus_invariance_1 (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop)
    (A : ℕ → scheme_parameter_type.{u}) :
    SchemeConstructions_1.tower_parameter_condition hinv P A := by
  unfold SchemeGeometry_7.SchemeConstructions_1.tower_parameter_condition
  intro T h d hd
  have wed_100 : T.theta_value_entry_nonvanishing := h.valid
  have hcz : CharZero T.base := by
    cases wed_100
    assumption
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := by
    cases wed_100
    assumption
  have h_finite_134 : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec := wed_100.membership_eq
  have hsurj : AlgebraicGeometry.Surjective (SchemeGeometry_7.SchemeAlgebra.normalized_scheme_projection T wed_100) :=
    SchemeGeometry_7.SchemeConstructions_1.normalized_projection_surjective scheme_resolution_principles.{u} T h
  have h_loc_16264 : SchemeGeometry_7.SchemeConstructions_1.cubic_splitting_scheme_morphism_condition
      (SchemeGeometry_7.SchemeAlgebra.normalized_scheme_projection T wed_100) :=
    SchemeGeometry_7.SchemeGeometry_4.normalized_projection_condition T wed_100
  have h_loc_2456 : 1 ≤ SchemeGeometry_7.SchemeAlgebra.boundary_length_1 T := SchemeGeometry_7.one_le_multiplicity_bound T.mult
  have h_loc_6437 : ProperCenterCondition.{u} := proper_center_condition
  have h_loc_9611 := SchemeGeometry_7.SchemeConstructions_1.transform_tower_stage_property hinv A h_loc_6437 T h d hd
  have hmax : SchemeGeometry_7.NonemptyOrderLocus T.ideal T.mult :=
    ⟨(SchemeGeometry_7.order_bound_iff_1 T.ideal T.mult).2 h.smooth_ideal_reduction, h.order_locus_nonempty⟩
  have key := SchemeGeometry_7.smooth_normalized_scheme hinv P A T h h_loc_16264 h_loc_2456 d hd h_loc_9611.1 h_loc_9611.2
    (fun D i hi =>
      SchemeGeometry_7.SchemeConstructions_1.transform_tower_index_bound hinv A T h d D i hi)
  have h_loc_20128 : SchemeGeometry_7.SchemeAlgebra.gap_basis_ideal T wed_100
      = SchemeGeometry_7.relative_ideal_filtration T.base T.structure_morphism_to_spec T.ideal T.mult :=
    SchemeGeometry_7.SchemeAlgebra.gap_basis_ideal_eq_filtration T wed_100
  have htm : SchemeGeometry_7.SchemeAlgebra.boundary_length_1 T = SchemeGeometry_7.multiplicity_bound T.mult := rfl
  have grading_compatibility_of_conjugation : d.SchemeTowerIdealConditions T.structure_morphism_to_spec (SchemeGeometry_7.relative_ideal_filtration T.base T.structure_morphism_to_spec T.ideal T.mult)
      (SchemeGeometry_7.multiplicity_bound T.mult) T.boundary := by
    rw [← h_loc_20128, ← htm]
    exact key
  exact ((scheme_resolution_principles.{u}.center_extension_condition_holds T.base T.scheme T.structure_morphism_to_spec T.ideal T.mult
    wed_100.one_le_mult hmax T.boundary d).1).mpr grading_compatibility_of_conjugation

private theorem scheme_algebra_principle (P : ℕ → Prop) :
    SchemeConstructions_1.dimension_bound_condition.{u} P := by
  intro T h
  exact ⟨SchemeConstructions_1.normalized_projection_surjective scheme_resolution_principles.{u} T h,
    SchemeConstructions_1.flat_normalized_projection T h⟩

private theorem property_pullback_snd
    {P : CategoryTheory.MorphismProperty Scheme.{u}}
    [CategoryTheory.MorphismProperty.IsStableUnderBaseChange P]
    {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (hf : P f) :
    P (pullback.snd f g) :=
  CategoryTheory.MorphismProperty.of_isPullback (P := P)
    (CategoryTheory.IsPullback.of_hasPullback f g) hf

private theorem property_pullback_fst
    {P : CategoryTheory.MorphismProperty Scheme.{u}}
    [CategoryTheory.MorphismProperty.IsStableUnderBaseChange P]
    {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (hg : P g) :
    P (pullback.fst f g) :=
  CategoryTheory.MorphismProperty.of_isPullback (P := P)
    (CategoryTheory.IsPullback.of_hasPullback f g).flip hg

theorem boundary_compatibility_of_dimension_le
    (hinv : IdealSheafLocusInvariance.{u}) (n : ℕ) (A : ℕ → scheme_parameter_type.{u})
    (L : scheme_parameter_type.{u})
    (height_ratio_le : ∀ j : ℕ, BoundaryBaseChangeCompatibility (fun d => d ≤ n) j (A j) L)
    (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hP : T.dim ≤ n)
    (hO : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData)
    (hE : SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism K f).boundary E')
    (hV' : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').theta_value_entry_nonvanishing)
    (hP' : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').dim ≤ n) :
    scheme_data_compatible (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base K f))
      (SchemeConstructions_1.combine_ideal_sheaf_loci hinv A
        ((T.stable_under_base_changed_endomorphism K f).with_boundary E')).toBlowupSequence_1
      (SchemeConstructions_1.combine_ideal_sheaf_loci hinv A T).toBlowupSequence_1 := by
  have hcz : CharZero T.base := f.charZero
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := by
    cases hV
    assumption
  have h_loc_9555 : AlgebraicGeometry.Flat (spec_map_of_field_hom T.base K f) := inferInstance
  have exists_chain_preimage : AlgebraicGeometry.Flat
      (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base K f)) :=
    property_pullback_fst (P := @AlgebraicGeometry.Flat.{u}) _ _ h_loc_9555
  have h_loc_18181 : ∀ x : ↥((T.stable_under_base_changed_endomorphism K f).with_boundary E').scheme,
      ideal_order_at ((T.stable_under_base_changed_endomorphism K f).with_boundary E').ideal x
        = ideal_order_at T.ideal ((pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base K f)) x) :=
    SchemeGeometry_7.ideal_order_field_extension T.structure_morphism_to_spec (CommRingCat.ofHom f) T.ideal
  have h_loc_8060 : order_at_least_locus ((T.stable_under_base_changed_endomorphism K f).with_boundary E').ideal
      ((T.stable_under_base_changed_endomorphism K f).with_boundary E').mult
      = (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base K f)) ⁻¹' order_at_least_locus T.ideal T.mult :=
    SchemeGeometry_7.ideal_sheaf_field_extension T.structure_morphism_to_spec (CommRingCat.ofHom f) T.ideal T.mult
  have h_loc_13705 : ∀ x : ↥((T.stable_under_base_changed_endomorphism K f).with_boundary E').scheme,
      ideal_order_at ((T.stable_under_base_changed_endomorphism K f).with_boundary E').ideal x
        ≤ ((((T.stable_under_base_changed_endomorphism K f).with_boundary E').mult : ℕ) : ℕ∞) := by
    intro x
    rw [h_loc_18181 x]
    exact hO _
  by_cases hemp : order_at_least_locus T.ideal T.mult = ∅
  · have h_loc_17614 : order_at_least_locus ((T.stable_under_base_changed_endomorphism K f).with_boundary E').ideal
        ((T.stable_under_base_changed_endomorphism K f).with_boundary E').mult = ∅ := by
      rw [h_loc_8060, hemp]
      exact Set.preimage_empty
    refine SchemeGeometry_7.scheme_data_compatible.compatible_of_length_zero_3 _ _ _ ?_ ?_
    · exact SchemeGeometry_7.SchemeConstructions_1.combined_length_zero hinv (fun d => d ≤ n) A
        ((T.stable_under_base_changed_endomorphism K f).with_boundary E') hV' hP' h_loc_13705 h_loc_17614
    · exact SchemeGeometry_7.SchemeConstructions_1.combined_length_zero hinv (fun d => d ≤ n) A
        T hV hP hO hemp
  · have eva_108 : (order_at_least_locus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hyp : SchemeConstructions_1.CubicSplittingHeightData (fun d => d ≤ n) T := ⟨hP, hO, eva_108, hV⟩
    have h_loc_9559 : (order_at_least_locus ((T.stable_under_base_changed_endomorphism K f).with_boundary E').ideal
        ((T.stable_under_base_changed_endomorphism K f).with_boundary E').mult).Nonempty := by
      rw [h_loc_8060]
      exact Set.Nonempty.preimage eva_108
        (SchemeGeometry_7.SchemeBlowups.field_extension_projection_surjective T K f).1
    have h_loc_18943 : SchemeConstructions_1.CubicSplittingHeightData (fun d => d ≤ n)
        ((T.stable_under_base_changed_endomorphism K f).with_boundary E') := ⟨hP', h_loc_13705, h_loc_9559, hV'⟩
    have h_loc_23073 : (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T).theta_value_entry_nonvanishing := cubic_splitting_height_transfer_1.{u} T hV
    have h_loc_9507 : SchemeConstructions_1.CubicSplittingHeightData (fun d => d ≤ n) (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T) :=
      hyp.cubic_splitting_height_transfer_1 cubic_splitting_height_transfer_1.{u}
    have h_loc_24434 : SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer ((T.stable_under_base_changed_endomorphism K f).with_boundary E')
        = (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T).stable_under_base_changed_endomorphism K
            (SchemeGeometry_7.SchemeBlowups.induced_base_hom T K f) :=
      SchemeGeometry_7.SchemeBlowups.normalize_boundary_base_change T K f E' hE
    have h_loc_10010 : SchemeConstructions_1.CubicSplittingHeightData (fun d => d ≤ n)
        ((SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T).stable_under_base_changed_endomorphism K
          (SchemeGeometry_7.SchemeBlowups.induced_base_hom T K f)) := by
      rw [← h_loc_24434]
      exact h_loc_18943.cubic_splitting_height_transfer_1 cubic_splitting_height_transfer_1.{u}
    have h_loc_23904 : ((SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T).stable_under_base_changed_endomorphism K
        (SchemeGeometry_7.SchemeBlowups.induced_base_hom T K f)).theta_value_entry_nonvanishing := h_loc_10010.valid
    have h_loc_17076 : (SchemeGeometry_7.SchemeAlgebra.scheme_transform
        ((SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T).stable_under_base_changed_endomorphism K
          (SchemeGeometry_7.SchemeBlowups.induced_base_hom T K f)) h_loc_23904).theta_value_entry_nonvanishing :=
      SchemeGeometry_7.BlowupSequence_2.gap_ideal_center_admissibility proper_center_condition (fun d => d ≤ n) _ h_loc_10010
    have h_loc_14091 : (SchemeGeometry_7.SchemeAlgebra.scheme_transform (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T)
        h_loc_23073).theta_value_entry_nonvanishing :=
      SchemeGeometry_7.BlowupSequence_2.gap_ideal_center_admissibility proper_center_condition (fun d => d ≤ n) _ h_loc_9507
    have h_loc_998 : ((SchemeGeometry_7.SchemeAlgebra.scheme_transform (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T)
        h_loc_23073).stable_under_base_changed_endomorphism K
          (SchemeGeometry_7.SchemeBlowups.lift_to_scheme_transform (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073 K
            (SchemeGeometry_7.SchemeBlowups.induced_base_hom T K f))).theta_value_entry_nonvanishing :=
      SchemeOverField.base_change_normalized_gap_basis _ h_loc_14091 K
        (SchemeGeometry_7.SchemeBlowups.lift_to_scheme_transform (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073 K
          (SchemeGeometry_7.SchemeBlowups.induced_base_hom T K f))
    have h_le_3980 : AlgebraicGeometry.IsNoetherian
        (SchemeGeometry_7.SchemeAlgebra.scheme_transform
          ((SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T).stable_under_base_changed_endomorphism K
            (SchemeGeometry_7.SchemeBlowups.induced_base_hom T K f)) h_loc_23904).scheme := h_loc_17076.is_noetherian_of_ideal_morphism
    have twice_const_le : AlgebraicGeometry.IsNoetherian
        ((SchemeGeometry_7.SchemeAlgebra.scheme_transform (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073).stable_under_base_changed_endomorphism K
          (SchemeGeometry_7.SchemeBlowups.lift_to_scheme_transform (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073 K
            (SchemeGeometry_7.SchemeBlowups.induced_base_hom T K f))).scheme := h_loc_998.is_noetherian_of_ideal_morphism
    have h_loc_20708 : AlgebraicGeometry.QuasiCompact
        (SchemeGeometry_7.SchemeAlgebra.normalized_scheme_projection
          ((SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T).stable_under_base_changed_endomorphism K
            (SchemeGeometry_7.SchemeBlowups.induced_base_hom T K f)) h_loc_23904) := by
      constructor
      intro U hU double_le_scaled_pow
      have hns : TopologicalSpace.NoetherianSpace
          ↥(SchemeGeometry_7.SchemeAlgebra.scheme_transform
            ((SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T).stable_under_base_changed_endomorphism K
              (SchemeGeometry_7.SchemeBlowups.induced_base_hom T K f)) h_loc_23904).scheme := inferInstance
      exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
    have h_loc_22645 : AlgebraicGeometry.QuasiCompact
        ((SchemeGeometry_7.SchemeAlgebra.scheme_transform (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073).stable_under_base_changed_endomorphism K
          (SchemeGeometry_7.SchemeBlowups.lift_to_scheme_transform (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073 K
            (SchemeGeometry_7.SchemeBlowups.induced_base_hom T K f))).structure_morphism_to_spec := by
      constructor
      intro U hU double_le_scaled_pow
      have hns : TopologicalSpace.NoetherianSpace
          ↥((SchemeGeometry_7.SchemeAlgebra.scheme_transform (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T)
              h_loc_23073).stable_under_base_changed_endomorphism K
            (SchemeGeometry_7.SchemeBlowups.lift_to_scheme_transform (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073 K
              (SchemeGeometry_7.SchemeBlowups.induced_base_hom T K f))).scheme := inferInstance
      exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
    have h_loc_21233 : AlgebraicGeometry.QuasiCompact
        (pullback.snd
          (SchemeGeometry_7.SchemeAlgebra.normalized_scheme_projection
            ((SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T).stable_under_base_changed_endomorphism K
              (SchemeGeometry_7.SchemeBlowups.induced_base_hom T K f)) h_loc_23904)
          (SchemeGeometry_7.SchemeBlowups.transform_fiber_morphism (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073 K
            (SchemeGeometry_7.SchemeBlowups.induced_base_hom T K f))) :=
      property_pullback_snd (P := @AlgebraicGeometry.QuasiCompact.{u}) _ _
        h_loc_20708
    have h_loc_20719 : AlgebraicGeometry.Etale
        (pullback.snd
          (SchemeGeometry_7.SchemeAlgebra.normalized_scheme_projection
            ((SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T).stable_under_base_changed_endomorphism K
              (SchemeGeometry_7.SchemeBlowups.induced_base_hom T K f)) h_loc_23904)
          (SchemeGeometry_7.SchemeBlowups.transform_fiber_morphism (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073 K
            (SchemeGeometry_7.SchemeBlowups.induced_base_hom T K f))) :=
      property_pullback_snd (P := @AlgebraicGeometry.Etale.{u}) _ _
        inferInstance
    have h_loc_11135 : ((SchemeGeometry_7.SchemeAlgebra.scheme_transform (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T)
        h_loc_23073).stable_under_base_changed_endomorphism K
          (SchemeGeometry_7.SchemeBlowups.lift_to_scheme_transform (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073 K
            (SchemeGeometry_7.SchemeBlowups.induced_base_hom T K f))).dim ≤ (T.stable_under_base_changed_endomorphism K f).dim := by
      rw [SchemeOverField.base_change_dim _ h_loc_14091, SchemeOverField.base_change_dim T hV]
      have h1 := SchemeGeometry_7.SchemeGeometry_4.transform_dim_le (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073
      rw [SchemeGeometry_7.SchemeGeometry_1.normalize_boundary_dim] at h1
      exact h1
    have h_loc_8018 := SchemeGeometry_7.dimension_le_of_etale
      (pullback.snd
        (SchemeGeometry_7.SchemeAlgebra.normalized_scheme_projection
          ((SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T).stable_under_base_changed_endomorphism K
            (SchemeGeometry_7.SchemeBlowups.induced_base_hom T K f)) h_loc_23904)
        (SchemeGeometry_7.SchemeBlowups.transform_fiber_morphism (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073 K
          (SchemeGeometry_7.SchemeBlowups.induced_base_hom T K f)))
      h_loc_998.krull_dimension_lt_top
    exact SchemeGeometry_7.SchemeBlowups.field_reduction_of_compatibility
      proper_center_condition ideal_specialization_axioms (modification_of_resolution_principles scheme_resolution_principles.{u})
      scheme_modification_property.{u} scheme_base_change_principle.{u} blowup_field_compatibility.{u} blowup_field_extension_principle.{u}
      SchemeGeometry_7.SchemeBlowups.ideal_base_change_condition.{u} hinv (fun d => d ≤ n)
      (fun _ _ hab hb => le_trans hab hb) A L height_ratio_le (field_induction_property (fun d => d ≤ n))
      (proper_center_of_stagewise hinv n A L height_ratio_le) (specialization_of_locus_invariance_1 hinv (fun d => d ≤ n) A)
      (scheme_algebra_principle (fun d => d ≤ n)) cubic_splitting_height_transfer_1.{u} scheme_construction_property.{u}
      T hV hP hO K f E' hE hV' hP' h_loc_11135
      (MorphismProperty.comp_mem (@AlgebraicGeometry.QuasiCompact.{u}) _ _ h_loc_21233 h_loc_22645)
      (le_trans h_loc_8018 h_loc_11135)

private theorem height_data_of_induction
    (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop) (A : ℕ → scheme_parameter_type.{u})
    (finite_place_sum_of_projective_image : SchemeConstructions_1.ProperCenterCondition hinv P A)
    (h_le_3771 : SchemeConstructions_1.tower_parameter_condition hinv P A)
    (S : SchemeOverField.{u}) (hS : SchemeConstructions_1.CubicSplittingHeightData P S) :
    ∀ i < (SchemeConstructions_1.combine_ideal_sheaf_loci hinv A S).toBlowupSequence_1.length,
      (SchemeConstructions_1.combine_ideal_sheaf_loci hinv A S).toBlowupSequence_1.center i ≠ ⊤ := by
  obtain ⟨d, hpb, heq⟩ :=
    SchemeGeometry_7.SchemeConstructions_1.exists_tower_of_reduction finite_place_sum_of_projective_image h_le_3771 cubic_splitting_height_transfer_1.{u}
      scheme_construction_property.{u} S hS
  rw [heq]
  exact hpb.center_ne_top_of_compatible
    (finite_place_sum_of_projective_image.finite_type_scheme_reduction _ (hS.cubic_splitting_height_transfer_1 cubic_splitting_height_transfer_1.{u}))

theorem bounded_dimension_boundary_compatibility
    (hinv : IdealSheafLocusInvariance.{u}) (n : ℕ) (A : ℕ → scheme_parameter_type.{u})
    (L : scheme_parameter_type.{u})
    (height_ratio_le : ∀ j : ℕ, BoundaryBaseChangeCompatibility (fun d => d ≤ n) j (A j) L)
    (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hP : T.dim ≤ n)
    (hO : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData)
    (hE : SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism K f).boundary E')
    (hV' : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').theta_value_entry_nonvanishing)
    (hP' : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').dim ≤ n)
    (h_loc_12522 : ∀ x : ↥((T.stable_under_base_changed_endomorphism K f).with_boundary E').scheme,
      ideal_order_at ((T.stable_under_base_changed_endomorphism K f).with_boundary E').ideal x ≤ (T.mult : ℕ∞)) :
    compatible_blowup_sequences (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base K f))
      (SchemeConstructions_1.combine_ideal_sheaf_loci hinv A
        ((T.stable_under_base_changed_endomorphism K f).with_boundary E')).toBlowupSequence_1
      (SchemeConstructions_1.combine_ideal_sheaf_loci hinv A T).toBlowupSequence_1 := by
  have hstrict := boundary_compatibility_of_dimension_le hinv n A L height_ratio_le T hV hP hO K f
    E' hE hV' hP'
  have h_loc_2456 : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').mult = T.mult := by
    rw [SchemeOverField.with_boundary_mult, SchemeOverField.base_change_mult]
  have h_loc_13933 : ((T.stable_under_base_changed_endomorphism K f).with_boundary E').ideal
      = T.ideal.comap (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base K f)) := by
    rw [SchemeOverField.with_boundary_ideal, SchemeOverField.base_change_ideal_eq_comap]
  have h_loc_2182 : ∀ x : ↥((T.stable_under_base_changed_endomorphism K f).with_boundary E').scheme,
      ideal_order_at ((T.stable_under_base_changed_endomorphism K f).with_boundary E').ideal x
        ≤ ((((T.stable_under_base_changed_endomorphism K f).with_boundary E').mult : ℕ) : ℕ∞) := by
    intro x
    rw [h_loc_2456]
    exact h_loc_12522 x
  by_cases hemp : SchemeGeometry_7.order_at_least_locus ((T.stable_under_base_changed_endomorphism K f).with_boundary E').ideal
      ((T.stable_under_base_changed_endomorphism K f).with_boundary E').mult = ∅
  · have hlen' : (SchemeConstructions_1.combine_ideal_sheaf_loci hinv A
        ((T.stable_under_base_changed_endomorphism K f).with_boundary E')).length = 0 :=
      SchemeGeometry_7.SchemeConstructions_1.combined_length_zero hinv (fun d => d ≤ n) A
        ((T.stable_under_base_changed_endomorphism K f).with_boundary E') hV' hP' h_loc_2182 hemp
    have h_loc_4592 : SchemeGeometry_7.order_at_least_locus
        (T.ideal.comap (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base K f))) T.mult = ∅ := by
      rw [h_loc_13933, h_loc_2456] at hemp
      exact hemp
    have : AlgebraicGeometry.Surjective (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base K f)) :=
      SchemeGeometry_7.SchemeBlowups.field_extension_projection_surjective T K f
    have h_loc_22000 : SchemeGeometry_7.order_at_least_locus T.ideal T.mult = ∅ :=
      SchemeGeometry_7.empty_order_locus_of_comap
        (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base K f)) T.ideal T.mult h_loc_4592
    have hlen : (SchemeConstructions_1.combine_ideal_sheaf_loci hinv A T).length = 0 :=
      SchemeGeometry_7.SchemeConstructions_1.combined_length_zero hinv (fun d => d ≤ n) A T hV hP hO
        h_loc_22000
    exact SchemeGeometry_7.compatible_of_lengths_zero _ _ _ hlen' hlen
  · have h_loc_17719 : SchemeConstructions_1.CubicSplittingHeightData (fun d => d ≤ n)
        ((T.stable_under_base_changed_endomorphism K f).with_boundary E') :=
      ⟨hP', h_loc_2182, Set.nonempty_iff_ne_empty.mpr hemp, hV'⟩
    have hct := height_data_of_induction hinv (fun d => d ≤ n) A
      (proper_center_of_stagewise hinv n A L height_ratio_le) (specialization_of_locus_invariance_1 hinv (fun d => d ≤ n) A)
      ((T.stable_under_base_changed_endomorphism K f).with_boundary E') h_loc_17719
    exact (hstrict.compatible_blowup_step_1).finite_blowup_sequence_of_relation
      (SchemeGeometry_7.BlowupSequence_1.compatible_step_of_nontrivial_centers _ hct)

private theorem transform_boundary_idempotent {X : Scheme.{u}} (L : List X.IdealSheafData) :
    SchemeGeometry_7.SchemeOverField.transform_ideal_sheaves (SchemeGeometry_7.SchemeOverField.transform_ideal_sheaves L)
      = SchemeGeometry_7.SchemeOverField.transform_ideal_sheaves L := by
  simp [SchemeGeometry_7.SchemeOverField.transform_ideal_sheaves, List.filter_filter]

private theorem transform_boundary_related {X : Scheme.{u}} (L : List X.IdealSheafData) :
    SchemeGeometry_7.SchemeOverField.boundary_list_relation (SchemeGeometry_7.SchemeConstructions_1.transform_ideal_sheaves_1 L) L := by
  rw [SchemeGeometry_7.SchemeOverField.boundary_relation_iff_transform_eq, transform_ideal_sheaves_eq]
  exact transform_boundary_idempotent L

private theorem normalized_gap_basis_with_boundary (S : SchemeGeometry_7.SchemeOverField.{u})
    (E F : List S.scheme.IdealSheafData)
    (hV : (S.with_boundary E).theta_value_entry_nonvanishing)
    (hFE : SchemeGeometry_7.SchemeOverField.boundary_list_relation F E) :
    (S.with_boundary F).theta_value_entry_nonvanishing := by
  have hEF : SchemeGeometry_7.SchemeOverField.boundary_list_relation E F := hFE.symm
  have h2 : ((S.with_boundary E).with_boundary F).theta_value_entry_nonvanishing := by
    apply SchemeGeometry_7.SchemeOverField.ideal_list_property <;> assumption
  exact h2

theorem boundary_reduction_of_shift
    (hinv : IdealSheafLocusInvariance.{u}) (n : ℕ) (A : ℕ → scheme_parameter_type.{u})
    (L : scheme_parameter_type.{u})
    (height_ratio_le : ∀ j : ℕ, BoundaryBaseChangeCompatibility (fun d => d ≤ n) j (A j) L)
    (hshift : IdealSheafShiftPrinciple (fun d => d ≤ n) A)
    (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hP : T.dim ≤ n)
    (hO : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.structure_morphism_to_spec = q)
    (E' : List Y.IdealSheafData)
    (hE : SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E')
    (hV' : ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing)
    (hP' : ((T.pullback_scheme_data Y q h).with_boundary E').dim ≤ n)
    (h_loc_12522 : ∀ x : ↥((T.pullback_scheme_data Y q h).with_boundary E').scheme,
      ideal_order_at ((T.pullback_scheme_data Y q h).with_boundary E').ideal x ≤ (T.mult : ℕ∞)) :
    compatible_blowup_sequences h
      (SchemeConstructions_1.combine_ideal_sheaf_loci hinv A
        ((T.pullback_scheme_data Y q h).with_boundary E')).toBlowupSequence_1
      (SchemeConstructions_1.combine_ideal_sheaf_loci hinv A T).toBlowupSequence_1 := by
  have hcz : CharZero T.base := by
    cases hV
    assumption
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := by
    cases hV
    assumption
  have exists_chain_preimage : AlgebraicGeometry.Flat h := inferInstance
  have h_loc_14600 : ((T.pullback_scheme_data Y q h).with_boundary E').ideal = T.ideal.comap h :=
    (SchemeGeometry_7.SchemeOverField.with_boundary_ideal (T.pullback_scheme_data Y q h) E').trans
      (SchemeGeometry_7.SchemeOverField.pullback_scheme_data_ideal T Y q h)
  have h_loc_23527 : ((T.pullback_scheme_data Y q h).with_boundary E').mult = T.mult :=
    (SchemeGeometry_7.SchemeOverField.with_boundary_mult (T.pullback_scheme_data Y q h) E').trans
      (SchemeGeometry_7.SchemeOverField.pullback_mult T Y q h)
  have h_loc_13705 : ∀ x : ↥((T.pullback_scheme_data Y q h).with_boundary E').scheme,
      ideal_order_at ((T.pullback_scheme_data Y q h).with_boundary E').ideal x
        ≤ ((((T.pullback_scheme_data Y q h).with_boundary E').mult : ℕ) : ℕ∞) := by
    intro x
    rw [h_loc_23527]
    exact h_loc_12522 x
  have h_mem_816 : SchemeGeometry_7.SchemeConstructions_1.dimension_specialization_condition hinv (fun d => d ≤ n) A := by
    unfold SchemeGeometry_7.SchemeConstructions_1.dimension_specialization_condition
    intros
    apply SchemeGeometry_7.SchemeConstructions_1.smooth_compatibility_of_length_zero hinv
      (fun d => d ≤ n) A
    all_goals assumption
  by_cases hemp : order_at_least_locus T.ideal T.mult = ∅
  · have h_loc_17614 : order_at_least_locus ((T.pullback_scheme_data Y q h).with_boundary E').ideal
        ((T.pullback_scheme_data Y q h).with_boundary E').mult = ∅ := by
      rw [h_loc_14600, h_loc_23527]
      exact SchemeGeometry_7.SchemeConstructions_1.empty_order_locus_comap T hV h hemp
    refine SchemeGeometry_7.compatible_of_lengths_zero h _ _ ?_ ?_
    · exact SchemeGeometry_7.SchemeConstructions_1.combined_length_zero hinv (fun d => d ≤ n) A
        ((T.pullback_scheme_data Y q h).with_boundary E') hV' hP' h_loc_13705 h_loc_17614
    · exact SchemeGeometry_7.SchemeConstructions_1.combined_length_zero hinv (fun d => d ≤ n) A
        T hV hP hO hemp
  · have eva_108 : (order_at_least_locus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hyp : SchemeGeometry_7.SchemeConstructions_1.CubicSplittingHeightData (fun d => d ≤ n) T := ⟨hP, hO, eva_108, hV⟩
    by_cases h_loc_17614 : order_at_least_locus (T.ideal.comap h) T.mult = ∅
    · have h_loc_11224 : order_at_least_locus ((T.pullback_scheme_data Y q h).with_boundary E').ideal
          ((T.pullback_scheme_data Y q h).with_boundary E').mult = ∅ := by
        rw [h_loc_14600, h_loc_23527]
        exact h_loc_17614
      have hz : (SchemeConstructions_1.combine_ideal_sheaf_loci hinv A
          ((T.pullback_scheme_data Y q h).with_boundary E')).length = 0 :=
        SchemeGeometry_7.SchemeConstructions_1.combined_length_zero hinv (fun d => d ≤ n) A
          ((T.pullback_scheme_data Y q h).with_boundary E') hV' hP' h_loc_13705 h_loc_11224
      exact SchemeGeometry_7.SchemeConstructions_1.smooth_compatibility_of_length_zero hinv
        (fun d => d ≤ n) A T hyp Y h
        (SchemeConstructions_1.combine_ideal_sheaf_loci hinv A
          ((T.pullback_scheme_data Y q h).with_boundary E')).toBlowupSequence_1 hz h_loc_17614
    · have h_loc_9559 : (order_at_least_locus ((T.pullback_scheme_data Y q h).with_boundary E').ideal
          ((T.pullback_scheme_data Y q h).with_boundary E').mult).Nonempty := by
        rw [h_loc_14600, h_loc_23527]
        exact Set.nonempty_iff_ne_empty.mpr h_loc_17614
      have h_loc_5645 : SchemeGeometry_7.SchemeConstructions_1.CubicSplittingHeightData (fun d => d ≤ n)
          ((T.pullback_scheme_data Y q h).with_boundary E') := ⟨hP', h_loc_13705, h_loc_9559, hV'⟩
      have h_loc_23073 : (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T).theta_value_entry_nonvanishing := cubic_splitting_height_transfer_1.{u} T hV
      have h_loc_20292 : (SchemeGeometry_7.SchemeConstructions_1.pullback_with_boundary T q h E').theta_value_entry_nonvanishing := by
        unfold SchemeGeometry_7.SchemeConstructions_1.pullback_with_boundary
        exact normalized_gap_basis_with_boundary (T.pullback_scheme_data Y q h) E'
          (SchemeGeometry_7.SchemeConstructions_1.transform_ideal_sheaves_1 E') hV' (transform_boundary_related E')
      have h_loc_11549 : SchemeGeometry_7.SchemeConstructions_1.CubicSplittingHeightData (fun d => d ≤ n)
          (SchemeGeometry_7.SchemeConstructions_1.pullback_with_boundary T q h E') :=
        ⟨hP', h_loc_13705, h_loc_9559, h_loc_20292⟩
      have h_loc_9507 : SchemeGeometry_7.SchemeConstructions_1.CubicSplittingHeightData (fun d => d ≤ n)
          (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T) := hyp.cubic_splitting_height_transfer_1 cubic_splitting_height_transfer_1.{u}
      have h_loc_14091 : (SchemeGeometry_7.SchemeAlgebra.scheme_transform
          (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073).theta_value_entry_nonvanishing :=
        SchemeGeometry_7.BlowupSequence_2.gap_ideal_center_admissibility proper_center_condition (fun d => d ≤ n) _ h_loc_9507
      have h_mem_1051 : (SchemeGeometry_7.SchemeAlgebra.scheme_transform
          (SchemeGeometry_7.SchemeConstructions_1.pullback_with_boundary T q h E') h_loc_20292).theta_value_entry_nonvanishing :=
        SchemeGeometry_7.BlowupSequence_2.gap_ideal_center_admissibility proper_center_condition (fun d => d ≤ n) _ h_loc_11549
      have twice_const_le : AlgebraicGeometry.IsNoetherian
          (SchemeGeometry_7.SchemeAlgebra.scheme_transform
            (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073).scheme := h_loc_14091.is_noetherian_of_ideal_morphism
      have h_le_6114 : AlgebraicGeometry.IsNoetherian
          (SchemeGeometry_7.SchemeAlgebra.scheme_transform
            (SchemeGeometry_7.SchemeConstructions_1.pullback_with_boundary T q h E') h_loc_20292).scheme :=
        h_mem_1051.is_noetherian_of_ideal_morphism
      have h_loc_13307 : AlgebraicGeometry.IsNoetherian
          (SchemeGeometry_7.SchemeAlgebra.finite_local_ideals_1
            (SchemeGeometry_7.SchemeConstructions_1.pullback_with_boundary T q h E') h_loc_20292).lie_word_functional_of_graph_condition :=
        h_mem_1051.is_noetherian_of_ideal_morphism
      have h_loc_21435 : AlgebraicGeometry.IsLocallyNoetherian
          (SchemeGeometry_7.SchemeAlgebra.finite_local_ideals_1
            (SchemeGeometry_7.SchemeConstructions_1.pullback_with_boundary T q h E') h_loc_20292).lie_word_functional_of_graph_condition :=
        inferInstance
      have h_loc_10723 : AlgebraicGeometry.QuasiCompact
          (SchemeGeometry_7.SchemeAlgebra.scheme_transform
            (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073).structure_morphism_to_spec := by
        constructor
        intro U hU double_le_scaled_pow
        have hns : TopologicalSpace.NoetherianSpace
            ↥(SchemeGeometry_7.SchemeAlgebra.scheme_transform
              (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073).scheme := inferInstance
        exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
      have h_loc_10112 : AlgebraicGeometry.QuasiCompact
          (CategoryTheory.CategoryStruct.comp
            (SchemeGeometry_7.SchemeAlgebra.normalized_scheme_projection
              (SchemeGeometry_7.SchemeConstructions_1.pullback_with_boundary T q h E') h_loc_20292) h) := by
        constructor
        intro U hU double_le_scaled_pow
        have hns : TopologicalSpace.NoetherianSpace
            ↥(SchemeGeometry_7.SchemeAlgebra.scheme_transform
              (SchemeGeometry_7.SchemeConstructions_1.pullback_with_boundary T q h E') h_loc_20292).scheme :=
          inferInstance
        exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
      have h_loc_21233 : AlgebraicGeometry.QuasiCompact
          (CategoryTheory.Limits.pullback.snd
            (CategoryTheory.CategoryStruct.comp
              (SchemeGeometry_7.SchemeAlgebra.normalized_scheme_projection
                (SchemeGeometry_7.SchemeConstructions_1.pullback_with_boundary T q h E') h_loc_20292) h)
            (SchemeGeometry_7.SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073)) :=
        property_pullback_snd (P := @AlgebraicGeometry.QuasiCompact.{u}) _ _
          h_loc_10112
      have h_loc_20613 : AlgebraicGeometry.Etale
          (CategoryTheory.Limits.pullback.fst
            (CategoryTheory.CategoryStruct.comp
              (SchemeGeometry_7.SchemeAlgebra.normalized_scheme_projection
                (SchemeGeometry_7.SchemeConstructions_1.pullback_with_boundary T q h E') h_loc_20292) h)
            (SchemeGeometry_7.SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073)) :=
        property_pullback_fst (P := @AlgebraicGeometry.Etale.{u}) _ _
          (SchemeGeometry_7.SchemeAlgebra.etale_normalized_projection (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073)
      have h_loc_8018 := SchemeGeometry_7.dimension_le_of_etale
        (CategoryTheory.Limits.pullback.fst
          (CategoryTheory.CategoryStruct.comp
            (SchemeGeometry_7.SchemeAlgebra.normalized_scheme_projection
              (SchemeGeometry_7.SchemeConstructions_1.pullback_with_boundary T q h E') h_loc_20292) h)
          (SchemeGeometry_7.SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073))
        h_mem_1051.krull_dimension_lt_top
      have h_loc_1484 : (SchemeGeometry_7.SchemeConstructions_1.pullback_with_boundary T q h E').dim
          = (T.pullback_scheme_data Y q h).dim := rfl
      have h_loc_8842 : SchemeGeometry_7.scheme_complexity
          (CategoryTheory.Limits.pullback
            (CategoryTheory.CategoryStruct.comp
              (SchemeGeometry_7.SchemeAlgebra.normalized_scheme_projection
                (SchemeGeometry_7.SchemeConstructions_1.pullback_with_boundary T q h E') h_loc_20292) h)
            (SchemeGeometry_7.SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073))
          ≤ (T.pullback_scheme_data Y q h).dim := by
        refine le_trans h_loc_8018 ?_
        refine le_trans (SchemeGeometry_7.SchemeGeometry_4.transform_dim_le _ h_loc_20292) ?_
        exact le_of_eq h_loc_1484
      exact SchemeGeometry_7.SchemeConstructions_1.induction_rules_of_shift
        hinv (fun d => d ≤ n) (fun _ _ hab hb => le_trans hab hb) A L height_ratio_le hshift
        proper_center_condition ideal_specialization_axioms (modification_of_resolution_principles scheme_resolution_principles.{u})
        scheme_modification_property.{u} (ideal_locus_dimension_induction_1 hinv (fun d => d ≤ n) A) h_mem_816
        (proper_center_of_stagewise hinv n A L height_ratio_le) (specialization_of_locus_invariance_1 hinv (fun d => d ≤ n) A)
        (scheme_algebra_principle (fun d => d ≤ n)) cubic_splitting_height_transfer_1.{u} scheme_construction_property.{u}
        T hV hP hO q h hq E' hE hV' hP' h_loc_23073 h_loc_20292
        (MorphismProperty.comp_mem (@AlgebraicGeometry.QuasiCompact.{u}) _ _ h_loc_21233 h_loc_10723)
        h_loc_8842

theorem bounded_dimension_induction_rules (hinv : IdealSheafLocusInvariance.{u}) (n : ℕ)
    (A : ℕ → scheme_parameter_type.{u}) (L : scheme_parameter_type.{u})
    (height_ratio_le : ∀ j : ℕ, BoundaryBaseChangeCompatibility (fun d => d ≤ n) j (A j) L)
    (hshift : IdealSheafShiftPrinciple (fun d => d ≤ n) A) :
    SchemeConstructions_1.SchemeInductionRules hinv (fun d => d ≤ n) A L := by
  have h_loc_6437 : ProperCenterCondition.{u} := proper_center_condition
  have h_loc_22513 : SchemeConstructions_1.ProperCenterCondition hinv (fun d => d ≤ n) A :=
    proper_center_of_stagewise hinv n A L height_ratio_le
  have h_le_3771 : SchemeConstructions_1.tower_parameter_condition hinv (fun d => d ≤ n) A :=
    specialization_of_locus_invariance_1 hinv (fun d => d ≤ n) A
  refine ⟨scheme_resolution_principles.{u}.center_extension_condition_holds, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro k h_inj_122 W' W p g hg hsurj N μ Mem Z h_loc_16015
    exact @SchemeGeometry_7.scheme_morphism_condition_comp (fun K inst => @SchemeGeometry_7.ideal_restriction_rules K inst)
      ideal_sheaf_resolution_principle.{u} k h_inj_122 W W' p g hg hsurj N μ Mem Z h_loc_16015
  · intro T hV hP hO K hfK h_le_8713 f E' hE hV' hP' h_loc_12522
    exact @bounded_dimension_boundary_compatibility hinv n A L height_ratio_le T hV hP hO K hfK h_le_8713 f E'
      hE hV' hP' h_loc_12522
  · intro T hV hP hO K hfK h_le_8713 f E' hE hV' hP' h_arg_8361
    exact @boundary_compatibility_of_dimension_le hinv n A L height_ratio_le T hV hP hO K hfK h_le_8713 f
      E' hE hV' hP'
  · intro T h pulled_back_operator_condition D i hi
    exact SchemeGeometry_7.SchemeConstructions_1.transform_tower_index_bound hinv A T h pulled_back_operator_condition D i hi
  · intro T h pulled_back_operator_condition hd
    exact SchemeGeometry_7.SchemeConstructions_1.transform_tower_stage_property hinv A h_loc_6437 T h pulled_back_operator_condition hd
  · intro T h pulled_back_operator_condition hd
    have wed_100 : T.theta_value_entry_nonvanishing := h.valid
    have hcz : CharZero T.base := by
      cases wed_100
      assumption
    have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := by
      cases wed_100
      assumption
    have h_finite_134 : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec := wed_100.membership_eq
    have hsurj : AlgebraicGeometry.Surjective (SchemeGeometry_7.SchemeAlgebra.normalized_scheme_projection T wed_100) :=
      SchemeGeometry_7.SchemeConstructions_1.normalized_projection_surjective scheme_resolution_principles.{u} T h
    have h_loc_16264 : SchemeGeometry_7.SchemeConstructions_1.cubic_splitting_scheme_morphism_condition
        (SchemeGeometry_7.SchemeAlgebra.normalized_scheme_projection T wed_100) :=
      SchemeGeometry_7.SchemeGeometry_4.normalized_projection_condition T wed_100
    have h_loc_2456 : 1 ≤ SchemeGeometry_7.SchemeAlgebra.boundary_length_1 T := SchemeGeometry_7.one_le_multiplicity_bound T.mult
    have h_loc_9611 := SchemeGeometry_7.SchemeConstructions_1.transform_tower_stage_property hinv A h_loc_6437 T h pulled_back_operator_condition hd
    exact SchemeGeometry_7.smooth_normalized_scheme hinv (fun d => d ≤ n) A T h h_loc_16264 h_loc_2456 pulled_back_operator_condition hd h_loc_9611.1 h_loc_9611.2
      (fun D i hi =>
        SchemeGeometry_7.SchemeConstructions_1.transform_tower_index_bound hinv A T h pulled_back_operator_condition D i hi)
  · intro T hV pulled_back_operator_condition I m hm
    exact tower_conditions_of_filtered_boundary T hV pulled_back_operator_condition I m hm
  · intro T hV hO s i hi x
    exact SchemeGeometry_7.SchemeConstructions_1.stage_ideal_order_bound h_loc_6437 T hV hO s i hi x
  · intro T hV hP hO Y q g h_loc_4832 hq E' hE hV' hP' h_loc_12522
    exact @boundary_reduction_of_shift hinv n A L height_ratio_le hshift T hV hP hO Y q g h_loc_4832
      hq E' hE hV' hP' h_loc_12522
  · intro T hV hP hO Y q g h_loc_4832 h_arg_3193 hq E' hE hV' hP' h_loc_12522
    have hpb := @boundary_reduction_of_shift hinv n A L height_ratio_le hshift T hV hP hO Y q g
      h_loc_4832 hq E' hE hV' hP' h_loc_12522
    refine @SchemeGeometry_7.compatible_blowup_sequences.scheme_data_compatible_of_proper_centers _ _ _ h_arg_3193 _ _ hpb ?_
    intro i hi
    by_cases hemp : SchemeGeometry_7.order_at_least_locus T.ideal T.mult = ∅
    · exfalso
      have hlen : (SchemeGeometry_7.SchemeConstructions_1.combine_ideal_sheaf_loci hinv A T).toBlowupSequence_1.length = 0 :=
        SchemeGeometry_7.SchemeConstructions_1.combined_length_zero hinv (fun d => d ≤ n) A T hV hP hO
          hemp
      omega
    · have eva_108 : (SchemeGeometry_7.order_at_least_locus T.ideal T.mult).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hemp
      have hyp : SchemeGeometry_7.SchemeConstructions_1.CubicSplittingHeightData (fun d => d ≤ n) T := ⟨hP, hO, eva_108, hV⟩
      obtain ⟨exists_continuous_polynomial_divided_difference, h_diff_20, heq⟩ :=
        SchemeGeometry_7.SchemeConstructions_1.exists_tower_of_reduction h_loc_22513 h_le_3771 cubic_splitting_height_transfer_1.{u}
          scheme_construction_property.{u} T hyp
      rw [heq] at hi ⊢
      refine h_diff_20.center_ne_top_of_compatible ?_ i hi
      intro l hl
      exact h_loc_22513.finite_type_scheme_reduction (SchemeGeometry_7.SchemeGeometry_1.cubic_splitting_height_transfer T)
        (hyp.cubic_splitting_height_transfer_1 cubic_splitting_height_transfer_1.{u}) l hl
  · intro T h
    exact SchemeGeometry_7.SchemeConstructions_1.flat_normalized_projection T h
  · intro T h
    exact SchemeGeometry_7.SchemeConstructions_1.normalized_projection_surjective scheme_resolution_principles.{u} T h
  · intro T hV Y q e five_dimensional_bracket hq J blo_104 ε hε
    exact @SchemeGeometry_7.SchemeConstructions_1.ideal_subscheme_pullback_condition T hV Y q e five_dimensional_bracket hq J blo_104 ε hε
  · intro T wed_100 hm
    exact SchemeGeometry_7.SchemeConstructions_1.gap_basis_ideal_of_mult_one T wed_100 hm
  · exact cubic_splitting_height_transfer_1.{u}
  · intro T hV h_arg_5648 Y q e five_dimensional_bracket _hq hD
    exact @normalized_gap_basis_singleton_ker T hV Y e five_dimensional_bracket hD

theorem specialization_of_shift_1 (hinv : IdealSheafLocusInvariance.{u}) (n : ℕ)
    (A : ℕ → scheme_parameter_type.{u}) (L L' : scheme_parameter_type.{u})
    (hei_109 : MarkedReductionCertificate (fun d => d < n) L L')
    (height_ratio_le : ∀ j : ℕ, BoundaryBaseChangeCompatibility (fun d => d ≤ n) j (A j) L)
    (hshift : IdealSheafShiftPrinciple (fun d => d ≤ n) A) :
    IdealSequenceCertificate (fun d => d ≤ n) (SchemeConstructions_1.combine_ideal_sheaf_loci hinv A) L :=
  SchemeGeometry_7.SchemeConstructions_1.specialization_of_shift_1 hinv n A L L' hei_109 height_ratio_le
    (proper_center_of_stagewise hinv n A L height_ratio_le)
    (bounded_dimension_induction_rules hinv n A L height_ratio_le hshift)

theorem marked_reduction_boundary_compatibility
    (hres : scheme_resolution_property_3.{u}) :
    ∀ (n : ℕ) (A : ℕ → scheme_parameter_type.{u}) (L L' : scheme_parameter_type.{u}),
      MarkedReductionCertificate (fun d => d < n) L L' →
      (∀ j : ℕ, BoundaryBaseChangeCompatibility (fun d => d ≤ n) j (A j) L) →
      IdealSheafShiftPrinciple (fun d => d ≤ n) A →
      IdealSequenceCertificate (fun d => d ≤ n) ((scheme_data_of_resolution hres).specialization_parameter A) L := by
  intro n A L L' hei_109 height_ratio_le hshift
  have h : IdealSequenceCertificate (fun d => d ≤ n)
      (SchemeConstructions_1.combine_ideal_sheaf_loci ideal_locus_invariance.{u} A) L :=
    specialization_of_shift_1 ideal_locus_invariance.{u} n A L L' hei_109 height_ratio_le hshift
  have heq : (scheme_data_of_resolution hres).specialization_parameter A
      = SchemeConstructions_1.combine_ideal_sheaf_loci ideal_locus_invariance.{u} A := by
    funext T
    rfl
  rw [heq]
  exact h

theorem boundary_base_change_induction_1
    (hres : scheme_resolution_property_3.{u}) :
    ∀ (n : ℕ) (A : ℕ → scheme_parameter_type.{u}) (L L' : scheme_parameter_type.{u}),
      MarkedReductionCertificate (fun d => d < n) L L' →
      (∀ j : ℕ, BoundaryBaseChangeCompatibility (fun d => d ≤ n) j (A j) L) →
      IdealSheafShiftPrinciple (fun d => d ≤ n) A →
      IdealSequenceCertificate (fun d => d ≤ n) ((scheme_data_of_resolution hres).specialization_parameter A) L :=
  marked_reduction_boundary_compatibility hres
