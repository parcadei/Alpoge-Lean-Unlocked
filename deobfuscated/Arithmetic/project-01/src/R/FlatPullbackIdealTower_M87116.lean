import Mathlib
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.BoundaryIdealFactorization_M28420
import R.ExistsRootReflectionMatrix_M99844
import R.ExistsPrimeLeOfDerivativeDetNotMem_M16430
import R.TowerOfCentersLength_M04346
import R.ExistsBoundAfterMatrixMap_M81686
import R.EventuallySiegelFamilyEstimate_M85715
import R.EventuallySiegelFamilyEstimate_M11996
import R.CubicSplittingHeightTransfer_M17238
import R.FiniteTypeSchemeReduction_M23214
import R.ProjectionLocallyOfFiniteType_M62783
import R.CubicSplittingHeightData_M29989
import R.TerminalBoundaryBound_M96559
import R.SmoothOfIsPullback_M58775
import R.ProperCenterCondition_M47130
import R.LocallyNoetherianTowerObj_M62695
import R.BoundaryRelationCongrRight_M51299
import R.BoundaryLengthLeTerminal_M44925
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemePoint

variable (P : ℕ → Prop) (A : ℕ → scheme_parameter_type.{u}) (polar_bilinear_form : scheme_parameter_type.{u})
  (S : SchemeOverField.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
  (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
  (s' : IdealSheafTowerWithProjections (SchemeGeometry_3.pullback_scheme_with_ideal S q).structure_morphism_to_spec (SchemeGeometry_3.pullback_scheme_with_ideal S q).ideal
      (SchemeGeometry_3.pullback_scheme_with_ideal S q).mult (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary)
  (IsHypersurfacePresentation : ReindexedSchemeTowerMap q s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
  (h_loc_16636 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
  (h_finite_37 : AlgebraicGeometry.LocallyOfFiniteType
    (s'.proj s'.length ≫ (SchemeGeometry_3.pullback_scheme_with_ideal S q).structure_morphism_to_spec))

theorem flat_pullback_ideal_tower
    (h_loc_6437 : ProperCenterCondition.{u})
    (hV : S.theta_value_entry_nonvanishing) (hV' : (SchemeGeometry_3.pullback_scheme_with_ideal S q).theta_value_entry_nonvanishing)
    (H : S.scheme.IdealSheafData) :
    SchemeGeometry_1.terminal_transform s' (H.comap q)
      = (SchemeGeometry_1.terminal_transform s H).comap IsHypersurfacePresentation.terminal_tower_map := by
  have : AlgebraicGeometry.Flat q := inferInstance
  have h1 : SchemeGeometry_1.terminal_transform s' (H.comap q) = s'.eventually_siegel_family_estimate s'.length (H.comap q) := by
    rw [SchemeGeometry_1.terminal_transform_eq_iterate, BlowupSequence_2.iterated_transform_eq_tower]
  have h2 : SchemeGeometry_1.terminal_transform s H = s.eventually_siegel_family_estimate s.length H := by
    rw [SchemeGeometry_1.terminal_transform_eq_iterate, BlowupSequence_2.iterated_transform_eq_tower]
  rw [h1, h2]
  exact (SchemeGeometry_3.terminal_transform_comap S q s s' IsHypersurfacePresentation h_loc_6437 hV hV' H).symm

include IsHypersurfacePresentation in
theorem boundary_base_change_zero
    (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (h_loc_6437 : ProperCenterCondition.{u})
    (hspec : BoundaryBaseChangeCompatibility P 0 (A 0) polar_bilinear_form)
    (H : S.scheme.IdealSheafData)
    (hV : S.theta_value_entry_nonvanishing) (hV' : (SchemeGeometry_3.pullback_scheme_with_ideal S q).theta_value_entry_nonvanishing)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (h_loc_12522 : ∀ x : ↥(SchemeGeometry_3.pullback_scheme_with_ideal S q).scheme,
      ideal_order_at (SchemeGeometry_3.pullback_scheme_with_ideal S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (h_loc_19050 : (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636
        [SchemeGeometry_1.terminal_transform s H] S.boundary.length).dim ≤ T.dim)
    (h_loc_16544 : P (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636
        [SchemeGeometry_1.terminal_transform s H] S.boundary.length).dim)
    (hVU : (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636
        [SchemeGeometry_1.terminal_transform s H] S.boundary.length).theta_value_entry_nonvanishing)
    (h_loc_12345 : (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37
        [SchemeGeometry_1.terminal_transform s' (H.comap q)]
        (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length).dim ≤ T.dim)
    (h_loc_15150 : P (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37
        [SchemeGeometry_1.terminal_transform s' (H.comap q)]
        (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length).dim)
    (hVU' : (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37
        [SchemeGeometry_1.terminal_transform s' (H.comap q)]
        (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length).theta_value_entry_nonvanishing)
    (hsep : BlowupSequence_2.tower_stage_condition_1 S s S.boundary.length)
    (h_loc_24606 : BlowupSequence_2.tower_stage_condition_1 (SchemeGeometry_3.pullback_scheme_with_ideal S q) s'
      (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length) :
    compatible_blowup_sequences q
      (SchemeGeometry_1.extend_tower_with_ideals hinv T (fun S₀ _ i => A i S₀) (SchemeGeometry_3.pullback_scheme_with_ideal S q) s'
        [SchemeGeometry_1.terminal_transform s' (H.comap q)]
        (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length 0).boundary_tower_of_maximal.toBlowupSequence_1
      (SchemeGeometry_1.extend_tower_with_ideals hinv T (fun S₀ _ i => A i S₀) S s
        [SchemeGeometry_1.terminal_transform s H] S.boundary.length 0).boundary_tower_of_maximal.toBlowupSequence_1 := by
  have : AlgebraicGeometry.Flat q := inferInstance
  have h_loc_893 : AlgebraicGeometry.Smooth IsHypersurfacePresentation.terminal_tower_map := ReindexedSchemeTowerMap.smooth_terminal_tower_map IsHypersurfacePresentation
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structure_morphism_to_spec) :=
    BlowupSequence_2.smooth_tower_stages h_loc_6437 S hV s s.length le_rfl
  have h_finite_124 : SchemeGeometry_1.terminal_transform s' (H.comap q)
      = (SchemeGeometry_1.terminal_transform s H).comap IsHypersurfacePresentation.terminal_tower_map :=
    flat_pullback_ideal_tower S q s s' IsHypersurfacePresentation h_loc_6437 hV hV' H
  have hlist : List.map (fun Z : (s.obj s.length).IdealSheafData => Z.comap IsHypersurfacePresentation.terminal_tower_map)
      [SchemeGeometry_1.terminal_transform s H] = [SchemeGeometry_1.terminal_transform s' (H.comap q)] :=
    congrArg (fun Z => [Z]) h_finite_124.symm
  have h_loc_14014 : SchemeOverField.boundary_list_relation
      (List.map (fun Z : (s.obj s.length).IdealSheafData => Z.comap IsHypersurfacePresentation.terminal_tower_map)
        (List.drop S.boundary.length (s.boundary s.length)))
      (List.drop (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length (s'.boundary s'.length)) :=
    SchemeGeometry_3.boundary_list_relation_symm
      (SchemeGeometry_3.pullback_boundary_drop S q s s' IsHypersurfacePresentation h_loc_6437 hV hV')
  have e1 : ((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [SchemeGeometry_1.terminal_transform s H]
        S.boundary.length).pullback_scheme_data (s'.obj s'.length)
      (IsHypersurfacePresentation.terminal_tower_map ≫ (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [SchemeGeometry_1.terminal_transform s H]
        S.boundary.length).structure_morphism_to_spec) IsHypersurfacePresentation.terminal_tower_map).boundary
      = List.map (fun D => D.comap IsHypersurfacePresentation.terminal_tower_map)
        (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [SchemeGeometry_1.terminal_transform s H]
          S.boundary.length).boundary :=
    SchemeOverField.pullback_boundary_eq_map _ _ _ _
  have e2 := SchemeAlgebra.terminal_boundary_bound S s h_loc_16636
    [SchemeGeometry_1.terminal_transform s H] S.boundary.length
  have spe_100 := SchemeAlgebra.terminal_boundary_bound (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37
    [SchemeGeometry_1.terminal_transform s' (H.comap q)] (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length
  have hbe : SchemeOverField.boundary_list_relation
      ((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [SchemeGeometry_1.terminal_transform s H]
          S.boundary.length).pullback_scheme_data (s'.obj s'.length)
        (IsHypersurfacePresentation.terminal_tower_map ≫ (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [SchemeGeometry_1.terminal_transform s H]
          S.boundary.length).structure_morphism_to_spec) IsHypersurfacePresentation.terminal_tower_map).boundary
      (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37
        [SchemeGeometry_1.terminal_transform s' (H.comap q)]
        (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length).boundary := by
    rw [e1, e2, spe_100, h_finite_124]
    exact SchemeGeometry_3.boundary_relation_cons h_loc_14014
  have h_loc_24431 : List.take (0 + 1)
        (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37
          [SchemeGeometry_1.terminal_transform s' (H.comap q)]
          (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length).boundary
      = List.take (0 + 1)
        ((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [SchemeGeometry_1.terminal_transform s H]
            S.boundary.length).pullback_scheme_data (s'.obj s'.length)
          (IsHypersurfacePresentation.terminal_tower_map ≫ (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [SchemeGeometry_1.terminal_transform s H]
            S.boundary.length).structure_morphism_to_spec) IsHypersurfacePresentation.terminal_tower_map).boundary := by
    have t : [SchemeGeometry_1.terminal_transform s' (H.comap q)]
        = [(SchemeGeometry_1.terminal_transform s H).comap IsHypersurfacePresentation.terminal_tower_map] := congrArg (fun Z => [Z]) h_finite_124
    rw [e1, e2, spe_100]
    exact t
  have h_lt_414 : 0 < (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [SchemeGeometry_1.terminal_transform s H]
      S.boundary.length).boundary.length := by
    rw [e2]
    simp
  have h_lt_226 : 0 < (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37
      [SchemeGeometry_1.terminal_transform s' (H.comap q)]
      (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length).boundary.length := by
    rw [spe_100]
    simp
  have h_loc_13606 := SchemeConstructions.normalized_scheme_center h_loc_6437 S hV hm hO s h_loc_16636
    [SchemeGeometry_1.terminal_transform s H] S.boundary.length hVU
  have h_loc_16229 := SchemeConstructions.boundary_sequence_finite_type_criterion h_loc_6437 S hV hm hO s h_loc_16636
    [SchemeGeometry_1.terminal_transform s H] S.boundary.length hVU
  have h_loc_24630 := SchemeConstructions.normalized_scheme_center h_loc_6437 (SchemeGeometry_3.pullback_scheme_with_ideal S q) hV' hm h_loc_12522 s'
    h_finite_37 [SchemeGeometry_1.terminal_transform s' (H.comap q)]
    (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length hVU'
  have hpb := SchemeGeometry_3.terminal_pullback_compatibility S q s s' IsHypersurfacePresentation h_loc_6437 hV hV' h_loc_16636 h_finite_37 eval2_smul_of_is_homogeneous
    [SchemeGeometry_1.terminal_transform s H] S.boundary.length
    (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length
  have h_loc_3752 : List.append
        (List.map (fun Z : (s.obj s.length).IdealSheafData => Z.comap IsHypersurfacePresentation.terminal_tower_map)
          [SchemeGeometry_1.terminal_transform s H])
        (List.drop (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length (s'.boundary s'.length))
      = (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37
          [SchemeGeometry_1.terminal_transform s' (H.comap q)]
          (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length).boundary :=
    (congrArg (fun L => List.append L
      (List.drop (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length (s'.boundary s'.length)))
      hlist).trans spe_100.symm
  have h_loc_12758 :
      ((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [SchemeGeometry_1.terminal_transform s H]
          S.boundary.length).pullback_scheme_data (s'.obj s'.length)
        (IsHypersurfacePresentation.terminal_tower_map ≫ (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [SchemeGeometry_1.terminal_transform s H]
          S.boundary.length).structure_morphism_to_spec) IsHypersurfacePresentation.terminal_tower_map).with_boundary
        (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37
          [SchemeGeometry_1.terminal_transform s' (H.comap q)]
          (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length).boundary
      = SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37
          [SchemeGeometry_1.terminal_transform s' (H.comap q)]
          (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length :=
    ((congrArg (fun L =>
        ((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [SchemeGeometry_1.terminal_transform s H]
            S.boundary.length).pullback_scheme_data (s'.obj s'.length)
          (IsHypersurfacePresentation.terminal_tower_map ≫ (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [SchemeGeometry_1.terminal_transform s H]
            S.boundary.length).structure_morphism_to_spec) IsHypersurfacePresentation.terminal_tower_map).with_boundary L) h_loc_3752).symm.trans hpb).trans
      (congrArg (fun E => SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37 E
        (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length) hlist)
  have h_loc_8928 : ∀ W : SchemeOverField.{u},
      W = SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37
        [SchemeGeometry_1.terminal_transform s' (H.comap q)]
        (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length → W.theta_value_entry_nonvanishing := by
    intro W hW
    subst hW
    exact hVU'
  have h_loc_12945 : ∀ W : SchemeOverField.{u},
      W = SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37
        [SchemeGeometry_1.terminal_transform s' (H.comap q)]
        (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length → P W.dim := by
    intro W hW
    subst hW
    exact h_loc_15150
  have h_loc_7362 : ∀ W : SchemeOverField.{u},
      W = SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37
        [SchemeGeometry_1.terminal_transform s' (H.comap q)]
        (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length → W.admissible_scheme_with_ideal := by
    intro W hW
    subst hW
    exact h_loc_24630
  have h_loc_292 : ∀ W : SchemeOverField.{u},
      W = SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37
        [SchemeGeometry_1.terminal_transform s' (H.comap q)]
        (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length → 0 < W.boundary.length := by
    intro W hW
    subst hW
    exact h_lt_226
  have h_loc_3458 : ∀ W : SchemeOverField.{u},
      W = SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37
        [SchemeGeometry_1.terminal_transform s' (H.comap q)]
        (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length →
      ∀ hft : AlgebraicGeometry.LocallyOfFiniteType W.structure_morphism_to_spec, W.finite_type_ideal_condition hft := by
    intro W hW hft
    subst hW
    exact SchemeConstructions.boundary_sequence_finite_type_criterion h_loc_6437 (SchemeGeometry_3.pullback_scheme_with_ideal S q) hV' hm h_loc_12522 s' h_finite_37
      [SchemeGeometry_1.terminal_transform s' (H.comap q)]
      (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length hVU'
  have h_loc_3224 := @BoundaryBaseChangeCompatibility.char_zero_scheme_condition_2 P 0 (A 0) polar_bilinear_form hspec
    (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [SchemeGeometry_1.terminal_transform s H] S.boundary.length)
    hVU h_loc_16544 h_loc_13606 h_loc_16229 h_lt_414 (s'.obj s'.length)
    (IsHypersurfacePresentation.terminal_tower_map ≫ (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [SchemeGeometry_1.terminal_transform s H]
      S.boundary.length).structure_morphism_to_spec) IsHypersurfacePresentation.terminal_tower_map (ReindexedSchemeTowerMap.smooth_terminal_tower_map IsHypersurfacePresentation) rfl
    (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37
      [SchemeGeometry_1.terminal_transform s' (H.comap q)]
      (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length).boundary
    hbe h_loc_24431 (h_loc_8928 _ h_loc_12758) (h_loc_12945 _ h_loc_12758) (h_loc_7362 _ h_loc_12758) (h_loc_3458 _ h_loc_12758 _)
    (h_loc_292 _ h_loc_12758)
  have hp : IsHypersurfacePresentation.terminal_tower_map ≫ (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636
        [SchemeGeometry_1.terminal_transform s H] S.boundary.length).structure_morphism_to_spec
      = (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37
          [SchemeGeometry_1.terminal_transform s' (H.comap q)]
          (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length).structure_morphism_to_spec :=
    (congrArg (fun mm => IsHypersurfacePresentation.terminal_tower_map ≫ mm)
        (SchemeAlgebra.terminal_scheme_property S s h_loc_16636
          [SchemeGeometry_1.terminal_transform s H] S.boundary.length)).trans
      ((SchemeGeometry_3.terminal_map_naturality S q s s' IsHypersurfacePresentation).trans
        (SchemeAlgebra.terminal_scheme_property (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37
          [SchemeGeometry_1.terminal_transform s' (H.comap q)]
          (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length).symm)
  have hI : (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [SchemeGeometry_1.terminal_transform s H]
        S.boundary.length).ideal.comap IsHypersurfacePresentation.terminal_tower_map
      = (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37
          [SchemeGeometry_1.terminal_transform s' (H.comap q)]
          (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length).ideal :=
    (congrArg (fun J => J.comap IsHypersurfacePresentation.terminal_tower_map)
        (SchemeConstructions.terminal_scheme_with_extra_boundary S s h_loc_16636
          [SchemeGeometry_1.terminal_transform s H] S.boundary.length)).trans
      ((SchemeGeometry_3.terminal_pullback_smoothness S q s s' IsHypersurfacePresentation h_loc_6437 hV hV' h_loc_16636 h_finite_37 eval2_smul_of_is_homogeneous).trans
        (SchemeConstructions.terminal_scheme_with_extra_boundary (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37
          [SchemeGeometry_1.terminal_transform s' (H.comap q)]
          (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length).symm)
  have par_101 : (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [SchemeGeometry_1.terminal_transform s H]
        S.boundary.length).mult
      = (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37
          [SchemeGeometry_1.terminal_transform s' (H.comap q)]
          (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length).mult :=
    (SchemeAlgebra.tower_finite_type_reduction S s h_loc_16636
        [SchemeGeometry_1.terminal_transform s H] S.boundary.length).trans
      (SchemeAlgebra.tower_finite_type_reduction (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37
        [SchemeGeometry_1.terminal_transform s' (H.comap q)]
        (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length).symm
  have inner : compatible_blowup_sequences IsHypersurfacePresentation.terminal_tower_map
      (A 0 (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37
          [SchemeGeometry_1.terminal_transform s' (H.comap q)]
          (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length)).toBlowupSequence_1
      (A 0 (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [SchemeGeometry_1.terminal_transform s H]
          S.boundary.length)).toBlowupSequence_1 :=
    scheme_parameter_base_change (A 0) _ _ _ _ IsHypersurfacePresentation.terminal_tower_map _ _ _ _ _ _ _ _ hp hI par_101 rfl h_loc_3224
  have h_lt_364 : 0 < ([SchemeGeometry_1.terminal_transform s H] ++
      (s.boundary s.length).drop S.boundary.length).length := by simp
  have h_lt_1180 : 0 < ([SchemeGeometry_1.terminal_transform s' (H.comap q)] ++
      (s'.boundary s'.length).drop (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length).length := by simp
  obtain ⟨uniform_intermediate_valuation_condition_1, heq, -⟩ := SchemeConstructions.specialization_by_dimension_induction h_loc_6437 hinv T P A polar_bilinear_form 0 hspec
    (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl) S hV hm hO s
    [SchemeGeometry_1.terminal_transform s H] S.boundary.length h_loc_16636 h_loc_19050 h_loc_16544 hVU h_lt_364
    (SchemeModification.terminal_order_locus_disjoint_boundary_prefix S s S.boundary.length hsep)
  obtain ⟨h_le_3028, heq', -⟩ := SchemeConstructions.specialization_by_dimension_induction h_loc_6437 hinv T P A polar_bilinear_form 0 hspec
    (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl) (SchemeGeometry_3.pullback_scheme_with_ideal S q) hV' hm h_loc_12522 s'
    [SchemeGeometry_1.terminal_transform s' (H.comap q)] (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length
    h_finite_37 h_loc_12345 h_loc_15150 hVU' h_lt_1180
    (SchemeModification.terminal_order_locus_disjoint_boundary_prefix (SchemeGeometry_3.pullback_scheme_with_ideal S q) s'
      (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length h_loc_24606)
  rw [heq, heq']
  exact base_change_ideal_compatibility q s _ s' _ hinv IsHypersurfacePresentation
    (inner.nonempty_reindexed_tower_map.some.toData_1)

include IsHypersurfacePresentation in
def proper_center_specialization
    (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (h_loc_6437 : ProperCenterCondition.{u})
    (hspec : BoundaryBaseChangeCompatibility P 0 (A 0) polar_bilinear_form)
    (H : S.scheme.IdealSheafData)
    (hV : S.theta_value_entry_nonvanishing) (hV' : (SchemeGeometry_3.pullback_scheme_with_ideal S q).theta_value_entry_nonvanishing)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (h_loc_12522 : ∀ x : ↥(SchemeGeometry_3.pullback_scheme_with_ideal S q).scheme,
      ideal_order_at (SchemeGeometry_3.pullback_scheme_with_ideal S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (h_loc_19050 : (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636
        [SchemeGeometry_1.terminal_transform s H] S.boundary.length).dim ≤ T.dim)
    (h_loc_16544 : P (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636
        [SchemeGeometry_1.terminal_transform s H] S.boundary.length).dim)
    (hVU : (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636
        [SchemeGeometry_1.terminal_transform s H] S.boundary.length).theta_value_entry_nonvanishing)
    (h_loc_12345 : (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37
        [SchemeGeometry_1.terminal_transform s' (H.comap q)]
        (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length).dim ≤ T.dim)
    (h_loc_15150 : P (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37
        [SchemeGeometry_1.terminal_transform s' (H.comap q)]
        (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length).dim)
    (hVU' : (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37
        [SchemeGeometry_1.terminal_transform s' (H.comap q)]
        (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length).theta_value_entry_nonvanishing)
    (hsep : BlowupSequence_2.tower_stage_condition_1 S s S.boundary.length)
    (h_loc_24606 : BlowupSequence_2.tower_stage_condition_1 (SchemeGeometry_3.pullback_scheme_with_ideal S q) s'
      (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length) :
    ReindexedSchemeTowerMap q
      (SchemeGeometry_1.extend_tower_with_ideals hinv T (fun S₀ _ i => A i S₀) (SchemeGeometry_3.pullback_scheme_with_ideal S q) s'
        [SchemeGeometry_1.terminal_transform s' (H.comap q)]
        (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary.length 0).boundary_tower_of_maximal.toBlowupSequence_1
      (SchemeGeometry_1.extend_tower_with_ideals hinv T (fun S₀ _ i => A i S₀) S s
        [SchemeGeometry_1.terminal_transform s H] S.boundary.length 0).boundary_tower_of_maximal.toBlowupSequence_1 :=
  (compatible_blowup_sequences.nonempty_reindexed_tower_map
    (boundary_base_change_zero (P := P) (A := A) (polar_bilinear_form := polar_bilinear_form) (S := S) (q := q)
      (s := s) (s' := s') (IsHypersurfacePresentation := IsHypersurfacePresentation) (h_loc_16636 := h_loc_16636) (h_finite_37 := h_finite_37)
      (hinv := hinv) (T := T) (h_loc_6437 := h_loc_6437) (hspec := hspec) (H := H)
      (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (h_loc_12522 := h_loc_12522)
      (h_loc_19050 := h_loc_19050) (h_loc_16544 := h_loc_16544) (hVU := hVU)
      (h_loc_12345 := h_loc_12345) (h_loc_15150 := h_loc_15150) (hVU' := hVU')
      (hsep := hsep) (h_loc_24606 := h_loc_24606))).some

end SchemePoint

end SchemeGeometry_7

end
