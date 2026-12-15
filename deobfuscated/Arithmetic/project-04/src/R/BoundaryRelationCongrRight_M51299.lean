import Mathlib
import R.MemOrderAtLeastLocus_M29553
import R.FiniteBlowupSequenceOfRelation_M78985
import R.StableUnderBaseChangedEndomorphism_M91027
import R.NoetherianTowerStage_M68916
import R.BoundaryIdealFactorization_M28420
import R.ExistsRootReflectionMatrix_M99844
import R.ExistsPrimeLeOfDerivativeDetNotMem_M16430
import R.TowerOfCentersLength_M04346
import R.ExistsBoundAfterMatrixMap_M81686
import R.EventuallySiegelFamilyEstimate_M11996
import R.IdealMorphismTransport_M92362
import R.ResolutionStepOfSmooth_M49351
import R.CubicSplittingHeightTransfer_M17238
import R.CubicSplittingHeightData_M29989
import R.TerminalBoundaryBound_M96559
import R.SmoothOfIsPullback_M58775
import R.ProperCenterCondition_M47130
import R.BoundaryLengthLeTerminal_M44925
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.IdealListProperty_M16639
import R.StableUnderBaseChangedEndomorphism_M27649

universe u v

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace ideal_locus_dimension_induction

private theorem take_append_get_cons_drop {α : Type v} (L : List α) (i : ℕ)
    (h : i < L.length) : L.take i ++ L[i] :: L.drop (i + 1) = L := by
  rw [List.cons_getElem_drop_succ, List.take_append_drop]

private theorem boundary_relation_congr_right {X : Scheme.{u}} (L₁ L₂ L₂' : List X.IdealSheafData)
    (h : L₂ = L₂') (hbe : SchemeOverField.boundary_list_relation L₁ L₂') :
    SchemeOverField.boundary_list_relation L₁ L₂ := by
  subst h
  exact hbe

private theorem boundary_relation_of_eq {X : Scheme.{u}} (L₁ L₁' L₂ L₂' : List X.IdealSheafData)
    (h₁ : L₁ = L₁') (h₂ : L₂ = L₂') (hbe : SchemeOverField.boundary_list_relation L₁' L₂') :
    SchemeOverField.boundary_list_relation L₁ L₂ := by
  subst h₁
  subst h₂
  exact hbe

private theorem compatible_blowup_sequences_congr {X₀ Y₀ : Scheme.{u}} (φ : Y₀ ⟶ X₀) (h_arg_1550 : BlowupSequence_1 X₀)
    {t₁ t₂ : BlowupSequence_1 Y₀} (h : t₁ = t₂) (hp : compatible_blowup_sequences φ t₁ h_arg_1550) :
    compatible_blowup_sequences φ t₂ h_arg_1550 := by
  subst h
  exact hp

private theorem open_restriction_sequences_compatible (F : scheme_parameter_type.{u}) {X₀ : Scheme.{u}}
    (h_arg_1550 : BlowupSequence_1 X₀) {T₁ T₂ : SchemeOverField.{u}} (h : T₁ = T₂)
    (φ₁ : T₁.scheme ⟶ X₀) (φ₂ : T₂.scheme ⟶ X₀) (hφ : HEq φ₁ φ₂)
    (hp : compatible_blowup_sequences φ₁ (F T₁).toBlowupSequence_1 h_arg_1550) :
    compatible_blowup_sequences φ₂ (F T₂).toBlowupSequence_1 h_arg_1550 := by
  subst h
  have hee : φ₁ = φ₂ := eq_of_heq hφ
  subst hee
  exact hp

private theorem normalized_basis_congr {T₁ T₂ : SchemeOverField.{u}} (h : T₁ = T₂) (wed_100 : T₂.theta_value_entry_nonvanishing) :
    T₁.theta_value_entry_nonvanishing := by
  subst h
  exact wed_100

private theorem dimension_predicate_congr {T₁ T₂ : SchemeOverField.{u}} (h : T₁ = T₂) (P : ℕ → Prop)
    (hp : P T₂.dim) : P T₁.dim := by
  subst h
  exact hp

private theorem admissibility_congr {T₁ T₂ : SchemeOverField.{u}} (h : T₁ = T₂)
    (ho : T₂.admissible_scheme_with_ideal) : T₁.admissible_scheme_with_ideal := by
  subst h
  exact ho

private theorem locally_finite_type_congr {T₁ T₂ : SchemeOverField.{u}} (h : T₁ = T₂)
    (h₂ : AlgebraicGeometry.LocallyOfFiniteType T₂.structure_morphism_to_spec) :
    AlgebraicGeometry.LocallyOfFiniteType T₁.structure_morphism_to_spec := by
  subst h
  exact h₂

private theorem finite_type_ideal_congr {T₁ T₂ : SchemeOverField.{u}} (h : T₁ = T₂)
    (h₁ : AlgebraicGeometry.LocallyOfFiniteType T₁.structure_morphism_to_spec)
    (h₂ : AlgebraicGeometry.LocallyOfFiniteType T₂.structure_morphism_to_spec)
    (hd : T₂.finite_type_ideal_condition h₂) : T₁.finite_type_ideal_condition h₁ := by
  subst h
  exact hd

private theorem shift_boundary_index
    (P : ℕ → Prop) (A : ℕ → scheme_parameter_type.{u}) (j c : ℕ)
    (hshift : IdealSheafShiftPrinciple P A)
    (W : SchemeOverField.{u}) (h_inj_58 : P W.dim) (h_mem_566 : W.admissible_scheme_with_ideal)
    (h_finite_91 : AlgebraicGeometry.LocallyOfFiniteType W.structure_morphism_to_spec) (h_loc_7224 : W.finite_type_ideal_condition h_finite_91)
    (E₁ E₂ E₁' E₂' : List W.scheme.IdealSheafData) (Isr_100 : W.scheme.IdealSheafData)
    (h_arg_11644 : SchemeOverField.boundary_list_relation E₁ E₁')
    (h_arg_11065 : SchemeOverField.boundary_list_relation E₂ E₂')
    (hlen : E₁.length = j) (hlen' : E₁'.length = c)
    (hV1 : (W.with_boundary (E₁ ++ Isr_100 :: E₂)).theta_value_entry_nonvanishing)
    (hV2 : (W.with_boundary (E₁' ++ Isr_100 :: E₂')).theta_value_entry_nonvanishing)
    {X₀ : Scheme.{u}} (φ : (W.with_boundary (E₁ ++ Isr_100 :: E₂)).scheme ⟶ X₀)
    (h_arg_1550 : BlowupSequence_1 X₀)
    (positive_matrix_family_data : compatible_blowup_sequences φ (A j (W.with_boundary (E₁ ++ Isr_100 :: E₂))).toBlowupSequence_1 h_arg_1550) :
    compatible_blowup_sequences φ (A c (W.with_boundary (E₁' ++ Isr_100 :: E₂'))).toBlowupSequence_1 h_arg_1550 := by
  have h_loc_5482 := hshift.shift W h_inj_58 h_mem_566 h_finite_91 h_loc_7224 E₁ E₂ E₁' E₂' Isr_100 h_arg_11644 h_arg_11065 hV1 hV2
  rw [hlen, hlen'] at h_loc_5482
  exact compatible_blowup_sequences.finite_blowup_sequence_of_relation positive_matrix_family_data h_loc_5482

private theorem shift_scheme_condition
    (P : ℕ → Prop) (A : ℕ → scheme_parameter_type.{u}) (polar_bilinear_form : scheme_parameter_type.{u}) (j c : ℕ)
    (hspec : BoundaryBaseChangeCompatibility P j (A j) polar_bilinear_form) (hshift : IdealSheafShiftPrinciple P A)
    (V : SchemeOverField.{u}) (h_loc_914 : V.theta_value_entry_nonvanishing) (hP : P V.dim) (hO : V.admissible_scheme_with_ideal)
    (h_arg_10537 : AlgebraicGeometry.LocallyOfFiniteType V.structure_morphism_to_spec) (h_loc_20842 : V.finite_type_ideal_condition h_arg_10537)
    (Y : Scheme.{u}) (h_loc_2896 : Y ⟶ Spec (CommRingCat.of V.base)) (is_unit_of_matrix_base_change : Y ⟶ V.scheme)
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth is_unit_of_matrix_base_change) (h_loc_14388 : is_unit_of_matrix_base_change ≫ V.structure_morphism_to_spec = h_loc_2896)
    (LT : List Y.IdealSheafData)
    (h_loc_12484 : ((V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change).with_boundary LT).theta_value_entry_nonvanishing)
    (hP' : P ((V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change).with_boundary LT).dim)
    (h_loc_12522 : ((V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change).with_boundary LT).admissible_scheme_with_ideal)
    (h_arg_8088 : AlgebraicGeometry.LocallyOfFiniteType
      ((V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change).with_boundary LT).structure_morphism_to_spec)
    (h_loc_13785 : ((V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change).with_boundary LT).finite_type_ideal_condition h_arg_8088)
    (CanonicalHeights_1 : List V.scheme.IdealSheafData) (h_loc_21044 : V.boundary = CanonicalHeights_1)
    (h_arg_6840 : j < CanonicalHeights_1.length) (h_lt_1085 : c < LT.length)
    (h_loc_13102 : (CanonicalHeights_1[j]'h_arg_6840).comap is_unit_of_matrix_base_change = LT[c]'h_lt_1085)
    (h_loc_12449 : SchemeOverField.boundary_list_relation (CanonicalHeights_1.map (fun D => D.comap is_unit_of_matrix_base_change)) LT)
    (hpre : SchemeOverField.boundary_list_relation ((CanonicalHeights_1.take j).map (fun D => D.comap is_unit_of_matrix_base_change)) (LT.take c))
    (h_ne_zero_599 : SchemeOverField.boundary_list_relation ((CanonicalHeights_1.drop (j + 1)).map (fun D => D.comap is_unit_of_matrix_base_change))
      (LT.drop (c + 1))) :
    compatible_blowup_sequences is_unit_of_matrix_base_change (A c ((V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change).with_boundary LT)).toBlowupSequence_1
      (A j V).toBlowupSequence_1 := by
  have := eval2_smul_of_is_homogeneous
  have h_loc_1122 : (V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change).boundary = CanonicalHeights_1.map (fun D => D.comap is_unit_of_matrix_base_change) :=
    (SchemeOverField.pullback_boundary_eq_map V Y h_loc_2896 is_unit_of_matrix_base_change).trans
      (congrArg (List.map (fun D => D.comap is_unit_of_matrix_base_change)) h_loc_21044)
  have h_lt_1051 : j < V.boundary.length := by
    rw [h_loc_21044]
    exact h_arg_6840
  have h_loc_15468 : (CanonicalHeights_1.map (fun D => D.comap is_unit_of_matrix_base_change)).length = CanonicalHeights_1.length := by simp
  have h_loc_20305 : (V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change).boundary.length = CanonicalHeights_1.length := by
    rw [h_loc_1122]
    exact h_loc_15468
  have h_lt_854 : j < (V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change).boundary.length := by
    rw [h_loc_20305]
    exact h_arg_6840
  have h_loc_19122 : P (V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change).dim := hP'
  have h_subset_44 : (V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change).admissible_scheme_with_ideal := h_loc_12522
  have h_finite_91 : AlgebraicGeometry.LocallyOfFiniteType (V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change).structure_morphism_to_spec := h_arg_8088
  have h_loc_2549 : (V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change).finite_type_ideal_condition h_finite_91 := h_loc_13785
  have h_loc_850 : SchemeOverField.boundary_list_relation LT (V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change).boundary :=
    boundary_relation_congr_right LT (V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change).boundary
      (CanonicalHeights_1.map (fun D => D.comap is_unit_of_matrix_base_change)) h_loc_1122 h_loc_12449.symm
  have h_loc_20397 : (V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change).theta_value_entry_nonvanishing :=
    SchemeOverField.ideal_list_property ((V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change).with_boundary LT)
      (V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change).boundary h_loc_12484 h_loc_850
  have h_loc_8989 : (CanonicalHeights_1.take j).map (fun D => D.comap is_unit_of_matrix_base_change) ++ (LT[c]'h_lt_1085)
        :: (CanonicalHeights_1.drop (j + 1)).map (fun D => D.comap is_unit_of_matrix_base_change) = CanonicalHeights_1.map (fun D => D.comap is_unit_of_matrix_base_change) := by
    rw [← h_loc_13102]
    have h := congrArg (fun L : List V.scheme.IdealSheafData => L.map (fun D => D.comap is_unit_of_matrix_base_change))
      (take_append_get_cons_drop CanonicalHeights_1 j h_arg_6840)
    simpa only [List.map_append, List.map_cons] using h
  have h_loc_20488 : LT.take c ++ (LT[c]'h_lt_1085) :: LT.drop (c + 1) = LT :=
    take_append_get_cons_drop LT c h_lt_1085
  have h_loc_17648 : (V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change).with_boundary
        ((CanonicalHeights_1.take j).map (fun D => D.comap is_unit_of_matrix_base_change) ++ (LT[c]'h_lt_1085)
          :: (CanonicalHeights_1.drop (j + 1)).map (fun D => D.comap is_unit_of_matrix_base_change)) = V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change :=
    (congrArg (SchemeOverField.with_boundary (V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change))
      (h_loc_8989.trans h_loc_1122.symm)).trans (SchemeOverField.with_boundary_self _)
  have h_loc_23325 : (V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change).with_boundary
        (LT.take c ++ (LT[c]'h_lt_1085) :: LT.drop (c + 1))
      = (V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change).with_boundary LT :=
    congrArg (SchemeOverField.with_boundary (V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change)) h_loc_20488
  have h_loc_8999 := hspec.marked_reduction_smooth_pullback V h_loc_914 hP hO h_loc_20842 h_lt_1051 Y h_loc_2896 is_unit_of_matrix_base_change h_loc_14388 h_loc_20397 h_loc_19122 h_subset_44 h_loc_2549 h_lt_854
  have h_loc_16053 : compatible_blowup_sequences is_unit_of_matrix_base_change
      (A j ((V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change).with_boundary
        ((CanonicalHeights_1.take j).map (fun D => D.comap is_unit_of_matrix_base_change) ++ (LT[c]'h_lt_1085)
          :: (CanonicalHeights_1.drop (j + 1)).map (fun D => D.comap is_unit_of_matrix_base_change)))).toBlowupSequence_1
      (A j V).toBlowupSequence_1 :=
    compatible_blowup_sequences_congr is_unit_of_matrix_base_change (A j V).toBlowupSequence_1
      (eq_of_heq ((A j).tower_heq_of_eq h_loc_17648.symm)) h_loc_8999
  have hV1 : ((V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change).with_boundary
      ((CanonicalHeights_1.take j).map (fun D => D.comap is_unit_of_matrix_base_change) ++ (LT[c]'h_lt_1085)
        :: (CanonicalHeights_1.drop (j + 1)).map (fun D => D.comap is_unit_of_matrix_base_change))).theta_value_entry_nonvanishing := by
    rw [h_loc_17648]
    exact h_loc_20397
  have hV2 : ((V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change).with_boundary
      (LT.take c ++ (LT[c]'h_lt_1085) :: LT.drop (c + 1))).theta_value_entry_nonvanishing := by
    rw [h_loc_23325]
    exact h_loc_12484
  have h_loc_19249 : ((CanonicalHeights_1.take j).map (fun D => D.comap is_unit_of_matrix_base_change)).length = j := by
    simp only [List.length_map, List.length_take]
    omega
  have h_loc_20289 : (LT.take c).length = c := by
    simp only [List.length_take]
    omega
  have hres := shift_boundary_index P A j c hshift (V.pullback_scheme_data Y h_loc_2896 is_unit_of_matrix_base_change) h_loc_19122 h_subset_44 h_finite_91 h_loc_2549
    ((CanonicalHeights_1.take j).map (fun D => D.comap is_unit_of_matrix_base_change)) ((CanonicalHeights_1.drop (j + 1)).map (fun D => D.comap is_unit_of_matrix_base_change))
    (LT.take c) (LT.drop (c + 1)) (LT[c]'h_lt_1085) hpre h_ne_zero_599 h_loc_19249 h_loc_20289 hV1 hV2 is_unit_of_matrix_base_change
    (A j V).toBlowupSequence_1 h_loc_16053
  exact compatible_blowup_sequences_congr is_unit_of_matrix_base_change (A j V).toBlowupSequence_1
    (eq_of_heq ((A c).tower_heq_of_eq h_loc_23325)) hres

variable (P : ℕ → Prop) (A : ℕ → scheme_parameter_type.{u}) (polar_bilinear_form : scheme_parameter_type.{u}) (j : ℕ)
  (S : SchemeOverField.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
  (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
  (s' : IdealSheafTowerWithProjections (SchemeGeometry_3.pullback_scheme_with_ideal S q).structure_morphism_to_spec (SchemeGeometry_3.pullback_scheme_with_ideal S q).ideal
      (SchemeGeometry_3.pullback_scheme_with_ideal S q).mult (SchemeGeometry_3.pullback_scheme_with_ideal S q).boundary)
  (IsHypersurfacePresentation : ReindexedSchemeTowerMap q s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
  (h_loc_16636 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
  (h_finite_37 : AlgebraicGeometry.LocallyOfFiniteType
    (s'.proj s'.length ≫ (SchemeGeometry_3.pullback_scheme_with_ideal S q).structure_morphism_to_spec))

theorem specialization_base_change
    (h_loc_6437 : ProperCenterCondition.{u})
    (hspec : BoundaryBaseChangeCompatibility P j (A j) polar_bilinear_form)
    (hshift : IdealSheafShiftPrinciple P A)
    (hV : S.theta_value_entry_nonvanishing) (hV' : (SchemeGeometry_3.pullback_scheme_with_ideal S q).theta_value_entry_nonvanishing)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (h_loc_12522 : ∀ x : ↥(SchemeGeometry_3.pullback_scheme_with_ideal S q).scheme,
      ideal_order_at (SchemeGeometry_3.pullback_scheme_with_ideal S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hj : j < S.boundary.length)
    (h_loc_9472 : (S.boundary[j]'hj).comap q ≠ ⊤)
    (h_loc_16544 : P (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [] 0).dim)
    (hVU : (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [] 0).theta_value_entry_nonvanishing)
    (h_loc_15150 : P (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37 [] 0).dim)
    (hVU' : (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37 [] 0).theta_value_entry_nonvanishing) :
    compatible_blowup_sequences IsHypersurfacePresentation.terminal_tower_map
      (A (SchemeGeometry_3.pullback_ideal_order S q j)
        (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37 [] 0)).toBlowupSequence_1
      (A j (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [] 0)).toBlowupSequence_1 := by
  classical
  have h_loc_19491 : AlgebraicGeometry.Flat q := inferInstance
  have h_loc_14740 : AlgebraicGeometry.Smooth IsHypersurfacePresentation.terminal_tower_map := IsHypersurfacePresentation.smooth_terminal_tower_map
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structure_morphism_to_spec) := by
    have h_loc_2982 := hVU.smooth
    rwa [SchemeConstructions.terminal_scheme_identity] at h_loc_2982
  have h_ne_zero_1272 := SchemeGeometry_3.terminal_pullback_compatibility S q s s' IsHypersurfacePresentation h_loc_6437 hV hV' h_loc_16636 h_finite_37 eval2_smul_of_is_homogeneous [] 0 0
  have h_loc_13606 := SchemeConstructions.normalized_scheme_center h_loc_6437 S hV hm hO s h_loc_16636 [] 0 hVU
  have h_loc_16229 := SchemeConstructions.boundary_sequence_finite_type_criterion h_loc_6437 S hV hm hO s h_loc_16636 [] 0 hVU
  have h_loc_24630 := SchemeConstructions.normalized_scheme_center h_loc_6437 (SchemeGeometry_3.pullback_scheme_with_ideal S q) hV' hm h_loc_12522 s'
    h_finite_37 [] 0 hVU'
  have h_loc_24749 := SchemeConstructions.boundary_sequence_finite_type_criterion h_loc_6437 (SchemeGeometry_3.pullback_scheme_with_ideal S q) hV' hm h_loc_12522 s'
    h_finite_37 [] 0 hVU'
  have h_mem_1589 : (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [] 0).boundary = s.boundary s.length := by
    simp
  have h_loc_132 : j < (s.boundary s.length).length :=
    lt_of_lt_of_le hj (SchemeGeometry_3.boundary_length_le_terminal S s)
  have h_lt_1085 : SchemeGeometry_3.pullback_ideal_order S q j < (s'.boundary s'.length).length :=
    lt_of_lt_of_le (SchemeGeometry_3.pullback_index_lt_boundary_length S q j hj h_loc_9472)
      (SchemeGeometry_3.boundary_length_le_terminal (SchemeGeometry_3.pullback_scheme_with_ideal S q) s')
  have h_loc_13102 : ((s.boundary s.length)[j]'h_loc_132).comap IsHypersurfacePresentation.terminal_tower_map
      = (s'.boundary s'.length)[SchemeGeometry_3.pullback_ideal_order S q j]'h_lt_1085 :=
    SchemeGeometry_3.terminal_boundary_comap_ne_top S q s s' IsHypersurfacePresentation h_loc_6437 hV hV' j hj h_loc_9472
  have h_loc_12449 : SchemeOverField.boundary_list_relation
      ((s.boundary s.length).map (fun D => D.comap IsHypersurfacePresentation.terminal_tower_map)) (s'.boundary s'.length) :=
    ((SchemeGeometry_3.terminal_boundary_related S q s s' IsHypersurfacePresentation h_loc_6437 hV hV').2).symm
  have hpre : SchemeOverField.boundary_list_relation
      (((s.boundary s.length).take j).map (fun D => D.comap IsHypersurfacePresentation.terminal_tower_map))
      ((s'.boundary s'.length).take (SchemeGeometry_3.pullback_ideal_order S q j)) :=
    SchemeGeometry_3.take_boundary_terminal_comap S q s s' IsHypersurfacePresentation h_loc_6437 hV hV' j (le_of_lt hj)
  have h_loc_6312 : SchemeOverField.boundary_list_relation
      (((s.boundary s.length).take (j + 1)).map (fun D => D.comap IsHypersurfacePresentation.terminal_tower_map))
      ((s'.boundary s'.length).take (SchemeGeometry_3.pullback_ideal_order S q j + 1)) := by
    have hh := SchemeGeometry_3.take_boundary_terminal_comap S q s s' IsHypersurfacePresentation h_loc_6437 hV hV' (j + 1) hj
    rwa [SchemeGeometry_3.pullback_order_succ_of_ne_top S q j hj h_loc_9472] at hh
  have h_loc_7305 : ((s.boundary s.length).take (j + 1)).map (fun D => D.comap IsHypersurfacePresentation.terminal_tower_map)
        ++ ((s.boundary s.length).drop (j + 1)).map (fun D => D.comap IsHypersurfacePresentation.terminal_tower_map)
      = (s.boundary s.length).map (fun D => D.comap IsHypersurfacePresentation.terminal_tower_map) := by
    rw [← List.map_append, List.take_append_drop]
  have h_loc_17211 : (s'.boundary s'.length).take (SchemeGeometry_3.pullback_ideal_order S q j + 1)
        ++ (s'.boundary s'.length).drop (SchemeGeometry_3.pullback_ideal_order S q j + 1)
      = s'.boundary s'.length := List.take_append_drop _ _
  have happ := boundary_relation_of_eq _ _ _ _ h_loc_7305 h_loc_17211 h_loc_12449
  have h_ne_zero_599 := SchemeGeometry_3.boundary_list_relation_transport happ h_loc_6312
  have h_loc_15318 := normalized_basis_congr h_ne_zero_1272 hVU'
  have h_loc_21242 := dimension_predicate_congr h_ne_zero_1272 P h_loc_15150
  have h_loc_689 := admissibility_congr h_ne_zero_1272 h_loc_24630
  have h_loc_1732 := locally_finite_type_congr h_ne_zero_1272 hVU'.membership_eq
  have h_loc_19630 := finite_type_ideal_congr h_ne_zero_1272 h_loc_1732 hVU'.membership_eq h_loc_24749
  have hinner := shift_scheme_condition P A polar_bilinear_form j (SchemeGeometry_3.pullback_ideal_order S q j) hspec hshift
    (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [] 0) hVU h_loc_16544 h_loc_13606 hVU.membership_eq h_loc_16229
    (s'.obj s'.length) (IsHypersurfacePresentation.terminal_tower_map ≫ (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [] 0).structure_morphism_to_spec)
    IsHypersurfacePresentation.terminal_tower_map h_loc_14740 rfl (s'.boundary s'.length)
    h_loc_15318 h_loc_21242 h_loc_689 h_loc_1732 h_loc_19630
    (s.boundary s.length) h_mem_1589 h_loc_132 h_lt_1085 h_loc_13102 h_loc_12449 hpre h_ne_zero_599
  exact open_restriction_sequences_compatible (A (SchemeGeometry_3.pullback_ideal_order S q j))
    (A j (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [] 0)).toBlowupSequence_1 h_ne_zero_1272 IsHypersurfacePresentation.terminal_tower_map IsHypersurfacePresentation.terminal_tower_map
    HEq.rfl hinner

include IsHypersurfacePresentation in
theorem pullback_boundary_compatible
    (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (h_loc_6437 : ProperCenterCondition.{u})
    (hspec : BoundaryBaseChangeCompatibility P j (A j) polar_bilinear_form)
    (h_loc_12067 : BoundaryBaseChangeCompatibility P (SchemeGeometry_3.pullback_ideal_order S q j)
      (A (SchemeGeometry_3.pullback_ideal_order S q j)) polar_bilinear_form)
    (hshift : IdealSheafShiftPrinciple P A)
    (hV : S.theta_value_entry_nonvanishing) (hV' : (SchemeGeometry_3.pullback_scheme_with_ideal S q).theta_value_entry_nonvanishing)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (h_loc_12522 : ∀ x : ↥(SchemeGeometry_3.pullback_scheme_with_ideal S q).scheme,
      ideal_order_at (SchemeGeometry_3.pullback_scheme_with_ideal S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hj : j < S.boundary.length)
    (h_loc_9472 : (S.boundary[j]'hj).comap q ≠ ⊤)
    (h_loc_16544 : P (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [] 0).dim)
    (hVU : (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [] 0).theta_value_entry_nonvanishing)
    (h_loc_15150 : P (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37 [] 0).dim)
    (hVU' : (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37 [] 0).theta_value_entry_nonvanishing)
    (h_loc_19050 : (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [] 0).dim ≤ T.dim)
    (h_loc_12345 : (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37 [] 0).dim ≤ T.dim) :
    compatible_blowup_sequences q
      (SchemeGeometry_1.extend_tower_with_ideals hinv T (fun S₀ _ i => A i S₀) (SchemeGeometry_3.pullback_scheme_with_ideal S q) s'
        [] 0 (SchemeGeometry_3.pullback_ideal_order S q j)).boundary_tower_of_maximal.toBlowupSequence_1
      (SchemeGeometry_1.extend_tower_with_ideals hinv T (fun S₀ _ i => A i S₀) S s [] 0
        j).boundary_tower_of_maximal.toBlowupSequence_1 := by
  classical
  have h_loc_6251 : j < ((([] : List (s.obj s.length).IdealSheafData))
      ++ List.drop 0 (s.boundary s.length)).length := by
    simpa using lt_of_lt_of_le hj (SchemeGeometry_3.boundary_length_le_terminal S s)
  have h_lt_249 : SchemeGeometry_3.pullback_ideal_order S q j <
      ((([] : List (s'.obj s'.length).IdealSheafData))
        ++ List.drop 0 (s'.boundary s'.length)).length := by
    simpa using lt_of_lt_of_le (SchemeGeometry_3.pullback_index_lt_boundary_length S q j hj h_loc_9472)
      (SchemeGeometry_3.boundary_length_le_terminal (SchemeGeometry_3.pullback_scheme_with_ideal S q) s')
  obtain ⟨uniform_intermediate_valuation_condition_1, h_loc_5482, -⟩ := SchemeConstructions.specialization_by_dimension_induction h_loc_6437 hinv T P A polar_bilinear_form j hspec
    (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl) S hV hm hO s [] 0 h_loc_16636 h_loc_19050 h_loc_16544 hVU h_loc_6251 (by simp)
  obtain ⟨h_le_3028, h_loc_10694, -⟩ := SchemeConstructions.specialization_by_dimension_induction h_loc_6437 hinv T P A polar_bilinear_form
    (SchemeGeometry_3.pullback_ideal_order S q j) h_loc_12067 (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl)
    (SchemeGeometry_3.pullback_scheme_with_ideal S q) hV' hm h_loc_12522 s' [] 0 h_finite_37 h_loc_12345 h_loc_15150 hVU' h_lt_249 (by simp)
  rw [h_loc_5482, h_loc_10694]
  refine blowup_sequence_base_change_compatibility q s _ s' _ hinv IsHypersurfacePresentation ?_
  exact ReindexedSchemeTowerMap.toData_1
    (compatible_blowup_sequences.nonempty_reindexed_tower_map
      (specialization_base_change (P := P) (A := A) (polar_bilinear_form := polar_bilinear_form) (j := j) (S := S) (q := q)
        (s := s) (s' := s') (IsHypersurfacePresentation := IsHypersurfacePresentation) (h_loc_16636 := h_loc_16636) (h_finite_37 := h_finite_37) (h_loc_6437 := h_loc_6437)
        (hspec := hspec) (hshift := hshift) (hV := hV) (hV' := hV') (hm := hm) (hO := hO)
        (h_loc_12522 := h_loc_12522) (hj := hj) (h_loc_9472 := h_loc_9472) (h_loc_16544 := h_loc_16544) (hVU := hVU) (h_loc_15150 := h_loc_15150)
        (hVU' := hVU'))).some

include IsHypersurfacePresentation in
def pullback_boundary_comparison
    (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (h_loc_6437 : ProperCenterCondition.{u})
    (hspec : BoundaryBaseChangeCompatibility P j (A j) polar_bilinear_form)
    (h_loc_12067 : BoundaryBaseChangeCompatibility P (SchemeGeometry_3.pullback_ideal_order S q j)
      (A (SchemeGeometry_3.pullback_ideal_order S q j)) polar_bilinear_form)
    (hshift : IdealSheafShiftPrinciple P A)
    (hV : S.theta_value_entry_nonvanishing) (hV' : (SchemeGeometry_3.pullback_scheme_with_ideal S q).theta_value_entry_nonvanishing)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (h_loc_12522 : ∀ x : ↥(SchemeGeometry_3.pullback_scheme_with_ideal S q).scheme,
      ideal_order_at (SchemeGeometry_3.pullback_scheme_with_ideal S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hj : j < S.boundary.length)
    (h_loc_9472 : (S.boundary[j]'hj).comap q ≠ ⊤)
    (h_loc_16544 : P (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [] 0).dim)
    (hVU : (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [] 0).theta_value_entry_nonvanishing)
    (h_loc_15150 : P (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37 [] 0).dim)
    (hVU' : (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37 [] 0).theta_value_entry_nonvanishing)
    (h_loc_19050 : (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 [] 0).dim ≤ T.dim)
    (h_loc_12345 : (SchemeAlgebra.tower_terminal_scheme (SchemeGeometry_3.pullback_scheme_with_ideal S q) s' h_finite_37 [] 0).dim ≤ T.dim) :
    ReindexedSchemeTowerMap q
      (SchemeGeometry_1.extend_tower_with_ideals hinv T (fun S₀ _ i => A i S₀) (SchemeGeometry_3.pullback_scheme_with_ideal S q) s'
        [] 0 (SchemeGeometry_3.pullback_ideal_order S q j)).boundary_tower_of_maximal.toBlowupSequence_1
      (SchemeGeometry_1.extend_tower_with_ideals hinv T (fun S₀ _ i => A i S₀) S s [] 0 j).boundary_tower_of_maximal.toBlowupSequence_1 :=
  (compatible_blowup_sequences.nonempty_reindexed_tower_map
    (pullback_boundary_compatible (P := P) (A := A) (polar_bilinear_form := polar_bilinear_form) (j := j) (S := S) (q := q)
      (s := s) (s' := s') (IsHypersurfacePresentation := IsHypersurfacePresentation) (h_loc_16636 := h_loc_16636) (h_finite_37 := h_finite_37)
      (hinv := hinv) (T := T) (h_loc_6437 := h_loc_6437) (hspec := hspec) (h_loc_12067 := h_loc_12067)
      (hshift := hshift) (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (h_loc_12522 := h_loc_12522)
      (hj := hj) (h_loc_9472 := h_loc_9472) (h_loc_16544 := h_loc_16544) (hVU := hVU) (h_loc_15150 := h_loc_15150) (hVU' := hVU')
      (h_loc_19050 := h_loc_19050) (h_loc_12345 := h_loc_12345))).some

end ideal_locus_dimension_induction

end SchemeGeometry_7

end
