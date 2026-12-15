import Mathlib
import R.LiftUnique_M92452
import R.IdealSheafImageEqKernel_M61719
import R.CoordinateEqAppTop_M08729
import R.ChartConditionIffExistsCoordinates_M86516
import R.RelativeDimensionIffLocalCharts_M59985
import R.EtaleCoordinateChart_M97060
import R.IdealSheavesNilOfSmooth_M93428
import R.SchemeHypothesis_M88821
import R.SmoothPushforwardChartProperty_M32762
import R.HomApplyCongr_M87881
import R.FlatModelMap_M64701
import R.AffineTargetData_M21731
import R.SchemeResolutionAux_M39239
import R.AffineCoordinateMap_M56705
import R.AnalyticAtMatrixOf_M30912
import R.KernelFlatBaseChange_M04974
import R.SmoothPushforward_M01475
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.FiniteBlowupSequenceOfRelation_M95276
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

private def affine_space_reindex_iso (k : Type u) [Field k] {N M : Type u} (σ : N ≃ M) :
    affine_space k M ≅ affine_space k N where
  hom := AffineSpace.reindex σ (Spec (CommRingCat.of k))
  inv := AffineSpace.reindex σ.symm (Spec (CommRingCat.of k))
  hom_inv_id := by
    refine AffineSpace.hom_ext ?_ ?_
    · simp
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
        AffineSpace.reindex_appTop_coord, Equiv.apply_symm_apply]
      simp
  inv_hom_id := by
    refine AffineSpace.hom_ext ?_ ?_
    · simp
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
        AffineSpace.reindex_appTop_coord, Equiv.symm_apply_apply]
      simp

private def ulift_fin_add_equiv (n m : ℕ) :
    ULift.{u, 0} (Fin (n + m)) ≃ ULift.{u, 0} (Fin n ⊕ Fin m) :=
  Equiv.ulift.trans (finSumFinEquiv.symm.trans Equiv.ulift.symm)

private theorem affine_space_locally_finite_type (k : Type u) [Field k] (N : Type u)
    [Finite N] : AlgebraicGeometry.LocallyOfFiniteType (structure_morphism_2 k N) := by
  unfold structure_morphism_2
  infer_instance

private theorem affine_space_quasi_compact_1 (k : Type u) [Field k] (N : Type u) :
    AlgebraicGeometry.QuasiCompact (structure_morphism_2 k N) := by
  unfold structure_morphism_2
  infer_instance

private theorem affine_space_irreducible (k : Type u) [Field k] (N : Type u) :
    IrreducibleSpace ↥(affine_space k N) := by
  have : IrreducibleSpace ↥(Spec (CommRingCat.of k)) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum k))
  infer_instance

private theorem flat_of_iso {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : CategoryTheory.IsIso f) :
    AlgebraicGeometry.Flat f := by
  have := hf
  have : AlgebraicGeometry.IsOpenImmersion f := inferInstance
  infer_instance

private theorem smooth_ideal_comparison (NaturalScalarFamilyCondition : scheme_data_type.{u}) (k : Type u) [Field k]
    [CharZero k] (X : Scheme.{u}) (q : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (I J : X.IdealSheafData) (hI : is_admissible_center I)
    (blo_104 : is_admissible_center J) (E F : List X.IdealSheafData) (hE : ideal_sheaves_over_field q E)
    (hF : ideal_sheaves_over_field q F) (hIJ : I = J) (hEF : E = F) :
    (NaturalScalarFamilyCondition k X q I hI E hE).toBlowupSequence_1 = (NaturalScalarFamilyCondition k X q J blo_104 F hF).toBlowupSequence_1 := by
  subst hIJ
  subst hEF
  rfl

theorem smooth_sum_affine_space (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k : Type u)
    [Field k] (n m : ℕ) :
    AlgebraicGeometry.Smooth (structure_morphism_2 k (ULift.{u, 0} (Fin n ⊕ Fin m))) := by
  have hs : AlgebraicGeometry.Smooth (structure_morphism_2 k (ULift.{u, 0} (Fin (n + m)))) :=
    eval2_smul_of_is_homogeneous k (n + m)
  have h : AffineSpace.reindex (ulift_fin_add_equiv n m) (Spec (CommRingCat.of k)) ≫
      structure_morphism_2 k (ULift.{u, 0} (Fin (n + m))) =
      structure_morphism_2 k (ULift.{u, 0} (Fin n ⊕ Fin m)) := by
    simp [structure_morphism_2]
  have : CategoryTheory.IsIso (AffineSpace.reindex (ulift_fin_add_equiv n m) (Spec (CommRingCat.of k))) :=
    ⟨AffineSpace.reindex (ulift_fin_add_equiv n m).symm (Spec (CommRingCat.of k)),
      (affine_space_reindex_iso k (ulift_fin_add_equiv n m)).hom_inv_id,
      (affine_space_reindex_iso k (ulift_fin_add_equiv n m)).inv_hom_id⟩
  have hiso : AlgebraicGeometry.Smooth
      (AffineSpace.reindex (ulift_fin_add_equiv n m) (Spec (CommRingCat.of k))) :=
    inferInstance
  rw [← h]
  exact MorphismProperty.comp_mem (@AlgebraicGeometry.Smooth) _ _ hiso hs

theorem reduced_affine_scheme_data (NaturalScalarFamilyCondition : scheme_data_type.{u}) (hAlg : SmoothPushforward NaturalScalarFamilyCondition)
    (hw : scheme_admissible NaturalScalarFamilyCondition) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] (D D' : AffineTargetData k Y p)
    (Φ : D.base_scheme ≅ D'.base_scheme) (hΦ : Φ.hom ≫ D'.structure_morphism_1 = D.structure_morphism_1)
    (h_loc_6245 : D.emb ≫ Φ.hom = D'.emb) :
    (scheme_of_admissible_data NaturalScalarFamilyCondition hw k Y p D).isomorphic_blowup_sequences (scheme_of_admissible_data NaturalScalarFamilyCondition hw k Y p D') := by
  have : AlgebraicGeometry.QuasiCompact D.emb := inferInstance
  have : AlgebraicGeometry.QuasiCompact D'.emb := inferInstance
  have hiso : CategoryTheory.IsIso Φ.inv := ⟨Φ.hom, Φ.inv_hom_id, Φ.hom_inv_id⟩
  have : AlgebraicGeometry.Flat Φ.inv := flat_of_iso Φ.inv hiso
  have : AlgebraicGeometry.Smooth Φ.inv := inferInstance
  have hsq : D'.emb ≫ Φ.inv = D.emb := by
    rw [← h_loc_6245, Category.assoc, Φ.hom_inv_id, Category.comp_id]
  have h_loc_8858 : IsPullback (𝟙 Y) D'.emb D.emb Φ.inv :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, hsq]⟩
  have exists_det_difference_representation : D'.emb.ker = D.emb.ker.comap Φ.inv := kernel_flat_base_change h_loc_8858
  have h_loc_3449 : Φ.inv ≫ D.structure_morphism_1 = D'.structure_morphism_1 := by
    rw [← hΦ, ← Category.assoc, Φ.inv_hom_id, Category.id_comp]
  have hI' : is_admissible_center (D.emb.ker.comap Φ.inv) := by
    rw [← exists_det_difference_representation]
    exact D'.scheme_witness_spec
  have h_loc_18558 := hAlg.char_zero_scheme_condition_2 k D.base_scheme D.structure_morphism_1 D.emb.ker
    D.scheme_witness_spec ([] : List D.base_scheme.IdealSheafData) D.chosen_scheme_property
    D'.base_scheme D'.structure_morphism_1 Φ.inv h_loc_3449 hI' D'.chosen_scheme_property
  have hseq : (NaturalScalarFamilyCondition k D'.base_scheme D'.structure_morphism_1 D'.emb.ker D'.scheme_witness_spec
        ([] : List D'.base_scheme.IdealSheafData) D'.chosen_scheme_property).toBlowupSequence_1 =
      (NaturalScalarFamilyCondition k D'.base_scheme D'.structure_morphism_1 (D.emb.ker.comap Φ.inv) hI'
        (List.map (fun Z => Z.comap Φ.inv) ([] : List D.base_scheme.IdealSheafData))
        D'.chosen_scheme_property).toBlowupSequence_1 :=
    smooth_ideal_comparison NaturalScalarFamilyCondition k D'.base_scheme D'.structure_morphism_1 _ _ _ _ _ _ _ _ exists_det_difference_representation rfl
  have h_loc_13393 : compatible_blowup_sequences Φ.inv (D'.assemble_scheme_data NaturalScalarFamilyCondition).blowup_sequence_1
      (D.assemble_scheme_data NaturalScalarFamilyCondition).blowup_sequence_1 := by
    rw [AffineTargetData.chosen_scheme_tower_eq, AffineTargetData.chosen_scheme_tower_eq, hseq]
    exact h_loc_18558
  have h_loc_2096 : IsPullback (𝟙 Y) (D'.assemble_scheme_data NaturalScalarFamilyCondition).emb (D.assemble_scheme_data NaturalScalarFamilyCondition).emb Φ.inv :=
    h_loc_8858
  have h_loc_4714 : CategoryTheory.IsIso
      (show (D'.assemble_scheme_data NaturalScalarFamilyCondition).base_scheme ⟶ (D.assemble_scheme_data NaturalScalarFamilyCondition).base_scheme from Φ.inv) :=
    ⟨Φ.hom, Φ.inv_hom_id, Φ.hom_inv_id⟩
  have h_loc_5348 : AlgebraicGeometry.Flat
      (show (D'.assemble_scheme_data NaturalScalarFamilyCondition).base_scheme ⟶ (D.assemble_scheme_data NaturalScalarFamilyCondition).base_scheme from Φ.inv) :=
    flat_of_iso _ h_loc_4714
  have hres : compatible_blowup_sequences (𝟙 Y) (scheme_of_admissible_data NaturalScalarFamilyCondition hw k Y p D')
      (scheme_of_admissible_data NaturalScalarFamilyCondition hw k Y p D) :=
    FlatModelMap.flat_model_map_commutes
      (flat_model_map_of_sequences (D.assemble_scheme_data NaturalScalarFamilyCondition) (D'.assemble_scheme_data NaturalScalarFamilyCondition) Φ.inv (𝟙 Y)
        h_loc_2096 h_loc_13393) (hw k Y p D) (hw k Y p D')
  exact (compatible_of_nontrivial_centers _ _ hres
    (admissible_scheme_property NaturalScalarFamilyCondition hw k Y p D)).symm

def resolution_hypothesis : Prop :=
  ∀ (k : Type u) [Field k] (X X' : Scheme.{u}) (q : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] (τ : X ⟶ X') [AlgebraicGeometry.IsClosedImmersion τ] (c : ℕ),
    relative_dimension_condition q τ c → relative_morphism_condition q τ c

def boundary_resolution_hypothesis : Prop :=
  ∀ (k : Type u) [Field k] (n m : ℕ),
    relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin n ⊕ Fin m)))
        (sum_left_inclusion k n m) m ∧
      relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin n ⊕ Fin m)))
        (affine_snd_section k n m) n

theorem affine_resolution_of_field_rule (NaturalScalarFamilyCondition : scheme_data_type.{u}) (hAlg : SmoothPushforward NaturalScalarFamilyCondition)
    (hw : scheme_admissible NaturalScalarFamilyCondition) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u})
    (hcmp : scheme_tower_condition_1.{u}) (h_mem_2244 : resolution_hypothesis.{u})
    (coefficient_linear_map_3 : boundary_resolution_hypothesis.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] (D D' : AffineTargetData k Y p)
    (P : AffineCoordinateMap D) (P' : AffineCoordinateMap D') :
    (scheme_of_admissible_data NaturalScalarFamilyCondition hw k Y p D).isomorphic_blowup_sequences (scheme_of_admissible_data NaturalScalarFamilyCondition hw k Y p D') := by
  have hsA : AlgebraicGeometry.Smooth (structure_morphism_2 k (ULift.{u, 0} (Fin P.dim))) :=
    eval2_smul_of_is_homogeneous k P.dim
  have h_loc_22752 : AlgebraicGeometry.Smooth (structure_morphism_2 k (ULift.{u, 0} (Fin P'.dim))) :=
    eval2_smul_of_is_homogeneous k P'.dim
  have hsB : AlgebraicGeometry.Smooth
      (structure_morphism_2 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))) :=
    smooth_sum_affine_space eval2_smul_of_is_homogeneous k P.dim P'.dim
  have := affine_space_locally_finite_type k (ULift.{u, 0} (Fin P.dim))
  have := affine_space_locally_finite_type k (ULift.{u, 0} (Fin P'.dim))
  have := affine_space_locally_finite_type k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))
  have := affine_space_quasi_compact_1 k (ULift.{u, 0} (Fin P.dim))
  have := affine_space_quasi_compact_1 k (ULift.{u, 0} (Fin P'.dim))
  have := affine_space_quasi_compact_1 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))
  have := affine_space_irreducible k (ULift.{u, 0} (Fin P.dim))
  have := affine_space_irreducible k (ULift.{u, 0} (Fin P'.dim))
  have := affine_space_irreducible k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))
  have h_loc_11203 : AlgebraicGeometry.IsClosedImmersion (sum_left_inclusion k P.dim P'.dim) :=
    left_inclusion_closed_immersion k P.dim P'.dim
  have h_loc_17636 : AlgebraicGeometry.IsClosedImmersion (affine_snd_section k P.dim P'.dim) :=
    second_section_closed_immersion k P.dim P'.dim
  have : AlgebraicGeometry.IsClosedImmersion (D.emb ≫ P.toAffine) := inferInstance
  have : AlgebraicGeometry.IsClosedImmersion (D'.emb ≫ P'.toAffine) := inferInstance
  have h_loc_4434 : is_admissible_center (Scheme.Hom.ker (D.emb ≫ P.toAffine)) :=
    admissible_center_comp_closed D.emb P.toAffine D.scheme_witness_spec
  have h_loc_16820 : is_admissible_center (Scheme.Hom.ker (D'.emb ≫ P'.toAffine)) :=
    admissible_center_comp_closed D'.emb P'.toAffine D'.scheme_witness_spec
  have h_loc_8348 : ideal_sheaves_over_field (structure_morphism_2 k (ULift.{u, 0} (Fin P.dim)))
      ([] : List (affine_space k (ULift.{u, 0} (Fin P.dim))).IdealSheafData) :=
    ideal_sheaves_nil_of_smooth_1 (structure_morphism_2 k (ULift.{u, 0} (Fin P.dim)))
  have h_loc_8056 : ideal_sheaves_over_field (structure_morphism_2 k (ULift.{u, 0} (Fin P'.dim)))
      ([] : List (affine_space k (ULift.{u, 0} (Fin P'.dim))).IdealSheafData) :=
    ideal_sheaves_nil_of_smooth_1 (structure_morphism_2 k (ULift.{u, 0} (Fin P'.dim)))
  have h_loc_16011 : ideal_sheaves_over_field (structure_morphism_2 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      ([] : List
        (affine_space k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))).IdealSheafData) :=
    ideal_sheaves_nil_of_smooth_1 (structure_morphism_2 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
  have h_loc_1117 : relative_morphism_condition (structure_morphism_2 k (ULift.{u, 0} (Fin P.dim)))
      P.toAffine P.unit_value :=
    h_mem_2244 k D.base_scheme (affine_space k (ULift.{u, 0} (Fin P.dim)))
      (structure_morphism_2 k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.unit_value
      P.homogeneous_smul_eq
  have h_loc_5732 : relative_morphism_condition (structure_morphism_2 k (ULift.{u, 0} (Fin P'.dim)))
      P'.toAffine P'.unit_value :=
    h_mem_2244 k D'.base_scheme (affine_space k (ULift.{u, 0} (Fin P'.dim)))
      (structure_morphism_2 k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.unit_value
      P'.homogeneous_smul_eq
  have h_loc_20508 : is_admissible_center
      (Scheme.Hom.ker ((D.emb ≫ P.toAffine) ≫ sum_left_inclusion k P.dim P'.dim)) :=
    admissible_center_comp_closed (D.emb ≫ P.toAffine) (sum_left_inclusion k P.dim P'.dim) h_loc_4434
  have h_loc_7262 : is_admissible_center
      (Scheme.Hom.ker ((D'.emb ≫ P'.toAffine) ≫ affine_snd_section k P.dim P'.dim)) :=
    admissible_center_comp_closed (D'.emb ≫ P'.toAffine) (affine_snd_section k P.dim P'.dim) h_loc_16820
  have h_loc_864 : relative_morphism_condition
      (structure_morphism_2 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (sum_left_inclusion k P.dim P'.dim) P'.dim :=
    h_mem_2244 k (affine_space k (ULift.{u, 0} (Fin P.dim)))
      (affine_space k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (structure_morphism_2 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (sum_left_inclusion k P.dim P'.dim) P'.dim (coefficient_linear_map_3 k P.dim P'.dim).1
  have h_loc_25218 : relative_morphism_condition
      (structure_morphism_2 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (affine_snd_section k P.dim P'.dim) P.dim :=
    h_mem_2244 k (affine_space k (ULift.{u, 0} (Fin P'.dim)))
      (affine_space k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (structure_morphism_2 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (affine_snd_section k P.dim P'.dim) P.dim (coefficient_linear_map_3 k P.dim P'.dim).2
  have h_loc_7811 : AlgebraicGeometry.IsClosedImmersion
      (show (D.smooth_affine_target_data (affine_space k (ULift.{u, 0} (Fin P.dim)))
            (structure_morphism_2 k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.scheme_map_identity
            h_loc_4434 h_loc_8348).base_scheme ⟶
          affine_space k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)) from
        sum_left_inclusion k P.dim P'.dim) :=
    left_inclusion_closed_immersion k P.dim P'.dim
  have h_loc_2382 : AlgebraicGeometry.IsClosedImmersion
      (show (D'.smooth_affine_target_data (affine_space k (ULift.{u, 0} (Fin P'.dim)))
            (structure_morphism_2 k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.scheme_map_identity
            h_loc_16820 h_loc_8056).base_scheme ⟶
          affine_space k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)) from
        affine_snd_section k P.dim P'.dim) :=
    second_section_closed_immersion k P.dim P'.dim
  have e1 := D.smooth_pushforward_chart_property NaturalScalarFamilyCondition hAlg hw
    (affine_space k (ULift.{u, 0} (Fin P.dim)))
    (structure_morphism_2 k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.scheme_map_identity h_loc_4434 h_loc_8348
    P.unit_value P.bound_eq_refl h_loc_1117
  have e2 := (D.smooth_affine_target_data (affine_space k (ULift.{u, 0} (Fin P.dim)))
      (structure_morphism_2 k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.scheme_map_identity h_loc_4434
      h_loc_8348).smooth_pushforward_chart_property NaturalScalarFamilyCondition hAlg hw
      (affine_space k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (structure_morphism_2 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (sum_left_inclusion k P.dim P'.dim) (comp_structure_morphism k P.dim P'.dim) h_loc_20508 h_loc_16011
      P'.dim P'.one_le_dim h_loc_864
  have h_loc_19995 := D'.smooth_pushforward_chart_property NaturalScalarFamilyCondition hAlg hw
    (affine_space k (ULift.{u, 0} (Fin P'.dim)))
    (structure_morphism_2 k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.scheme_map_identity h_loc_16820
    h_loc_8056 P'.unit_value P'.bound_eq_refl h_loc_5732
  have h_loc_9570 := (D'.smooth_affine_target_data (affine_space k (ULift.{u, 0} (Fin P'.dim)))
      (structure_morphism_2 k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.scheme_map_identity h_loc_16820
      h_loc_8056).smooth_pushforward_chart_property NaturalScalarFamilyCondition hAlg hw
      (affine_space k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (structure_morphism_2 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (affine_snd_section k P.dim P'.dim) (sum_inclusion_over_base k P.dim P'.dim) h_loc_7262 h_loc_16011
      P.dim P.one_le_dim h_loc_25218
  have hc1 : (D.emb ≫ P.toAffine) ≫ structure_morphism_2 k (ULift.{u, 0} (Fin P.dim)) = p := by
    rw [Category.assoc, P.scheme_map_identity, D.comp_eq]
  have nor_101 : (D'.emb ≫ P'.toAffine) ≫ structure_morphism_2 k (ULift.{u, 0} (Fin P'.dim)) = p := by
    rw [Category.assoc, P'.scheme_map_identity, D'.comp_eq]
  obtain ⟨Φ, h_le_1160, h_loc_13548⟩ :=
    hcmp k Y p P.dim P'.dim (D.emb ≫ P.toAffine) (D'.emb ≫ P'.toAffine) hc1 nor_101
  have h_loc_24429 : (D.emb ≫ P.toAffine) ≫ sum_left_inclusion k P.dim P'.dim =
      AffineSpace.homOfVector p (left_affine_coordinates P.dim P'.dim (D.emb ≫ P.toAffine)) :=
    comp_sum_left_inclusion P.dim P'.dim p (D.emb ≫ P.toAffine) hc1
  have h_loc_9255 : (D'.emb ≫ P'.toAffine) ≫ affine_snd_section k P.dim P'.dim =
      AffineSpace.homOfVector p (right_affine_coordinates P.dim P'.dim (D'.emb ≫ P'.toAffine)) :=
    comp_affine_snd_section P.dim P'.dim p (D'.emb ≫ P'.toAffine) nor_101
  have hfin : ((D.emb ≫ P.toAffine) ≫ sum_left_inclusion k P.dim P'.dim) ≫ Φ.hom =
      (D'.emb ≫ P'.toAffine) ≫ affine_snd_section k P.dim P'.dim := by
    rw [h_loc_24429, h_loc_9255]
    exact h_loc_13548
  have spe_100 := reduced_affine_scheme_data NaturalScalarFamilyCondition hAlg hw k Y p
    ((D.smooth_affine_target_data (affine_space k (ULift.{u, 0} (Fin P.dim)))
        (structure_morphism_2 k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.scheme_map_identity h_loc_4434
        h_loc_8348).smooth_affine_target_data (affine_space k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (structure_morphism_2 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (sum_left_inclusion k P.dim P'.dim) (comp_structure_morphism k P.dim P'.dim) h_loc_20508 h_loc_16011)
    ((D'.smooth_affine_target_data (affine_space k (ULift.{u, 0} (Fin P'.dim)))
        (structure_morphism_2 k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.scheme_map_identity h_loc_16820
        h_loc_8056).smooth_affine_target_data (affine_space k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (structure_morphism_2 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (affine_snd_section k P.dim P'.dim) (sum_inclusion_over_base k P.dim P'.dim) h_loc_7262 h_loc_16011)
    Φ h_le_1160 hfin
  exact e1.trans (e2.trans (spe_100.trans (h_loc_19995.trans h_loc_9570).symm))

theorem admissible_polynomial_scheme_spec (NaturalScalarFamilyCondition : scheme_data_type.{u}) (hAlg : SmoothPushforward NaturalScalarFamilyCondition)
    (hw : scheme_admissible NaturalScalarFamilyCondition) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u})
    (hcmp : scheme_tower_condition_1.{u}) (h_mem_2244 : resolution_hypothesis.{u})
    (coefficient_linear_map_3 : boundary_resolution_hypothesis.{u}) :
    (scheme_of_admissible_data NaturalScalarFamilyCondition hw).resolution_induction_condition := by
  intro k _ _ Y p _ _ _ _ D D' P P'
  exact affine_resolution_of_field_rule NaturalScalarFamilyCondition hAlg hw eval2_smul_of_is_homogeneous hcmp h_mem_2244 coefficient_linear_map_3 k Y p D D' P P'

end SchemeGeometry_7

end
