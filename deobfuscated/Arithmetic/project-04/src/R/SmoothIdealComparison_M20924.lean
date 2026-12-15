import Mathlib
import R.CompatibleBlowupStep_M30114
import R.IdealSheafImageEqKernel_M61719
import R.EtaleCoordinateChart_M97060
import R.SchemeHypothesis_M88821
import R.HomApplyCongr_M87881
import R.FlatModelMap_M64701
import R.AffineTargetData_M21731
import R.PropertyOfPullback_M40490
import R.BlowupSequencePullbackCompatibility_M16510
import R.KernelFlatBaseChange_M04974
import R.SmoothPushforward_M01475
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.FiniteBlowupSequenceOfRelation_M95276
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SchemeGeometry_7

private theorem smooth_ideal_comparison (A : scheme_data_type.{u}) (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I J : X.IdealSheafData) (hIJ : I = J)
    (hI : is_admissible_center I) (blo_104 : is_admissible_center J)
    (E : List X.IdealSheafData) (hE hle_121 : ideal_sheaves_over_field p E) :
    (A k X p I hI E hE).toBlowupSequence_1 = (A k X p J blo_104 E hle_121).toBlowupSequence_1 := by
  subst hIJ
  rfl

private theorem compatible_sequences_congr_left {X X' : Scheme.{u}} {φ : X' ⟶ X}
    {s1 s2 : BlowupSequence_1 X'} {t : BlowupSequence_1 X} (h : s1 = s2) (H : compatible_blowup_sequences φ s1 t) :
    compatible_blowup_sequences φ s2 t := by
  subst h
  exact H

theorem smooth_pushforward_compatible
    (A : scheme_data_type.{u}) (hA : SmoothPushforward A) (hw : scheme_admissible A)
    (k : Type u) [Field k] [CharZero k] (Y Y' : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (p' : Y' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p'] [AlgebraicGeometry.QuasiCompact p']
    [AlgebraicGeometry.IsReduced Y'] [AlgebraicGeometry.IsAffine Y']
    (D : AffineTargetData k Y p) (D' : AffineTargetData k Y' p')
    (φ : D'.base_scheme ⟶ D.base_scheme) [AlgebraicGeometry.Smooth φ] (ψ : Y' ⟶ Y)
    (hφ : φ ≫ D.structure_morphism_1 = D'.structure_morphism_1)
    (hsq : IsPullback D'.emb ψ φ D.emb) :
    compatible_blowup_sequences ψ (scheme_of_admissible_data A hw k Y' p' D')
      (scheme_of_admissible_data A hw k Y p D) := by
  have : AlgebraicGeometry.Flat φ := inferInstance
  have : AlgebraicGeometry.QuasiCompact D.emb := inferInstance
  have : AlgebraicGeometry.QuasiCompact D'.emb := inferInstance
  have exists_det_difference_representation : D'.emb.ker = D.emb.ker.comap φ :=
    kernel_flat_base_change hsq.flip
  have hI' : is_admissible_center (D.emb.ker.comap φ) := exists_det_difference_representation ▸ D'.scheme_witness_spec
  have hle_121 : ideal_sheaves_over_field D'.structure_morphism_1
      (List.map (fun Z => Z.comap φ) ([] : List D.base_scheme.IdealSheafData)) := D'.chosen_scheme_property
  have h0 := hA.char_zero_scheme_condition_2 k D.base_scheme D.structure_morphism_1 D.emb.ker
      D.scheme_witness_spec [] D.chosen_scheme_property D'.base_scheme D'.structure_morphism_1 φ hφ hI' hle_121
  have hpb : compatible_blowup_sequences φ (D'.assemble_scheme_data A).blowup_sequence_1 (D.assemble_scheme_data A).blowup_sequence_1 := by
    rw [AffineTargetData.chosen_scheme_tower_eq, AffineTargetData.chosen_scheme_tower_eq]
    exact compatible_sequences_congr_left
      (smooth_ideal_comparison A k D'.base_scheme D'.structure_morphism_1
        (D.emb.ker.comap φ) D'.emb.ker exists_det_difference_representation.symm hI' _ [] hle_121 _) h0
  have h_loc_1221 : AlgebraicGeometry.Flat
      (show (D'.assemble_scheme_data A).base_scheme ⟶ (D.assemble_scheme_data A).base_scheme from φ) :=
    (inferInstance : AlgebraicGeometry.Flat φ)
  rw [admissible_scheme_finite_type_case, admissible_scheme_finite_type_case]
  exact (flat_model_map_of_sequences (D.assemble_scheme_data A) (D'.assemble_scheme_data A) φ ψ
    hsq.flip hpb).flat_model_map_commutes _ _

theorem admissible_scheme_condition
    (A : scheme_data_type.{u}) (hA : SmoothPushforward A) (hw : scheme_admissible A) :
    scheme_tower_data.resolution_compatibility (scheme_of_admissible_data A hw) := by
  intro k _ _ Y Y' p p' _ _ _ _ _ _ _ _ D D' φ _ ψ hφ hsq
  exact smooth_pushforward_compatible A hA hw k Y Y' p p' D D' φ ψ hφ hsq

theorem smooth_pushforward_of_admissible
    (A : scheme_data_type.{u}) (hA : SmoothPushforward A) (hw : scheme_admissible A)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    (D : AffineTargetData k Y p) (K : Type u) [Field K] [CharZero K] [Algebra k K]
    [AlgebraicGeometry.IsReduced (stable_under_base_changed_endomorphism p K)]
    (exists_det_difference_representation : is_admissible_center (D.base_changed_morphism K).ker)
    (h_loc_23664 : ideal_sheaves_over_field (base_change_projection_2 D.structure_morphism_1 K)
      ([] : List (stable_under_base_changed_endomorphism D.structure_morphism_1 K).IdealSheafData)) :
    haveI : AlgebraicGeometry.IsAffine (stable_under_base_changed_endomorphism p K) := is_affine_base_change p K
    haveI : AlgebraicGeometry.LocallyOfFiniteType (base_change_projection_2 p K) :=
      locally_finite_type_base_change p K
    haveI : AlgebraicGeometry.QuasiCompact (base_change_projection_2 p K) :=
      quasi_compact_base_change_1 p K
    scheme_data_compatible (base_change_projection p K)
      (scheme_of_admissible_data A hw K (stable_under_base_changed_endomorphism p K) (base_change_projection_2 p K)
        (D.base_change_ideal_data K exists_det_difference_representation h_loc_23664))
      (scheme_of_admissible_data A hw k Y p D) := by
  have : AlgebraicGeometry.IsAffine (stable_under_base_changed_endomorphism p K) := is_affine_base_change p K
  have : AlgebraicGeometry.LocallyOfFiniteType (base_change_projection_2 p K) :=
    locally_finite_type_base_change p K
  have : AlgebraicGeometry.QuasiCompact (base_change_projection_2 p K) :=
    quasi_compact_base_change_1 p K
  have : AlgebraicGeometry.IsAffine (stable_under_base_changed_endomorphism D.structure_morphism_1 K) :=
    AffineTargetData.is_affine_base_change_1 D K
  have : AlgebraicGeometry.Smooth (base_change_projection_2 D.structure_morphism_1 K) :=
    AffineTargetData.smooth_base_change_projection_1 D K
  have : AlgebraicGeometry.LocallyOfFiniteType (base_change_projection_2 D.structure_morphism_1 K) :=
    AffineTargetData.locally_of_finite_type_base_change D K
  have : AlgebraicGeometry.QuasiCompact (base_change_projection_2 D.structure_morphism_1 K) :=
    AffineTargetData.quasi_compact_base_change D K
  have : AlgebraicGeometry.Flat (base_change_projection D.structure_morphism_1 K) := inferInstance
  have : AlgebraicGeometry.Surjective (base_change_projection p K) := inferInstance
  have : AlgebraicGeometry.QuasiCompact D.emb := inferInstance
  have : AlgebraicGeometry.QuasiCompact (D.base_changed_morphism K) := inferInstance
  show scheme_data_compatible (base_change_projection p K)
      (scheme_of_admissible_data A hw K (stable_under_base_changed_endomorphism p K) (base_change_projection_2 p K)
        (D.base_change_ideal_data K exists_det_difference_representation h_loc_23664))
      (scheme_of_admissible_data A hw k Y p D)
  have h_loc_20427 : (D.base_changed_morphism K).ker
      = D.emb.ker.comap (base_change_projection D.structure_morphism_1 K) :=
    kernel_flat_base_change (D.embedding_base_change_pullback K).flip
  have hI' : is_admissible_center (D.emb.ker.comap (base_change_projection D.structure_morphism_1 K)) :=
    h_loc_20427 ▸ exists_det_difference_representation
  have hle_121 : ideal_sheaves_over_field (base_change_projection_2 D.structure_morphism_1 K)
      (List.map (fun Z => Z.comap (base_change_projection D.structure_morphism_1 K))
        ([] : List D.base_scheme.IdealSheafData)) := h_loc_23664
  have h0 := hA.base_change k D.base_scheme D.structure_morphism_1 D.emb.ker D.scheme_witness_spec
      [] D.chosen_scheme_property K (algebraMap k K) hI' hle_121
  have hpb : compatible_blowup_sequences (base_change_projection D.structure_morphism_1 K)
      ((D.base_change_ideal_data K exists_det_difference_representation h_loc_23664).assemble_scheme_data A).blowup_sequence_1
      (D.assemble_scheme_data A).blowup_sequence_1 := by
    rw [AffineTargetData.chosen_scheme_tower_eq, AffineTargetData.chosen_scheme_tower_eq]
    exact compatible_sequences_congr_left
      (smooth_ideal_comparison A K (stable_under_base_changed_endomorphism D.structure_morphism_1 K)
        (base_change_projection_2 D.structure_morphism_1 K)
        (D.emb.ker.comap (base_change_projection D.structure_morphism_1 K)) (D.base_changed_morphism K).ker
        h_loc_20427.symm hI' _ [] hle_121 _) h0
  have h_loc_1221 : AlgebraicGeometry.Flat
      (show ((D.base_change_ideal_data K exists_det_difference_representation h_loc_23664).assemble_scheme_data A).base_scheme ⟶
          (D.assemble_scheme_data A).base_scheme from base_change_projection D.structure_morphism_1 K) :=
    (inferInstance : AlgebraicGeometry.Flat (base_change_projection D.structure_morphism_1 K))
  rw [admissible_scheme_finite_type_case, admissible_scheme_finite_type_case]
  refine compatible_blowup_sequences.scheme_data_compatible_of_proper_centers ?_ ?_
  · exact (flat_model_map_of_sequences (D.assemble_scheme_data A)
      ((D.base_change_ideal_data K exists_det_difference_representation h_loc_23664).assemble_scheme_data A) (base_change_projection D.structure_morphism_1 K)
      (base_change_projection p K) (D.embedding_base_change_pullback K).flip hpb).flat_model_map_commutes _ _
  · intro i hi
    exact BlowupSequence_1.compressed_center_ne_top ((D.assemble_scheme_data A).blowup_sequence _) hi

theorem admissible_data_scheme_condition
    (A : scheme_data_type.{u}) (hA : SmoothPushforward A) (hw : scheme_admissible A) :
    scheme_tower_data.scheme_family_admissible (scheme_of_admissible_data A hw) := by
  intro k _ _ Y p _ _ _ _ D K _ _ _ _ exists_det_difference_representation h_loc_23664
  exact smooth_pushforward_of_admissible A hA hw k Y p D K exists_det_difference_representation h_loc_23664

end SchemeGeometry_7
