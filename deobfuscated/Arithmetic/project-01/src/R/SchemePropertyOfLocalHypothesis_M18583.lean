import Mathlib
import R.CompatibleBlowupStep_M30114
import R.IdealSheafImageEqKernel_M61719
import R.EtaleCoordinateChart_M97060
import R.SchemeHypothesis_M88821
import R.SchemeResolutionCondition_M22456
import R.AffineTargetData_M21731
import R.FlatBaseChangeCompatible_M04576
import R.TenVariableDegreeInduction_M28136
import R.AffineCoordinateMap_M56705
import R.FlatSigmaDesc_M88715
import R.CharacteristicZeroSchemeSelection_M43824
import R.CompatibleBlowupStep_M84508
import R.FiniteBlowupSequenceOfRelation_M78985
import R.MemSupportComapOfMemSupport_M42896
import R.BlowupSequencePullbackCompatibility_M16510
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

theorem scheme_property_of_local_hypothesis (E : scheme_tower_data.{u}) (C : CharacteristicZeroSchemeSelection.{u})
    (hinv : E.resolution_induction_condition) (h_arg_292 : E.resolution_compatibility)
    (h_loc_758 : E.resolution_invariance)
    (hS : scheme_resolution_condition_1.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u})
    (h_loc_23664 : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → ideal_sheaves_over_field q [])
    (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) (coordinate_condition_comp : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.LocallyOfFiniteType coordinate_condition_comp] [AlgebraicGeometry.QuasiCompact coordinate_condition_comp]
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ self_adjoint_lie_projection_reindex = coordinate_condition_comp) :
    compatible_blowup_sequences u (E k V coordinate_condition_comp (C.complexity_select_option k V coordinate_condition_comp)) (E k Y self_adjoint_lie_projection_reindex (C.complexity_select_option k Y self_adjoint_lie_projection_reindex)) := by
  obtain ⟨V'', h_arg_5091, c, h_arg_7085, h_arg_4378, h_arg_3794, h_arg_13561, h_loc_12729, h_arg_7049, h_arg_5408,
      ⟨G', f, h_arg_6027, h_arg_6653, hfcomp, h_loc_23695⟩, ⟨H', g, h_arg_1595, h_loc_3575, h_arg_6253, h_arg_3366⟩⟩ :=
    smooth_empty_boundary hS eval2_smul_of_is_homogeneous k (fun A q hq => h_loc_23664 k A q hq)
      Y V self_adjoint_lie_projection_reindex coordinate_condition_comp (C.complexity_select_option k Y self_adjoint_lie_projection_reindex) (C.mem_valuation_subring_of_monic k Y self_adjoint_lie_projection_reindex) (C.complexity_select_option k V coordinate_condition_comp) (C.mem_valuation_subring_of_monic k V coordinate_condition_comp) u r hu
  have := h_arg_7085
  have := h_arg_4378
  have := h_arg_3794
  have := h_arg_13561
  have := h_loc_12729
  have := h_arg_7049
  have := h_arg_6653
  have := h_loc_3575
  have : AlgebraicGeometry.Smooth u := AlgebraicGeometry.SmoothOfRelativeDimension.smooth r u
  have : AlgebraicGeometry.Flat u := inferInstance
  have : AlgebraicGeometry.Flat c := inferInstance
  have s1 : compatible_blowup_sequences (c ≫ u) (E k V'' h_arg_5091 G') (E k Y self_adjoint_lie_projection_reindex (C.complexity_select_option k Y self_adjoint_lie_projection_reindex)) :=
    h_arg_292 k Y V'' self_adjoint_lie_projection_reindex h_arg_5091 (C.complexity_select_option k Y self_adjoint_lie_projection_reindex) G' f (c ≫ u) hfcomp h_loc_23695
  have s2 : compatible_blowup_sequences c (E k V'' h_arg_5091 H') (E k V coordinate_condition_comp (C.complexity_select_option k V coordinate_condition_comp)) :=
    h_arg_292 k V V'' coordinate_condition_comp h_arg_5091 (C.complexity_select_option k V coordinate_condition_comp) H' g c h_arg_6253 h_arg_3366
  have heq : (E k V'' h_arg_5091 G').isomorphic_blowup_sequences (E k V'' h_arg_5091 H') :=
    hinv k V'' h_arg_5091 G' H' h_arg_6027.some h_arg_1595.some
  have s2' : scheme_data_compatible c (E k V'' h_arg_5091 H') (E k V coordinate_condition_comp (C.complexity_select_option k V coordinate_condition_comp)) :=
    s2.scheme_data_compatible_of_proper_centers
      (fun i hi => h_loc_758 k V coordinate_condition_comp (C.complexity_select_option k V coordinate_condition_comp) i hi)
  have h_ne_zero_1238 : scheme_data_compatible u ((E k Y self_adjoint_lie_projection_reindex (C.complexity_select_option k Y self_adjoint_lie_projection_reindex)).flat_pullback u)
      (E k Y self_adjoint_lie_projection_reindex (C.complexity_select_option k Y self_adjoint_lie_projection_reindex)) :=
    flat_base_change_compatible (E k Y self_adjoint_lie_projection_reindex (C.complexity_select_option k Y self_adjoint_lie_projection_reindex)) u
  have hB' : compatible_blowup_sequences u ((E k Y self_adjoint_lie_projection_reindex (C.complexity_select_option k Y self_adjoint_lie_projection_reindex)).flat_pullback u).compatible_blowup_step
      (E k Y self_adjoint_lie_projection_reindex (C.complexity_select_option k Y self_adjoint_lie_projection_reindex)) := h_ne_zero_1238.compatible_blowup_step_1
  have h_loc_4856 : scheme_data_compatible c
      ((((E k Y self_adjoint_lie_projection_reindex (C.complexity_select_option k Y self_adjoint_lie_projection_reindex)).flat_pullback u).compatible_blowup_step).flat_pullback c)
      (((E k Y self_adjoint_lie_projection_reindex (C.complexity_select_option k Y self_adjoint_lie_projection_reindex)).flat_pullback u).compatible_blowup_step) :=
    flat_base_change_compatible
      (((E k Y self_adjoint_lie_projection_reindex (C.complexity_select_option k Y self_adjoint_lie_projection_reindex)).flat_pullback u).compatible_blowup_step) c
  have hC : compatible_blowup_sequences (c ≫ u)
      ((((E k Y self_adjoint_lie_projection_reindex (C.complexity_select_option k Y self_adjoint_lie_projection_reindex)).flat_pullback u).compatible_blowup_step).flat_pullback c)
      (E k Y self_adjoint_lie_projection_reindex (C.complexity_select_option k Y self_adjoint_lie_projection_reindex)) := hB'.compatible_blowup_comp h_loc_4856
  have heq2 : (E k V'' h_arg_5091 G').isomorphic_blowup_sequences
      ((((E k Y self_adjoint_lie_projection_reindex (C.complexity_select_option k Y self_adjoint_lie_projection_reindex)).flat_pullback u).compatible_blowup_step).flat_pullback c) := s1.option_equiv_marked_label hC
  have hdesc : (E k V coordinate_condition_comp (C.complexity_select_option k V coordinate_condition_comp)).isomorphic_blowup_sequences
      (((E k Y self_adjoint_lie_projection_reindex (C.complexity_select_option k Y self_adjoint_lie_projection_reindex)).flat_pullback u).compatible_blowup_step) :=
    scheme_data_compatible.ten_variable_degree_induction s2' h_loc_4856 (heq.symm.trans heq2)
  exact hB'.finite_blowup_sequence_of_relation hdesc.symm

theorem resolution_of_scheme_selection (E : scheme_tower_data.{u})
    (C : CharacteristicZeroSchemeSelection.{u})
    (hinv : E.resolution_induction_condition) (h_arg_292 : E.resolution_compatibility)
    (h_loc_758 : E.resolution_invariance)
    (hS : scheme_resolution_condition_1.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u})
    (h_loc_23664 : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → ideal_sheaves_over_field q []) :
    blowup_compatibility_of_affine_open (E.combine_scheme_rules C.complexity_select_option) := by
  intro k _ _ Y V self_adjoint_lie_projection_reindex coordinate_condition_comp _ _ _ _ _ _ _ _ φ _ hφ
  have : AlgebraicGeometry.SmoothOfRelativeDimension 0 φ := inferInstance
  exact scheme_property_of_local_hypothesis E C hinv h_arg_292 h_loc_758 hS eval2_smul_of_is_homogeneous h_loc_23664 k Y V self_adjoint_lie_projection_reindex coordinate_condition_comp
    φ 0 hφ

theorem compatibility_of_scheme_selection (E : scheme_tower_data.{u})
    (C : CharacteristicZeroSchemeSelection.{u})
    (hinv : E.resolution_induction_condition) (h_arg_292 : E.resolution_compatibility)
    (h_loc_758 : E.resolution_invariance)
    (hS : scheme_resolution_condition_1.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u})
    (h_loc_23664 : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → ideal_sheaves_over_field q []) :
    scheme_relation_condition (E.combine_scheme_rules C.complexity_select_option) := by
  intro k _ _ Y W self_adjoint_lie_projection_reindex ad_mul_vec_decomposition _ _ _ _ _ _ _ _ φ _ hφ hsurj
  have : AlgebraicGeometry.SmoothOfRelativeDimension 0 φ := inferInstance
  have : AlgebraicGeometry.Surjective φ := ⟨hsurj⟩
  have hpb : compatible_blowup_sequences φ (E k W ad_mul_vec_decomposition (C.complexity_select_option k W ad_mul_vec_decomposition)) (E k Y self_adjoint_lie_projection_reindex (C.complexity_select_option k Y self_adjoint_lie_projection_reindex)) :=
    scheme_property_of_local_hypothesis E C hinv h_arg_292 h_loc_758 hS eval2_smul_of_is_homogeneous h_loc_23664 k Y W self_adjoint_lie_projection_reindex ad_mul_vec_decomposition
      φ 0 hφ
  exact hpb.scheme_data_compatible_of_proper_centers
    (fun i hi => h_loc_758 k Y self_adjoint_lie_projection_reindex (C.complexity_select_option k Y self_adjoint_lie_projection_reindex) i hi)

end SchemeGeometry_7

end
