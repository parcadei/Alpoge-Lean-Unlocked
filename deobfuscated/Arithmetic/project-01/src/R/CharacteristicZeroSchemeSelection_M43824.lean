import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.IdealSheafConditionFlatComap_M77542
import R.EtaleCoordinateChart_M97060
import R.SchemeHypothesis_M88821
import R.AffineBaseChangeOverField_M43726
import R.ReindexCompStructureMorphism_M43004
import R.AffineTargetData_M21731
import R.MarkedTransformPullback_M86067
import R.AffineCoordinateMap_M56705
import R.PlaneInterpolationBound_M40628
import R.KernelFlatBaseChange_M04974
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

structure CharacteristicZeroSchemeSelection where
  complexity_select_option : resolution_data_type.{u}
  mem_valuation_subring_of_monic : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], AffineCoordinateMap (complexity_select_option k Y p)
  char_zero_scheme_condition_1 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (K : Type u) [Field K] [CharZero K] [Algebra k K]
    (exists_det_difference_representation : is_admissible_center (Scheme.Hom.ker ((complexity_select_option k Y p).base_changed_morphism K)))
    (h_loc_23664 : ideal_sheaves_over_field (base_change_projection_2 (complexity_select_option k Y p).structure_morphism_1 K) []),
    AffineCoordinateMap ((complexity_select_option k Y p).base_change_ideal_data K exists_det_difference_representation h_loc_23664)

theorem ideal_sheaves_nil_of_smooth (R : scheme_tower_data.{u})
    (C : CharacteristicZeroSchemeSelection.{u}) (hinv : R.resolution_induction_condition)
    (h_loc_7392 : R.scheme_family_admissible)
    (h_loc_23664 : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → ideal_sheaves_over_field q []) :
    scheme_family_admissible (R.combine_scheme_rules C.complexity_select_option) := by
  intro k _ _ Y p _ _ _ _ K _ _ _ _ _
  have h_finite_134 : AlgebraicGeometry.LocallyOfFiniteType (base_change_projection_2 p K) :=
    locally_finite_type_base_change p K
  have h_loc_9679 : AlgebraicGeometry.QuasiCompact (base_change_projection_2 p K) :=
    quasi_compact_base_change_1 p K
  have h_loc_24035 : ideal_sheaves_over_field
      (base_change_projection_2 (C.complexity_select_option k Y p).structure_morphism_1 K)
      ([] : List (stable_under_base_changed_endomorphism (C.complexity_select_option k Y p).structure_morphism_1 K).IdealSheafData) :=
    h_loc_23664 K (stable_under_base_changed_endomorphism (C.complexity_select_option k Y p).structure_morphism_1 K)
      (base_change_projection_2 (C.complexity_select_option k Y p).structure_morphism_1 K)
      (AffineTargetData.smooth_base_change_projection_1 (C.complexity_select_option k Y p) K)
  have hsq : IsPullback (base_change_projection p K) ((C.complexity_select_option k Y p).base_changed_morphism K)
      (C.complexity_select_option k Y p).emb (base_change_projection (C.complexity_select_option k Y p).structure_morphism_1 K) :=
    (AffineTargetData.embedding_base_change_pullback (C.complexity_select_option k Y p) K).flip
  have exists_chain_preimage : AlgebraicGeometry.Flat (base_change_projection (C.complexity_select_option k Y p).structure_morphism_1 K) :=
    inferInstance
  have h_loc_4885 : AlgebraicGeometry.QuasiCompact (C.complexity_select_option k Y p).emb := inferInstance
  have h_loc_23081 : AlgebraicGeometry.QuasiCompact ((C.complexity_select_option k Y p).base_changed_morphism K) :=
    quasi_compact_of_pullback hsq
  have h_loc_7170 : is_admissible_center (Scheme.Hom.ker ((C.complexity_select_option k Y p).base_changed_morphism K)) := by
    rw [kernel_flat_base_change hsq]
    exact is_admissible_center.ideal_sheaf_condition_flat_comap (C.complexity_select_option k Y p).scheme_witness_spec _
  exact scheme_data_compatible.scheme_data_compatible_of_equivalent (h_loc_7392 k Y p (C.complexity_select_option k Y p) K h_loc_7170 h_loc_24035)
    (hinv K (stable_under_base_changed_endomorphism p K) (base_change_projection_2 p K)
      ((C.complexity_select_option k Y p).base_change_ideal_data K h_loc_7170 h_loc_24035)
      (C.complexity_select_option K (stable_under_base_changed_endomorphism p K) (base_change_projection_2 p K))
      (C.char_zero_scheme_condition_1 k Y p K h_loc_7170 h_loc_24035)
      (C.mem_valuation_subring_of_monic K (stable_under_base_changed_endomorphism p K) (base_change_projection_2 p K)))

def char_zero_scheme_selection (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_12420 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) :
    CharacteristicZeroSchemeSelection.{u} where
  complexity_select_option := resolution_of_compatibility h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous
  mem_valuation_subring_of_monic := fun k _ _ Y p _ _ _ _ => affine_embedding_construction h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous k Y p
  char_zero_scheme_condition_1 := fun k _ _ Y p _ _ _ _ K _ _ _ exists_det_difference_representation h_loc_24035 =>
    affine_field_extension_data h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous k K Y p exists_det_difference_representation h_loc_24035

@[simp]
theorem complexity_selection_eq (h_loc_6245 : scheme_compatibility_1.{u})
    (h_loc_12420 : scheme_invariance.{u}) (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) :
    (char_zero_scheme_selection h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous).complexity_select_option = resolution_of_compatibility h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous :=
  rfl

end SchemeGeometry_7

end
