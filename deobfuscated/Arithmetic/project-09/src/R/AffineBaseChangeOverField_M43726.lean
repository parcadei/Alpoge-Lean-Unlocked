import Mathlib
import R.CoordinateEqAppTop_M08729
import R.EtaleCoordinateChart_M97060
import R.SchemeHypothesis_M88821
import R.ReindexCompStructureMorphism_M43004
import R.AffineTargetData_M21731
import R.AffineCoordinateMap_M56705
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

theorem affine_base_change_over_field (k K : Type u) [Field k] [Field K] [Algebra k K]
    (n : Type u) :
    ∃ e : stable_under_base_changed_endomorphism (structure_morphism_2 k n) K ≅ affine_space K n,
      e.hom ≫ structure_morphism_2 K n = base_change_projection_2 (structure_morphism_2 k n) K := by
  have h1 : IsPullback (base_change_projection (structure_morphism_2 k n) K)
      (base_change_projection_2 (structure_morphism_2 k n) K) (structure_morphism_2 k n)
      (spec_algebra_map k K) := IsPullback.of_hasPullback _ _
  have h2 : IsPullback (AlgebraicGeometry.AffineSpace.map n (spec_algebra_map k K))
      (structure_morphism_2 K n) (structure_morphism_2 k n) (spec_algebra_map k K) :=
    AlgebraicGeometry.AffineSpace.isPullback_map (n := n) (spec_algebra_map k K)
  exact ⟨h1.isoIsPullback _ _ h2, h1.isoIsPullback_hom_snd _ _ h2⟩

def affine_space_base_change_iso (k K : Type u) [Field k] [Field K] [Algebra k K] (n : Type u) :
    stable_under_base_changed_endomorphism (structure_morphism_2 k n) K ≅ affine_space K n :=
  (affine_base_change_over_field k K n).choose

@[simp]
theorem affine_base_change_comp_projection (k K : Type u) [Field k] [Field K] [Algebra k K]
    (n : Type u) :
    (affine_space_base_change_iso k K n).hom ≫ structure_morphism_2 K n =
      base_change_projection_2 (structure_morphism_2 k n) K :=
  (affine_base_change_over_field k K n).choose_spec

theorem base_change_structure_assoc (k K : Type u) [Field k] [Field K]
    [Algebra k K] (n : Type u) {Z : Scheme.{u}} (g : Spec (CommRingCat.of K) ⟶ Z) :
    (affine_space_base_change_iso k K n).hom ≫ structure_morphism_2 K n ≫ g =
      base_change_projection_2 (structure_morphism_2 k n) K ≫ g := by
  rw [← Category.assoc, affine_base_change_comp_projection]

private theorem affine_field_extension_compatibility
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_23664 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    (exists_det_difference_representation : is_admissible_center
      (Scheme.Hom.ker ((affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).base_changed_morphism K)))
    (h_loc_24035 : ideal_sheaves_over_field
      (base_change_projection_2 (affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).structure_morphism_1 K) []) :
    ((affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).base_change_ideal_data K exists_det_difference_representation h_loc_24035).base_scheme =
      stable_under_base_changed_endomorphism (structure_morphism_2 k (ULift.{u, 0} (Fin (h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose))) K :=
  rfl

def affine_embedding_base_change
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_23664 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    (exists_det_difference_representation : is_admissible_center
      (Scheme.Hom.ker ((affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).base_changed_morphism K)))
    (h_loc_24035 : ideal_sheaves_over_field
      (base_change_projection_2 (affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).structure_morphism_1 K) []) :
    ((affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).base_change_ideal_data K exists_det_difference_representation h_loc_24035).base_scheme ≅
      affine_space K (ULift.{u, 0} (Fin (h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose)) :=
  eqToIso (affine_field_extension_compatibility h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k K Y self_adjoint_lie_projection_reindex exists_det_difference_representation h_loc_24035) ≪≫
    affine_space_base_change_iso k K (ULift.{u, 0} (Fin (h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose))

private theorem affine_field_extension_invariance
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_23664 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    (exists_det_difference_representation : is_admissible_center
      (Scheme.Hom.ker ((affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).base_changed_morphism K)))
    (h_loc_24035 : ideal_sheaves_over_field
      (base_change_projection_2 (affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).structure_morphism_1 K) []) :
    (affine_embedding_base_change h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k K Y self_adjoint_lie_projection_reindex exists_det_difference_representation h_loc_24035).hom ≫
        structure_morphism_2 K (ULift.{u, 0} (Fin (h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose)) =
      ((affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).base_change_ideal_data K exists_det_difference_representation h_loc_24035).structure_morphism_1 := by
  have h2 : (affine_space_base_change_iso k K (ULift.{u, 0} (Fin (h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose))).hom ≫
      structure_morphism_2 K (ULift.{u, 0} (Fin (h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose)) =
      ((affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).base_change_ideal_data K exists_det_difference_representation h_loc_24035).structure_morphism_1 :=
    affine_base_change_comp_projection k K _
  have h3 : (𝟙 (stable_under_base_changed_endomorphism (structure_morphism_2 k (ULift.{u, 0} (Fin (h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose))) K) ≫
        (affine_space_base_change_iso k K (ULift.{u, 0} (Fin (h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose))).hom) ≫
      structure_morphism_2 K (ULift.{u, 0} (Fin (h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose)) =
      ((affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).base_change_ideal_data K exists_det_difference_representation h_loc_24035).structure_morphism_1 := by
    rw [Category.id_comp]
    exact h2
  exact h3

def affine_field_extension_data
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_23664 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    (exists_det_difference_representation : is_admissible_center
      (Scheme.Hom.ker ((affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).base_changed_morphism K)))
    (h_loc_24035 : ideal_sheaves_over_field
      (base_change_projection_2 (affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).structure_morphism_1 K) []) :
    AffineCoordinateMap
      ((affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).base_change_ideal_data K exists_det_difference_representation h_loc_24035) :=
  reindex_affine_chart eval2_smul_of_is_homogeneous
    ((affine_chart_of_local_conditions h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k Y self_adjoint_lie_projection_reindex).base_change_ideal_data K exists_det_difference_representation h_loc_24035)
    (h_loc_6245 k Y self_adjoint_lie_projection_reindex).choose
    (affine_embedding_base_change h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k K Y self_adjoint_lie_projection_reindex exists_det_difference_representation h_loc_24035)
    (affine_field_extension_invariance h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous k K Y self_adjoint_lie_projection_reindex exists_det_difference_representation h_loc_24035)

end SchemeGeometry_7

end
