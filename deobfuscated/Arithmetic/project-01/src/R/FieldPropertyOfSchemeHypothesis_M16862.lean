import Mathlib
import R.SchemeHypothesis_M88821
import R.SchemeResolutionCondition_M22456
import R.ComparisonOfAdmissibleData_M81735
import R.SmoothIdealComparison_M20924
import R.AffineTargetData_M21731
import R.SchemeResolutionAux_M39239
import R.AppTopCompApply_M06499
import R.JacobianOfPolynomialLift_M20820
import R.CharacteristicZeroSchemeSelection_M43824
import R.SchemePropertyOfLocalHypothesis_M18583
import R.SmoothPushforward_M01475
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

theorem field_property_of_scheme_hypothesis (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) :
    scheme_resolution_condition_1.{u} :=
  scheme_condition_of_dimension_hypothesis eval2_smul_of_is_homogeneous scheme_field_selection_principle

theorem admissible_scheme_resolution
    (A : scheme_data_type.{u})
    (hAlg : SmoothPushforward A) (hw : scheme_admissible A)
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_12420 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (hex : scheme_invariance_condition_1 A h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous)
    (hcmp : scheme_tower_condition_1.{u}) (hS : scheme_resolution_condition_1.{u}) :
    blowup_compatibility_of_affine_open (local_scheme_construction A h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous hex) := by
  have h := resolution_of_scheme_selection (scheme_of_admissible_data A hw)
    (char_zero_scheme_selection h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous)
    (comparison_of_admissible_data A hAlg hw eval2_smul_of_is_homogeneous hcmp)
    (admissible_scheme_condition A hAlg hw)
    (admissible_scheme_property A hw) hS eval2_smul_of_is_homogeneous scheme_resolution_aux
  rw [complexity_selection_eq,
    admissible_scheme_selection A hw h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous hex] at h
  exact h

theorem admissible_scheme_compatibility
    (A : scheme_data_type.{u})
    (hAlg : SmoothPushforward A) (hw : scheme_admissible A)
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_12420 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (hex : scheme_invariance_condition_1 A h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous)
    (hcmp : scheme_tower_condition_1.{u}) (hS : scheme_resolution_condition_1.{u}) :
    scheme_relation_condition (local_scheme_construction A h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous hex) := by
  have h := compatibility_of_scheme_selection (scheme_of_admissible_data A hw)
    (char_zero_scheme_selection h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous)
    (comparison_of_admissible_data A hAlg hw eval2_smul_of_is_homogeneous hcmp)
    (admissible_scheme_condition A hAlg hw)
    (admissible_scheme_property A hw) hS eval2_smul_of_is_homogeneous scheme_resolution_aux
  rw [complexity_selection_eq,
    admissible_scheme_selection A hw h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous hex] at h
  exact h

theorem resolution_comparison_of_admissible (A : scheme_data_type.{u})
    (hAlg : SmoothPushforward A) (hw : scheme_admissible A)
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_12420 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (hex : scheme_invariance_condition_1 A h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous)
    (hcmp : scheme_tower_condition_1.{u}) :
    blowup_compatibility_of_affine_open (local_scheme_construction A h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous hex) :=
  admissible_scheme_resolution A hAlg hw h_loc_6245 h_loc_12420
    eval2_smul_of_is_homogeneous hex hcmp (field_property_of_scheme_hypothesis eval2_smul_of_is_homogeneous)

theorem resolution_invariance_of_admissible (A : scheme_data_type.{u})
    (hAlg : SmoothPushforward A) (hw : scheme_admissible A)
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_12420 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (hex : scheme_invariance_condition_1 A h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous)
    (hcmp : scheme_tower_condition_1.{u}) :
    scheme_relation_condition (local_scheme_construction A h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous hex) :=
  admissible_scheme_compatibility A hAlg hw h_loc_6245 h_loc_12420
    eval2_smul_of_is_homogeneous hex hcmp (field_property_of_scheme_hypothesis eval2_smul_of_is_homogeneous)

theorem resolution_condition_of_admissible (A : scheme_data_type.{u})
    (hAlg : SmoothPushforward A) (hw : scheme_admissible A)
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_12420 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (hex : scheme_invariance_condition_1 A h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous)
    (hcmp : scheme_tower_condition_1.{u}) :
    scheme_family_admissible (local_scheme_construction A h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous hex) := by
  have h := ideal_sheaves_nil_of_smooth (scheme_of_admissible_data A hw)
    (char_zero_scheme_selection h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous)
    (comparison_of_admissible_data A hAlg hw eval2_smul_of_is_homogeneous hcmp)
    (admissible_data_scheme_condition A hAlg hw) scheme_resolution_aux
  rw [complexity_selection_eq,
    admissible_scheme_selection A hw h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous hex] at h
  exact h

theorem admissible_resolution_compatibility (A : scheme_data_type.{u})
    (hAlg : SmoothPushforward A) (hw : scheme_admissible A)
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_12420 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (hex : scheme_invariance_condition_1 A h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous)
    (hcmp : scheme_tower_condition_1.{u})
    (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) (coordinate_condition_comp : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex] [AlgebraicGeometry.QuasiCompact self_adjoint_lie_projection_reindex]
    [AlgebraicGeometry.LocallyOfFiniteType coordinate_condition_comp] [AlgebraicGeometry.QuasiCompact coordinate_condition_comp]
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ self_adjoint_lie_projection_reindex = coordinate_condition_comp) :
    compatible_blowup_sequences u (local_scheme_construction A h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous hex k V coordinate_condition_comp)
      (local_scheme_construction A h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous hex k Y self_adjoint_lie_projection_reindex) := by
  have h := scheme_property_of_local_hypothesis (scheme_of_admissible_data A hw)
    (char_zero_scheme_selection h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous)
    (comparison_of_admissible_data A hAlg hw eval2_smul_of_is_homogeneous hcmp)
    (admissible_scheme_condition A hAlg hw)
    (admissible_scheme_property A hw)
    (field_property_of_scheme_hypothesis eval2_smul_of_is_homogeneous) eval2_smul_of_is_homogeneous scheme_resolution_aux
    k Y V self_adjoint_lie_projection_reindex coordinate_condition_comp u r hu
  rw [complexity_selection_eq] at h
  rw [← admissible_scheme_selection A hw h_loc_6245 h_loc_12420 eval2_smul_of_is_homogeneous hex,
    scheme_tower_data.finite_type_scheme_condition, scheme_tower_data.finite_type_scheme_condition]
  exact h

end SchemeGeometry_7
