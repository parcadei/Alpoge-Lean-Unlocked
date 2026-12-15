import Mathlib
import R.CompatibleBlowupStep_M30114
import R.EtaleCoordinateChart_M97060
import R.IdealSheavesNilOfSmooth_M93428
import R.SchemeHypothesis_M88821
import R.AffineTargetData_M21731
import R.SmoothPushforward_M01475
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

def scheme_base_change_condition_1 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
    (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → ideal_sheaves_over_field q []

theorem scheme_resolution_aux : scheme_base_change_condition_1.{u} := by
  intro k _ _ A q hq
  have : AlgebraicGeometry.Smooth q := hq
  exact ideal_sheaves_nil_of_smooth_1 q

theorem admissible_scheme_property (A : scheme_data_type.{u}) (h : scheme_admissible A) :
    (scheme_of_admissible_data A h).resolution_invariance := by
  intro k _ _ Y p _ _ _ _ D i hi
  have hi' : i < ((D.assemble_scheme_data A).blowup_sequence (h k Y p D)).compatible_blowup_step.length := hi
  exact BlowupSequence_1.compressed_center_ne_top _ hi'

theorem admissible_scheme_selection (A : scheme_data_type.{u}) (h : scheme_admissible A)
    (h_loc_6245 : scheme_compatibility_1.{u}) (h_loc_23664 : scheme_invariance.{u})
    (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (hw : scheme_invariance_condition_1 A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous) :
    (scheme_of_admissible_data A h).combine_scheme_rules (resolution_of_compatibility h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous) =
      local_scheme_construction A h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous hw := by
  funext k _ _ Y p _ _ _ _
  rw [scheme_tower_data.finite_type_scheme_condition, scheme_compatibility_of_invariance]
  exact admissible_scheme_compatibility_1 A h h_loc_6245 h_loc_23664 eval2_smul_of_is_homogeneous hw k Y p

end SchemeGeometry_7

end
