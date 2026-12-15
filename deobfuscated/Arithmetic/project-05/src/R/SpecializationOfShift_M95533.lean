import Mathlib
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.MarkedReductionCast_M62713
import R.CubicSplittingHeightTransfer_M97270
import R.TowerHeqOfEq_M01718
import R.CubicSplittingHeightData_M29989
import R.SmoothPushforward_M01475
import R.IdealMorphismTransport_M04054
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

namespace SchemeConstructions_1

theorem marked_reduction_of_descent
    (hinv : IdealSheafLocusInvariance.{u}) (P Q : ℕ → Prop) (A : ℕ → scheme_parameter_type.{u})
    (L L' : scheme_parameter_type.{u})
    (h_arg_9589 : ∀ a b : ℕ, a < b → P b → Q a)
    (hei_109 : MarkedReductionCertificate Q L L')
    (height_ratio_le : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) L)
    (h_loc_6437 : ProperCenterCondition hinv P A)
    (h_loc_6657 : SchemeInductionRules hinv P A L) :
    IdealSequenceCertificate P (combine_ideal_sheaf_loci hinv A) L := by
  refine
    { cert := ?_, base_change := ?_, char_zero_scheme_condition_3 := ?_, pushforward := ?_,
      order_le := ?_, center_nonempty := ?_, smooth_scheme_of_char_zero := ?_, char_zero_scheme_condition_2 := ?_,
      char_zero_scheme_condition := ?_, scheme_with_ideal_condition_1 := ?_ }
  · intro T wed_100 hdim hO i hi
    exact combined_loci_stage_bound hinv P A L h_loc_6437 h_loc_6657 T wed_100 hdim
      ((SchemeOverField.order_bound_iff T).mp hO) i hi
  · intro T wed_100 hdim hO K _ _ f E' h_loc_14001 hV' hP' h_loc_12522
    have h_loc_24133 : ∀ x : ↥((T.stable_under_base_changed_endomorphism K f).with_boundary E').scheme,
        ideal_order_at ((T.stable_under_base_changed_endomorphism K f).with_boundary E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (SchemeOverField.order_bound_iff ((T.stable_under_base_changed_endomorphism K f).with_boundary E')).mp h_loc_12522 x
      rwa [SchemeOverField.with_boundary_mult, SchemeOverField.base_change_mult] at h
    exact h_loc_6657.base_change T wed_100 hdim ((SchemeOverField.order_bound_iff T).mp hO) K f E' h_loc_14001 hV'
      hP' h_loc_24133
  · intro T wed_100 hdim hO K _ _ f E' h_loc_14001 hV' hP' h_loc_12522
    have h_loc_24133 : ∀ x : ↥((T.stable_under_base_changed_endomorphism K f).with_boundary E').scheme,
        ideal_order_at ((T.stable_under_base_changed_endomorphism K f).with_boundary E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (SchemeOverField.order_bound_iff ((T.stable_under_base_changed_endomorphism K f).with_boundary E')).mp h_loc_12522 x
      rwa [SchemeOverField.with_boundary_mult, SchemeOverField.base_change_mult] at h
    exact h_loc_6657.char_zero_scheme_condition_3 T wed_100 hdim ((SchemeOverField.order_bound_iff T).mp hO) K f E' h_loc_14001
      hV' hP' h_loc_24133
  · intro T wed_100 hdim hO h_loc_8609 h_loc_2456 Y q e _ hq eval2_smul_of_is_homogeneous J h_lt_451 h_loc_12285 hJi
    exact scheme_induction_of_proper_center hinv P Q A L L' h_loc_6437 h_loc_6657 height_ratio_le hei_109 h_arg_9589 T wed_100 hdim hO
      h_loc_8609 h_loc_2456 Y q e hq eval2_smul_of_is_homogeneous J h_lt_451 h_loc_12285 hJi
  · intro T wed_100 hdim hO i hi x
    exact combined_loci_stage_point hinv P A L h_loc_6657 T wed_100 hdim ((SchemeOverField.order_bound_iff T).mp hO) i hi x
  · intro T wed_100 hdim hO i hi
    exact combined_tower_step hinv P A L h_loc_6437 h_loc_6657 T wed_100 hdim
      ((SchemeOverField.order_bound_iff T).mp hO) i hi
  · intro T wed_100 hdim hO
    exact combined_tower_condition hinv P A L h_loc_6437 h_loc_6657 T wed_100 hdim
      ((SchemeOverField.order_bound_iff T).mp hO)
  · intro T wed_100 hdim hO Y q g _ hq E' h_loc_14001 hV' hP' h_loc_12522
    have h_loc_2456 : ((T.pullback_scheme_data Y q g).with_boundary E').mult = T.mult :=
      (SchemeOverField.with_boundary_mult (T.pullback_scheme_data Y q g) E').trans
        (T.pullback_mult Y q g)
    have h_loc_24133 : ∀ x : ↥((T.pullback_scheme_data Y q g).with_boundary E').scheme,
        ideal_order_at ((T.pullback_scheme_data Y q g).with_boundary E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (SchemeOverField.order_bound_iff ((T.pullback_scheme_data Y q g).with_boundary E')).mp h_loc_12522 x
      rwa [h_loc_2456] at h
    exact h_loc_6657.char_zero_scheme_condition_2 T wed_100 hdim ((SchemeOverField.order_bound_iff T).mp hO) Y q g hq E' h_loc_14001
      hV' hP' h_loc_24133
  · intro T wed_100 hdim hO Y q g _ _ hq E' h_loc_14001 hV' hP' h_loc_12522
    have h_loc_2456 : ((T.pullback_scheme_data Y q g).with_boundary E').mult = T.mult :=
      (SchemeOverField.with_boundary_mult (T.pullback_scheme_data Y q g) E').trans
        (T.pullback_mult Y q g)
    have h_loc_24133 : ∀ x : ↥((T.pullback_scheme_data Y q g).with_boundary E').scheme,
        ideal_order_at ((T.pullback_scheme_data Y q g).with_boundary E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (SchemeOverField.order_bound_iff ((T.pullback_scheme_data Y q g).with_boundary E')).mp h_loc_12522 x
      rwa [h_loc_2456] at h
    exact h_loc_6657.char_zero_scheme_condition T wed_100 hdim ((SchemeOverField.order_bound_iff T).mp hO) Y q g hq
      E' h_loc_14001 hV' hP' h_loc_24133
  · intro T wed_100 hdim hO hemp
    exact combined_length_zero hinv P A T wed_100 hdim
      ((SchemeOverField.order_bound_iff T).mp hO) hemp

theorem specialization_of_shift_1
    (hinv : IdealSheafLocusInvariance.{u}) (n : ℕ) (A : ℕ → scheme_parameter_type.{u})
    (L L' : scheme_parameter_type.{u})
    (hei_109 : MarkedReductionCertificate (fun d => d < n) L L')
    (height_ratio_le : ∀ j : ℕ, BoundaryBaseChangeCompatibility (fun d => d ≤ n) j (A j) L)
    (h_loc_6437 : ProperCenterCondition hinv (fun d => d ≤ n) A)
    (h_loc_6657 : SchemeInductionRules hinv (fun d => d ≤ n) A L) :
    IdealSequenceCertificate (fun d => d ≤ n) (combine_ideal_sheaf_loci hinv A) L :=
  marked_reduction_of_descent hinv (fun d => d ≤ n) (fun d => d < n) A L L'
    (fun _ _ hab hb => lt_of_lt_of_le hab hb) hei_109 height_ratio_le h_loc_6437 h_loc_6657

end SchemeConstructions_1

end SchemeGeometry_7
