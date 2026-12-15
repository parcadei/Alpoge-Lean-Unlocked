import Mathlib
import R.SchemeResolutionProperty_M25534
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsBoundAfterMatrixMap_M56247
import R.BoundaryPrefixInvariance_M32825
import R.IdealSheafComapLaws_M59391
import R.SmoothOfIsPullback_M73022
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeReductionPrinciples_M51575
import R.BoundaryIdealsEq_M76172
import R.TowerAmbientEmbedding_M28606
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

theorem boundary_relation_specialization
    (h_arg_6395 : ∀ (S : SchemeOverField.{u}) (F : List S.scheme.IdealSheafData), S.theta_value_entry_nonvanishing →
      SchemeOverField.boundary_list_relation S.boundary F → (S.with_boundary F).theta_value_entry_nonvanishing)
    (T : SchemeOverField.{u}) (E' : List T.scheme.IdealSheafData)
    (h_loc_14001 : SchemeOverField.boundary_list_relation T.boundary E')
    (hV : (T.with_boundary E').theta_value_entry_nonvanishing) : T.theta_value_entry_nonvanishing := by
  have h_loc_20109 : SchemeOverField.boundary_list_relation (T.with_boundary E').boundary T.boundary := h_loc_14001.symm
  have h := h_arg_6395 (T.with_boundary E') T.boundary hV h_loc_20109
  have he : (T.with_boundary E').with_boundary T.boundary = T := SchemeOverField.with_boundary_self T
  rwa [he] at h

private theorem boundary_ideal_with_boundary (S : SchemeOverField.{u})
    (E' : List S.scheme.IdealSheafData) (j : ℕ) (h_le_5530 : j < E'.length)
    (hj : j < S.boundary.length)
    (h_loc_13102 : E'.get ⟨j, h_le_5530⟩ = S.boundary.get ⟨j, hj⟩) :
    SchemeGeometry.boundary_ideal_sheaf (S.with_boundary E') j h_le_5530 = SchemeGeometry.boundary_ideal_sheaf S j hj := by
  rw [SchemeGeometry.boundary_ideal_eq (S.with_boundary E') j h_le_5530,
    SchemeGeometry.boundary_ideal_eq S j hj]
  exact congrArg (fun D => SchemeGeometry.modify_ideal_along_divisor S.ideal S.mult D) h_loc_13102

private theorem distinguished_ideal_eq_1 (S : SchemeOverField.{u}) :
    SchemeGeometry.distinguished_ideal S = S.ideal := by
  unfold SchemeGeometry.distinguished_ideal
  simp [Scheme.IdealSheafData.comap_id]

theorem normalized_basis_boundary_replacement
    {hres : scheme_resolution_property_3.{u}} {hno : noetherian_of_ideal_morphism_condition.{u}}
    (h_gt_5 : SchemeReductionPrinciples hres hno)
    (h_arg_6395 : ∀ (S : SchemeOverField.{u}) (F : List S.scheme.IdealSheafData), S.theta_value_entry_nonvanishing →
      SchemeOverField.boundary_list_relation S.boundary F → (S.with_boundary F).theta_value_entry_nonvanishing) :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
        (E' : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData),
        SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism K f).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (h_le_5530 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.stable_under_base_changed_endomorphism K f).boundary →
          ((T.stable_under_base_changed_endomorphism K f).with_boundary E').theta_value_entry_nonvanishing →
            SchemeGeometry.boundary_ideal_sheaf ((T.stable_under_base_changed_endomorphism K f).with_boundary E') j h_le_5530 =
              (SchemeGeometry.boundary_ideal_sheaf T j hj).comap (base_field_fiber T K f) := by
  intro T hV K iK h_arg_9952 f E' h_loc_14001 j hj h_le_5530 h_loc_24431 hV'
  have h_le_2148 : (T.stable_under_base_changed_endomorphism K f).theta_value_entry_nonvanishing :=
    boundary_relation_specialization h_arg_6395 (T.stable_under_base_changed_endomorphism K f) E' h_loc_14001 hV'
  have hj' : j < (T.stable_under_base_changed_endomorphism K f).boundary.length := by
    have h := congrArg List.length h_loc_24431
    rw [List.length_take, List.length_take] at h
    omega
  have h_loc_13102 : E'.get ⟨j, h_le_5530⟩ = (T.stable_under_base_changed_endomorphism K f).boundary.get ⟨j, hj'⟩ :=
    get_eq_of_take_eq E' (T.stable_under_base_changed_endomorphism K f).boundary j h_loc_24431 h_le_5530 hj'
  rw [boundary_ideal_with_boundary (T.stable_under_base_changed_endomorphism K f) E' j h_le_5530 hj' h_loc_13102]
  exact h_gt_5.of_normalized_gap_basis T hV K f h_le_2148 j hj hj'

theorem distinguished_ideal_fiber :
    ∀ (T : SchemeOverField.{u}) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData),
      SchemeGeometry.distinguished_ideal ((T.stable_under_base_changed_endomorphism K f).with_boundary E') =
        (SchemeGeometry.distinguished_ideal T).comap (base_field_fiber T K f) := by
  intro T K iK h_arg_9952 f E'
  rw [distinguished_ideal_eq_1, distinguished_ideal_eq_1, SchemeOverField.with_boundary_ideal]
  exact SchemeOverField.base_change_ideal_eq_comap T K f

end SchemeGeometry_7
