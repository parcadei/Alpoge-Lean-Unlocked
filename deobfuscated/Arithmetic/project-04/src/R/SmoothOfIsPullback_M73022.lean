import Mathlib
import R.SchemeResolutionProperty_M25534
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsBoundAfterMatrixMap_M56247
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeReductionPrinciples_M51575
import R.TowerAmbientEmbedding_M28606
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.IdealListProperty_M16639
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

namespace SchemeGeometry

theorem smooth_of_is_pullback (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X)
    (ψ : S' ⟶ S) (hpb : IsPullback σ' ψ φ σ) (hφ : AlgebraicGeometry.Smooth φ) :
    AlgebraicGeometry.Smooth ψ :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) hpb hφ

theorem comap_ne_top_of_surjective_1 (X Y : Scheme.{u}) (h : Y ⟶ X)
    [AlgebraicGeometry.Surjective h] (Z : X.IdealSheafData) (int_109 : Z ≠ ⊤) : Z.comap h ≠ ⊤ := by
  intro hc
  have hsupp : ((Z.comap h).support : Set Y) = ∅ :=
    (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty (Z.comap h)).1 hc
  have eva_108 : ((Z.support : Set X)).Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun he =>
      int_109 ((AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty Z).2 he)
  obtain ⟨x, hx⟩ := eva_108
  obtain ⟨y, rfl⟩ := AlgebraicGeometry.Surjective.surj (f := h) x
  have hy0 : y ∉ ((Z.comap h).support : Set Y) := by
    rw [hsupp]
    simp
  have hy : SchemeGeometry_7.ideal_sheaf_stalk (Z.comap h) y = ⊤ := by
    by_contra hcon
    exact hy0 ((SchemeGeometry_7.mem_support_iff_stalk_ne_top _ _).2 hcon)
  rw [SchemeGeometry_7.stalk_comap_eq_map] at hy
  have h_loc_7303 : SchemeGeometry_7.ideal_sheaf_stalk Z (h.base y) ≠ ⊤ :=
    (SchemeGeometry_7.mem_support_iff_stalk_ne_top _ _).1 hx
  have hle := IsLocalRing.le_maximalIdeal h_loc_7303
  have hsub := (Ideal.map_mono (f := (h.stalkMap y).hom) hle).trans
    (IsLocalRing.map_maximalIdeal_le (h.stalkMap y).hom)
  rw [hy] at hsub
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.1 hsub)

theorem order_locus_comap (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (_hq : h ≫ T.structure_morphism_to_spec = q) (m : ℕ) :
    order_at_least_locus (T.ideal.comap h) m = ⇑h ⁻¹' order_at_least_locus T.ideal m := by
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := hV.smooth
  exact SchemeGeometry_7.order_at_least_locus_comap_smooth T.base T.structure_morphism_to_spec h T.ideal m

private theorem with_boundary_twice (T : SchemeOverField.{u})
    (E F : List T.scheme.IdealSheafData) :
    (T.with_boundary E).with_boundary F = T.with_boundary F := rfl

private theorem boundary_relation_specialization (S : SchemeOverField.{u})
    (E : List S.scheme.IdealSheafData) (h_loc_14001 : SchemeOverField.boundary_list_relation S.boundary E)
    (hV : (S.with_boundary E).theta_value_entry_nonvanishing) : S.theta_value_entry_nonvanishing := by
  have h1 : ((S.with_boundary E).with_boundary S.boundary).theta_value_entry_nonvanishing :=
    SchemeOverField.ideal_list_property _ _ hV h_loc_14001.symm
  rw [with_boundary_twice, SchemeOverField.with_boundary_self] at h1
  exact h1

theorem normalized_basis_with_boundary :
    ∀ (T : SchemeOverField.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
      (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData),
      SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E' →
        ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing → (T.pullback_scheme_data Y q h).theta_value_entry_nonvanishing := by
  intro T Y q h E' h_loc_14001 hV
  exact boundary_relation_specialization (T.pullback_scheme_data Y q h) E' h_loc_14001 hV

theorem boundary_change_invariance
    {hres : scheme_resolution_property_3.{u}} {hno : noetherian_of_ideal_morphism_condition.{u}}
    (h_gt_5 : SchemeReductionPrinciples hres hno)
    (h_arg_6395 : ∀ (T : SchemeOverField.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
      (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData),
      SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E' →
        ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing → (T.pullback_scheme_data Y q h).theta_value_entry_nonvanishing) :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.structure_morphism_to_spec = q →
        ∀ (E' : List Y.IdealSheafData),
          SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (h_le_5530 : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.pullback_scheme_data Y q h).boundary →
            ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing →
              boundary_ideal_sheaf ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530 =
                (boundary_ideal_sheaf T j hj).comap h := by
  intro T hV Y q h eval2_smul_of_is_homogeneous hq E' h_loc_14001 j hj h_le_5530 h_loc_24431 hV'
  have : AlgebraicGeometry.Smooth h := eval2_smul_of_is_homogeneous
  have hj' : j < (T.pullback_scheme_data Y q h).boundary.length := by
    simpa [SchemeOverField.pullback_boundary_eq_map] using hj
  have uniform_number_field_tuple_estimate : (T.pullback_scheme_data Y q h).theta_value_entry_nonvanishing := h_arg_6395 T Y q h E' h_loc_14001 hV'
  rw [pullback_boundary_prefix T j Y q h E' h_le_5530 hj' h_loc_24431]
  exact h_gt_5.normalized_gap_condition_2 T hV Y q h hq uniform_number_field_tuple_estimate j hj hj'

theorem smooth_pullback_criterion {hres : scheme_resolution_property_3.{u}}
    {hno : noetherian_of_ideal_morphism_condition.{u}} (h_gt_5 : SchemeReductionPrinciples hres hno) :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.structure_morphism_to_spec = q →
        ∀ (E' : List Y.IdealSheafData),
          SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (h_le_5530 : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.pullback_scheme_data Y q h).boundary →
            ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing →
              boundary_ideal_sheaf ((T.pullback_scheme_data Y q h).with_boundary E') j h_le_5530 =
                (boundary_ideal_sheaf T j hj).comap h :=
  boundary_change_invariance h_gt_5
    normalized_basis_with_boundary

end SchemeGeometry

end SchemeGeometry_7
