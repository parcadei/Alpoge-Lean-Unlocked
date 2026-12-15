import Mathlib
import R.LiftUnique_M92452
import R.ExistsCommonNumberField_M94334
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsBoundAfterMatrixMap_M56247
import R.BoundaryPrefixInvariance_M32825
import R.AffineChartOfIdealSpan_M50338
import R.ContDiffClmApplyOfContDiff_M10244
import R.BoundaryAdjustedIdealEqOfUnique_M38837
import R.ExistsRootReflectionMatrix_M99844
import R.TowerDimLe_M81764
import R.IsClosedOfSchemeSubset_M76036
import R.EventuallySiegelFamilyEstimate_M85715
import R.SmoothPushforward_M01475
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

namespace SchemeGeometry

private theorem smooth_of_iso {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] :
    AlgebraicGeometry.Smooth g := inferInstance

private theorem surjective_of_ring_iso {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] :
    AlgebraicGeometry.Surjective g := inferInstance

private theorem comap_congr_1 {X W : Scheme.{u}} {a b : W ⟶ X} (h : a = b)
    (I : X.IdealSheafData) : I.comap a = I.comap b := by
  rw [h]

private theorem list_comap_comp_1 {X Y W : Scheme.{u}} (a : W ⟶ Y) (b : Y ⟶ X)
    (M : List X.IdealSheafData) :
    List.map (fun D : Y.IdealSheafData => D.comap a)
        (List.map (fun D : X.IdealSheafData => D.comap b) M)
      = List.map (fun D : X.IdealSheafData => D.comap (a ≫ b)) M := by
  induction M with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons]
      rw [← Scheme.IdealSheafData.comap_comp, ih]

private theorem list_comap_congr {X W : Scheme.{u}} {a b : W ⟶ X} (h : a = b)
    (M : List X.IdealSheafData) :
    List.map (fun D : X.IdealSheafData => D.comap a) M
      = List.map (fun D : X.IdealSheafData => D.comap b) M := by
  rw [h]

private theorem boundary_relation_congr_right {X : Scheme.{u}} {A B B' : List X.IdealSheafData}
    (h : SchemeOverField.boundary_list_relation A B) (hB : B = B') : SchemeOverField.boundary_list_relation A B' :=
  hB ▸ h

private theorem boundary_fiber_pullback (T : SchemeOverField.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (K : Type u) [Field K] (f : T.base →+* K)
    (Z : (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData)
    (int_109 : Z = (T.boundary.get ⟨j, hj⟩).comap (base_field_fiber T K f)) :
    IsPullback (eventual_measure_preserving_hom (base_field_fiber T K f) (T.boundary.get ⟨j, hj⟩) Z int_109)
      (Z.subschemeι ≫ (T.stable_under_base_changed_endomorphism K f).structure_morphism_to_spec)
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec)
      (spec_map_of_field_hom T.base K f) := by
  have h2 : IsPullback (base_field_fiber T K f) ((T.stable_under_base_changed_endomorphism K f).structure_morphism_to_spec) T.structure_morphism_to_spec
      (spec_map_of_field_hom T.base K f) := IsPullback.of_hasPullback _ _
  exact (is_pullback_subscheme_comap _ _ (base_field_fiber T K f)
    (T.boundary.get ⟨j, hj⟩) Z int_109).paste_vert h2

theorem boundary_entry_base_change (T : SchemeOverField.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData) (h_le_5530 : j < E'.length)
    (h_loc_13102 : E'.get ⟨j, h_le_5530⟩ = (T.boundary.get ⟨j, hj⟩).comap (base_field_fiber T K f))
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (I₀' : (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData)
    (h_loc_9778 : List (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData)
    (h_loc_9123 : I₀' = I₀.comap (base_field_fiber T K f))
    (h_ne_zero_84 : SchemeOverField.boundary_list_relation (List.take (E'.length - 1) (h_loc_9778.eraseIdx j))
      (List.map (fun D => D.comap (base_field_fiber T K f))
        (List.take (T.boundary.length - 1) (E₀.eraseIdx j)))) :
    ∃ (E'' : List ((replace_boundary_data T j hj I₀ E₀).stable_under_base_changed_endomorphism K f).scheme.IdealSheafData)
      (e : (E'.get ⟨j, h_le_5530⟩).subscheme ⟶ ((replace_boundary_data T j hj I₀ E₀).stable_under_base_changed_endomorphism K f).scheme),
      AlgebraicGeometry.Smooth e ∧
      AlgebraicGeometry.Surjective e ∧
      SchemeOverField.boundary_list_relation E'' ((replace_boundary_data T j hj I₀ E₀).stable_under_base_changed_endomorphism K f).boundary ∧
      e ≫ CategoryTheory.Limits.pullback.fst (replace_boundary_data T j hj I₀ E₀).structure_morphism_to_spec
            (spec_map_of_field_hom (replace_boundary_data T j hj I₀ E₀).base K f) =
          boundary_pullback_data T j hj I₀ E₀ (T.stable_under_base_changed_endomorphism K f).scheme (base_field_fiber T K f)
            (E'.get ⟨j, h_le_5530⟩) h_loc_13102 ∧
      e ≫ (((replace_boundary_data T j hj I₀ E₀).stable_under_base_changed_endomorphism K f).with_boundary E'').structure_morphism_to_spec =
          (E'.get ⟨j, h_le_5530⟩).subschemeι ≫ (T.stable_under_base_changed_endomorphism K f).structure_morphism_to_spec ∧
      SchemeOverField.boundary_list_relation
        (List.map (fun D => D.comap (E'.get ⟨j, h_le_5530⟩).subschemeι)
          (List.take (E'.length - 1) (h_loc_9778.eraseIdx j)))
        (List.map (fun D => D.comap e) E'') ∧
      (((T.stable_under_base_changed_endomorphism K f).subst (E'.get ⟨j, h_le_5530⟩).subscheme
            ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ (T.stable_under_base_changed_endomorphism K f).structure_morphism_to_spec)
            (I₀'.comap (E'.get ⟨j, h_le_5530⟩).subschemeι)
            (List.map (fun D => D.comap (E'.get ⟨j, h_le_5530⟩).subschemeι)
              (List.take (E'.length - 1) (h_loc_9778.eraseIdx j)))).theta_value_entry_nonvanishing →
          (((replace_boundary_data T j hj I₀ E₀).stable_under_base_changed_endomorphism K f).with_boundary E'').theta_value_entry_nonvanishing) ∧
      (((replace_boundary_data T j hj I₀ E₀).stable_under_base_changed_endomorphism K f).with_boundary E'').dim =
        ((T.stable_under_base_changed_endomorphism K f).subst (E'.get ⟨j, h_le_5530⟩).subscheme
            ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ (T.stable_under_base_changed_endomorphism K f).structure_morphism_to_spec)
            (I₀'.comap (E'.get ⟨j, h_le_5530⟩).subschemeι)
            (List.map (fun D => D.comap (E'.get ⟨j, h_le_5530⟩).subschemeι)
              (List.take (E'.length - 1) (h_loc_9778.eraseIdx j)))).dim := by
  classical
  subst h_loc_9123
  have hsq : IsPullback
      (eventual_measure_preserving_hom (base_field_fiber T K f) (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_le_5530⟩) h_loc_13102)
      ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ (T.stable_under_base_changed_endomorphism K f).structure_morphism_to_spec)
      (replace_boundary_data T j hj I₀ E₀).structure_morphism_to_spec
      (spec_map_of_field_hom (replace_boundary_data T j hj I₀ E₀).base K f) :=
    boundary_fiber_pullback T j hj K f (E'.get ⟨j, h_le_5530⟩) h_loc_13102
  have hQ : IsPullback
      (CategoryTheory.Limits.pullback.fst (replace_boundary_data T j hj I₀ E₀).structure_morphism_to_spec
        (spec_map_of_field_hom (replace_boundary_data T j hj I₀ E₀).base K f))
      (CategoryTheory.Limits.pullback.snd (replace_boundary_data T j hj I₀ E₀).structure_morphism_to_spec
        (spec_map_of_field_hom (replace_boundary_data T j hj I₀ E₀).base K f))
      (replace_boundary_data T j hj I₀ E₀).structure_morphism_to_spec
      (spec_map_of_field_hom (replace_boundary_data T j hj I₀ E₀).base K f) :=
    IsPullback.of_hasPullback _ _
  obtain ⟨eval_product_coeff_relation, hfst, hsnd, h_loc_456, h_le_5143⟩ :
      ∃ eval_product_coeff_relation : _ ≅ _,
        eval_product_coeff_relation.hom ≫ CategoryTheory.Limits.pullback.fst (replace_boundary_data T j hj I₀ E₀).structure_morphism_to_spec
              (spec_map_of_field_hom (replace_boundary_data T j hj I₀ E₀).base K f) =
            eventual_measure_preserving_hom (base_field_fiber T K f) (T.boundary.get ⟨j, hj⟩)
              (E'.get ⟨j, h_le_5530⟩) h_loc_13102 ∧
          eval_product_coeff_relation.hom ≫ CategoryTheory.Limits.pullback.snd (replace_boundary_data T j hj I₀ E₀).structure_morphism_to_spec
              (spec_map_of_field_hom (replace_boundary_data T j hj I₀ E₀).base K f) =
            (E'.get ⟨j, h_le_5530⟩).subschemeι ≫ (T.stable_under_base_changed_endomorphism K f).structure_morphism_to_spec ∧
          eval_product_coeff_relation.inv ≫ eventual_measure_preserving_hom (base_field_fiber T K f) (T.boundary.get ⟨j, hj⟩)
              (E'.get ⟨j, h_le_5530⟩) h_loc_13102 =
            CategoryTheory.Limits.pullback.fst (replace_boundary_data T j hj I₀ E₀).structure_morphism_to_spec
              (spec_map_of_field_hom (replace_boundary_data T j hj I₀ E₀).base K f) ∧
          eval_product_coeff_relation.inv ≫ ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ (T.stable_under_base_changed_endomorphism K f).structure_morphism_to_spec) =
            CategoryTheory.Limits.pullback.snd (replace_boundary_data T j hj I₀ E₀).structure_morphism_to_spec
              (spec_map_of_field_hom (replace_boundary_data T j hj I₀ E₀).base K f) :=
    ⟨hsq.isoIsPullback _ _ hQ, hsq.isoIsPullback_hom_fst _ _ hQ,
      hsq.isoIsPullback_hom_snd _ _ hQ, hsq.isoIsPullback_inv_fst _ _ hQ,
      hsq.isoIsPullback_inv_snd _ _ hQ⟩
  have h_loc_5855 : boundary_pullback_data T j hj I₀ E₀ (T.stable_under_base_changed_endomorphism K f).scheme (base_field_fiber T K f)
        (E'.get ⟨j, h_le_5530⟩) h_loc_13102
      = eventual_measure_preserving_hom (base_field_fiber T K f) (T.boundary.get ⟨j, hj⟩)
          (E'.get ⟨j, h_le_5530⟩) h_loc_13102 := rfl
  have hbe := boundary_relation_comap (base_field_fiber T K f) (T.boundary.get ⟨j, hj⟩)
      (E'.get ⟨j, h_le_5530⟩) h_loc_13102 (List.take (T.boundary.length - 1) (E₀.eraseIdx j))
      (List.take (E'.length - 1) (h_loc_9778.eraseIdx j)) h_ne_zero_84
  refine ⟨List.map (fun D : (E'.get ⟨j, h_le_5530⟩).subscheme.IdealSheafData => D.comap eval_product_coeff_relation.inv)
      (List.map (fun D : (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData =>
        D.comap (E'.get ⟨j, h_le_5530⟩).subschemeι) (List.take (E'.length - 1) (h_loc_9778.eraseIdx j))),
      eval_product_coeff_relation.hom, ?_, ?_, ?_, hfst.trans h_loc_5855.symm, hsnd, ?_, ?_,
      scheme_complexity_iso eval_product_coeff_relation.symm⟩
  · exact smooth_of_iso eval_product_coeff_relation.hom
  · exact surjective_of_ring_iso eval_product_coeff_relation.hom
  · exact boundary_relation_congr_right (SchemeOverField.boundary_list_relation.exi_108 eval_product_coeff_relation.inv hbe)
      (((list_comap_comp_1 eval_product_coeff_relation.inv (eventual_measure_preserving_hom (base_field_fiber T K f)
            (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_le_5530⟩) h_loc_13102) _).trans
          (list_comap_congr h_loc_456 _)).trans
        (SchemeOverField.base_change_boundary (replace_boundary_data T j hj I₀ E₀) K f).symm)
  · exact boundary_relation_congr_right (SchemeOverField.boundary_list_relation.exists_root_reflection_matrix _)
      (((list_comap_comp_1 eval_product_coeff_relation.hom eval_product_coeff_relation.inv _).trans
          (list_comap_congr eval_product_coeff_relation.hom_inv_id _)).trans (list_comap_id _ _)).symm
  · intro hS
    have com_102 := normalized_gap_basis_of_iso eval_product_coeff_relation.symm
      ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ (T.stable_under_base_changed_endomorphism K f).structure_morphism_to_spec)
      ((I₀.comap (base_field_fiber T K f)).comap (E'.get ⟨j, h_le_5530⟩).subschemeι) T.mult
      (List.map (fun D : (T.stable_under_base_changed_endomorphism K f).scheme.IdealSheafData =>
        D.comap (E'.get ⟨j, h_le_5530⟩).subschemeι) (List.take (E'.length - 1) (h_loc_9778.eraseIdx j))) hS
    have hp : eval_product_coeff_relation.symm.hom ≫ ((E'.get ⟨j, h_le_5530⟩).subschemeι ≫ (T.stable_under_base_changed_endomorphism K f).structure_morphism_to_spec)
        = ((replace_boundary_data T j hj I₀ E₀).stable_under_base_changed_endomorphism K f).structure_morphism_to_spec := h_le_5143
    have s1 : (I₀.comap (base_field_fiber T K f)).comap (E'.get ⟨j, h_le_5530⟩).subschemeι
        = (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι).comap
            (eventual_measure_preserving_hom (base_field_fiber T K f) (T.boundary.get ⟨j, hj⟩)
              (E'.get ⟨j, h_le_5530⟩) h_loc_13102) :=
      (subscheme_comap_naturality (base_field_fiber T K f) (T.boundary.get ⟨j, hj⟩)
        (E'.get ⟨j, h_le_5530⟩) h_loc_13102 I₀).symm
    have hI : ((I₀.comap (base_field_fiber T K f)).comap
          (E'.get ⟨j, h_le_5530⟩).subschemeι).comap eval_product_coeff_relation.symm.hom
        = ((replace_boundary_data T j hj I₀ E₀).stable_under_base_changed_endomorphism K f).ideal :=
      (congrArg (fun J : (E'.get ⟨j, h_le_5530⟩).subscheme.IdealSheafData => J.comap eval_product_coeff_relation.symm.hom)
          s1).trans
        (((Scheme.IdealSheafData.comap_comp _ eval_product_coeff_relation.symm.hom _).symm.trans
            (comap_congr_1 h_loc_456 _)).trans
          (SchemeOverField.base_change_ideal_eq_comap (replace_boundary_data T j hj I₀ E₀) K f).symm)
    exact scheme_with_ideal_congr_1 hp hI rfl rfl com_102

end SchemeGeometry

end SchemeGeometry_7
