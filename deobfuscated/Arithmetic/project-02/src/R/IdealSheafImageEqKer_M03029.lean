import Mathlib
import R.ExistsCommonNumberField_M94334
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeReductionPrinciples_M51575
import R.OrderLocusSubsetOfPowLe_M14553
import R.TowerAmbientEmbedding_M28606
import R.SchemeTowerOver_M88987
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

theorem ideal_sheaf_image_eq_ker {S X : Scheme.{u}} (f : S ⟶ X) (Z : S.IdealSheafData) :
    ideal_sheaf_image_1 f Z = Scheme.Hom.ker (Z.subschemeι ≫ f) :=
  rfl

theorem support_ideal_image {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (Z : S.IdealSheafData) :
    (↑(ideal_sheaf_image_1 ι Z).support : Set ↥X) = ⇑ι '' (↑Z.support : Set ↥S) := by
  have hqc : AlgebraicGeometry.QuasiCompact (Z.subschemeι ≫ ι) := inferInstance
  have nonvanishing_on_closed_ball_of_frequently := AlgebraicGeometry.Scheme.Hom.isClosedEmbedding ι
  have hrange : Set.range ⇑Z.subschemeι = (↑Z.support : Set ↥S) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι Z
  have hcomp : Set.range ⇑(Z.subschemeι ≫ ι) = ⇑ι '' (↑Z.support : Set ↥S) := by
    rw [← hrange]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨⇑Z.subschemeι y, ⟨y, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩
  have hclosed : IsClosed (⇑ι '' (↑Z.support : Set ↥S)) :=
    nonvanishing_on_closed_ball_of_frequently.isClosedMap _ Z.support.2
  have hsup : (↑(AlgebraicGeometry.Scheme.Hom.ker (Z.subschemeι ≫ ι)).support : Set ↥X)
      = closure (Set.range ⇑(Z.subschemeι ≫ ι)) := by
    rw [AlgebraicGeometry.Scheme.Hom.support_ker]
  rw [ideal_sheaf_image_eq_ker, hsup, hcomp, hclosed.closure_eq]

private theorem exists_iso_kernel_subscheme {W X : Scheme.{u}} (g : W ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion g] :
    ∃ e : W ≅ (Scheme.Hom.ker g).subscheme,
      e.hom ≫ (Scheme.Hom.ker g).subschemeι = g :=
  ⟨asIso (Scheme.Hom.toImage g), Scheme.Hom.toImage_imageι g⟩

private theorem smooth_of_iso_comp {A A' B : Scheme.{u}} (e : A ≅ A') (p : A' ⟶ B)
    (h : AlgebraicGeometry.Smooth (e.hom ≫ p)) : AlgebraicGeometry.Smooth p := by
  have : AlgebraicGeometry.Smooth (e.hom ≫ p) := h
  have h2 : AlgebraicGeometry.Smooth (e.inv ≫ e.hom ≫ p) := inferInstance
  simpa using h2

theorem smooth_ideal_sheaf_image {S X B : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (Z : S.IdealSheafData) (f : X ⟶ B)
    (h : AlgebraicGeometry.Smooth (Z.subschemeι ≫ ι ≫ f)) :
    AlgebraicGeometry.Smooth ((ideal_sheaf_image_1 ι Z).subschemeι ≫ f) := by
  have : AlgebraicGeometry.IsClosedImmersion (Z.subschemeι ≫ ι) := inferInstance
  obtain ⟨e, he⟩ := exists_iso_kernel_subscheme (Z.subschemeι ≫ ι)
  rw [ideal_sheaf_image_eq_ker ι Z]
  refine smooth_of_iso_comp e _ ?_
  rw [← Category.assoc, he, Category.assoc]
  exact h

namespace SchemeTowerOver

theorem extend_tower_proj_zero {X : Scheme.{u}} (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (CategoryStruct.id X) Z) (d : SchemeTowerOver X) :
    (SchemeTowerOver.extend_tower_map Z int_109 d).proj 0 = CategoryStruct.id X := by
  rw [SchemeTowerOver.proj_zero_1, SchemeTowerOver.extend_iso_zero_1, CategoryTheory.Iso.refl_hom]

theorem extend_tower_proj_succ_1 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (CategoryStruct.id X) Z) (d : SchemeTowerOver X) (t : ℕ) :
    (SchemeTowerOver.extend_tower_map Z int_109 d).proj (t + 1) = d.proj t := by
  induction t with
  | zero =>
    have e1 : (SchemeTowerOver.extend_tower_map Z int_109 d).proj (0 + 1)
        = (SchemeTowerOver.extend_tower_map Z int_109 d).map 0 ≫ (SchemeTowerOver.extend_tower_map Z int_109 d).proj 0 :=
      SchemeTowerOver.proj_succ (SchemeTowerOver.extend_tower_map Z int_109 d) 0
    have e2 : (SchemeTowerOver.extend_tower_map Z int_109 d).proj 0 = (SchemeTowerOver.extend_tower_map Z int_109 d).isoZero.hom :=
      SchemeTowerOver.proj_zero_1 (SchemeTowerOver.extend_tower_map Z int_109 d)
    have spe_100 : (SchemeTowerOver.extend_tower_map Z int_109 d).isoZero = Iso.refl X :=
      SchemeTowerOver.extend_iso_zero_1 Z int_109 d
    have finite_prime_condition_of_max_valuation_diff : (SchemeTowerOver.extend_tower_map Z int_109 d).map 0 = d.isoZero.hom :=
      SchemeTowerOver.extend_tower_map_zero Z int_109 d
    have integral_polynomial_hypothesis_of_aux_conditions : d.proj 0 = d.isoZero.hom := SchemeTowerOver.proj_zero_1 d
    rw [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions]
    exact Category.comp_id _
  | succ n ih =>
    have e1 : (SchemeTowerOver.extend_tower_map Z int_109 d).proj (n + 1 + 1)
        = (SchemeTowerOver.extend_tower_map Z int_109 d).map (n + 1) ≫ (SchemeTowerOver.extend_tower_map Z int_109 d).proj (n + 1) :=
      SchemeTowerOver.proj_succ (SchemeTowerOver.extend_tower_map Z int_109 d) (n + 1)
    have e2 : (SchemeTowerOver.extend_tower_map Z int_109 d).map (n + 1) = d.map n :=
      SchemeTowerOver.extend_tower_map_succ Z int_109 d n
    rw [e1, e2, ih]
    exact (SchemeTowerOver.proj_succ d n).symm

theorem extend_tower_transform_succ {X : Scheme.{u}} (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (CategoryStruct.id X) Z) (d : SchemeTowerOver X)
    (I I₁ : X.IdealSheafData) (m : ℕ)
    (h1 : (SchemeTowerOver.extend_tower_map Z int_109 d).ideal_transform_tower I m 1 = I₁.comap d.isoZero.hom) (t : ℕ) :
    (SchemeTowerOver.extend_tower_map Z int_109 d).ideal_transform_tower I m (t + 1) = d.ideal_transform_tower I₁ m t := by
  induction t with
  | zero => exact h1.trans (d.ideal_transform_tower_zero I₁ m).symm
  | succ n ih =>
    rewrite [SchemeTowerOver.tower_transform_step (SchemeTowerOver.extend_tower_map Z int_109 d) I m (n + 1),
      SchemeTowerOver.tower_transform_step d I₁ m n, ih,
      SchemeTowerOver.extend_tower_map_succ Z int_109 d n, SchemeTowerOver.extend_center_succ Z int_109 d n]
    rfl

theorem extend_tower_boundary_one {X : Scheme.{u}} (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (CategoryStruct.id X) Z) (d : SchemeTowerOver X)
    (E E₁ : List X.IdealSheafData)
    (h1 : (SchemeTowerOver.extend_tower_map Z int_109 d).transform_ideal_list_2 E 1
      = List.map (fun D => D.comap d.isoZero.hom) E₁) (t : ℕ) :
    (SchemeTowerOver.extend_tower_map Z int_109 d).transform_ideal_list_2 E (t + 1) = d.transform_ideal_list_2 E₁ t := by
  induction t with
  | zero =>
      rw [SchemeTowerOver.transform_list_zero]
      exact h1
  | succ n ih =>
      rw [SchemeTowerOver.boundary_succ (SchemeTowerOver.extend_tower_map Z int_109 d) E (n + 1),
        SchemeTowerOver.boundary_succ d E₁ n, ih, SchemeTowerOver.extend_tower_map_succ Z int_109 d n,
        SchemeTowerOver.extend_center_succ Z int_109 d n]
      all_goals rfl

end SchemeTowerOver

namespace SchemeGeometry

theorem replace_boundary_tower_compatibility_2 (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (t : ℕ) (ht : t < s.length) :
    AlgebraicGeometry.Smooth
      (((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t).subschemeι ≫
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.structure_morphism_to_spec)) := by
  have eval2_smul_of_is_homogeneous := s.smooth_boundary_strata t ht
  have h_loc_6245 := boundary_step_proj hres hno T j hj I₀ E₀ s hpr t
  have h2 : boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t ≫
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.structure_morphism_to_spec)
      = s.structure_morphism_to_spec t ≫ (replacement_morphism T j hj I₀ E₀ ≫ T.structure_morphism_to_spec) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg
          (fun g : ((IdealSheafTowerWithProjections.compatible_tower_of_centers s).obj t ⟶ T.scheme) => g ≫ T.structure_morphism_to_spec)
          h_loc_6245).trans (Category.assoc _ _ _))
  have key : AlgebraicGeometry.Smooth ((s.center t).subschemeι ≫
      (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t ≫
        ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.structure_morphism_to_spec))) :=
    Eq.mpr
      (congrArg
        (fun g : ((IdealSheafTowerWithProjections.compatible_tower_of_centers s).obj t ⟶ Spec (CommRingCat.of T.base)) =>
          AlgebraicGeometry.Smooth ((s.center t).subschemeι ≫ g)) h2)
      eval2_smul_of_is_homogeneous
  exact Eq.mpr
    (congrArg
      (fun Z : ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj t).IdealSheafData =>
        AlgebraicGeometry.Smooth (Z.subschemeι ≫
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.structure_morphism_to_spec)))
      (boundary_resolution_of_noetherian hres hno T j hj I₀ E₀ s hpr t))
    (smooth_ideal_sheaf_image (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) (s.center t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.structure_morphism_to_spec) key)

theorem replace_boundary_tower_invariance (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (t : ℕ) :
    (↑((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t).support :
        Set ↥((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj t)) =
      ⇑(boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) ''
        (↑((IdealSheafTowerWithProjections.compatible_tower_of_centers s).center t).support :
          Set ↥((IdealSheafTowerWithProjections.compatible_tower_of_centers s).obj t)) := by
  have h1 : (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t =
      ideal_sheaf_image_1 (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) (s.center t) :=
    boundary_resolution_of_noetherian hres hno T j hj I₀ E₀ s hpr t
  have h2 : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).center t = s.center t :=
    IdealSheafTowerWithProjections.compatible_tower_center s t
  rw [h1, h2]
  exact support_ideal_image
    (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) (s.center t)

end SchemeGeometry

end SchemeGeometry_7
