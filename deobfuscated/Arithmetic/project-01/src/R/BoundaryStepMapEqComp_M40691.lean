import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.TransitionIsBlowup_M98547
import R.IdealSheafPullbackEqComap_M66304
import R.LaurentCoefficientBound_M09965
import R.MemSupportComapOfMemSupport_M17658
import R.MapComapClosedImmersion_M18840
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeReductionPrinciples_M51575
import R.TowerAmbientEmbedding_M28606
import R.SchemeTowerOver_M88987
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

theorem pullback_map_comap
    {S S' X X' : Scheme.{u}} (i : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion i]
    (i' : S' ⟶ X') (p : X' ⟶ X) (q : S' ⟶ S) (hsq : i' ≫ p = q ≫ i)
    (Z : S.IdealSheafData) :
    (pullback_ideal_sheaf p (Z.map i)).comap i' = pullback_ideal_sheaf q Z := by
  rw [ideal_sheaf_pullback_eq_comap, ideal_sheaf_pullback_eq_comap, ← Scheme.IdealSheafData.comap_comp, hsq,
    Scheme.IdealSheafData.comap_comp, map_comap_closed_immersion]

theorem pullback_ideal_power_condition
    {S S' X X' : Scheme.{u}} (i : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion i]
    (i' : S' ⟶ X') (p : X' ⟶ X) (q : S' ⟶ S) (hsq : i' ≫ p = q ≫ i)
    (Z : S.IdealSheafData) (h_loc_21380 : ideal_sheaf_condition_3 (pullback_ideal_sheaf q Z))
    (m : ℕ) (A : X.IdealSheafData) (A' : X'.IdealSheafData) (J' : S'.IdealSheafData)
    (hA : pullback_ideal_sheaf p (Z.map i) ^ m * A' = A.comap p)
    (blo_104 : pullback_ideal_sheaf q Z ^ m * J' = (A.comap i).comap q) :
    A'.comap i' = J' := by
  have h1 : (pullback_ideal_sheaf p (Z.map i) ^ m * A').comap i' = (A.comap p).comap i' := by
    rw [hA]
  rw [Scheme.IdealSheafData.ideal_sheaf_comap_mul, Scheme.IdealSheafData.comap_pow,
    pullback_map_comap i i' p q hsq Z,
    ← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp] at h1
  have h2 : pullback_ideal_sheaf q Z ^ m * A'.comap i' = pullback_ideal_sheaf q Z ^ m * J' := by
    rw [h1, blo_104]
  exact (h_loc_21380.pow m).laurent_coefficient_bound h2

namespace SchemeGeometry

variable (hres : scheme_resolution_property_3.{u}) (hno : noetherian_of_ideal_morphism_condition.{u})
    (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)

theorem boundary_step_map_eq_comp (t : ℕ) :
    boundary_resolution_step hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
        (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t =
      s.transition_map t ≫ boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t :=
  tower_component_kernel_comap (T.boundary.get ⟨j, hj⟩).subschemeι
    (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr t

instance closed_immersion_boundary_step (t : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) :=
  closed_immersion_tower_centers (T.boundary.get ⟨j, hj⟩).subschemeι
    (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr t

theorem boundary_resolution_zero :
    boundary_resolution_step hres hno T j hj I₀ E₀ s hpr 0 =
      s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι :=
  component_kernel_comap (T.boundary.get ⟨j, hj⟩).subschemeι
    (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr

private theorem replaced_boundary_tower_property :
    (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).isoZero.hom = 𝟙 T.scheme :=
  congrArg Iso.hom (closed_immersion_center_compatibility (T.boundary.get ⟨j, hj⟩).subschemeι
    (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr)

theorem boundary_step_transform_induction (t : ℕ) (ht : t ≤ s.length)
    (height_ratio_le : ∀ i < t, ∃ B : ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      pullback_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map i)
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        (((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult i).comap
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map i))) :
    ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t).comap
        (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) = s.ideal t := by
  revert ht height_ratio_le
  induction t with
  | zero =>
    intro ht height_ratio_le
    have e1 : ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult 0).comap
        (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr 0) =
          I₀.comap (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr 0 ≫
            (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).isoZero.hom) := by
      rw [SchemeTowerOver.ideal_transform_tower_zero]
      exact (Scheme.IdealSheafData.comap_comp ..).symm
    have e2 : boundary_resolution_step hres hno T j hj I₀ E₀ s hpr 0 ≫
        (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).isoZero.hom =
          s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι := by
      rw [replaced_boundary_tower_property hres hno T j hj I₀ E₀ s hpr,
        boundary_resolution_zero hres hno T j hj I₀ E₀ s hpr]
      exact Category.comp_id _
    have spe_100 : s.ideal 0 =
        I₀.comap (s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) :=
      s.eq_zero_of_pderiv_closed.trans (Scheme.IdealSheafData.comap_comp ..).symm
    exact e1.trans ((congrArg (fun f => I₀.comap f) e2).trans spe_100.symm)
  | succ t IH =>
    intro ht height_ratio_le
    have polynomial_criterion_of_level_bounds : t < s.length := ht
    have h_mem_563 : ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t).comap
        (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) = s.ideal t :=
      IH (Nat.le_of_succ_le ht) (fun i hi => height_ratio_le i (Nat.lt_succ_of_lt hi))
    have h0 := SchemeTowerOver.ideal_transform_comparison (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr) I₀ T.mult t
      (height_ratio_le t (Nat.lt_succ_self t))
    rw [boundary_resolution_of_noetherian hres hno T j hj I₀ E₀ s hpr t] at h0
    have blo_104 : pullback_ideal_sheaf (s.transition_map t) (s.center t) ^ T.mult * s.ideal (t + 1) =
        (((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t).comap
          (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t)).comap (s.transition_map t) := by
      rw [h_mem_563]
      exact s.boundary_index_lt_1 t polynomial_criterion_of_level_bounds
    exact pullback_ideal_power_condition
      (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t)
      (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr (t + 1))
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map t) (s.transition_map t)
      (boundary_step_map_eq_comp hres hno T j hj I₀ E₀ s hpr t) (s.center t)
      (pullback_ideal_sheaf_condition (s.transition_is_blowup t polynomial_criterion_of_level_bounds)) T.mult
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult t)
      ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).ideal_transform_tower I₀ T.mult (t + 1))
      (s.ideal (t + 1)) h0 blo_104

end SchemeGeometry

end SchemeGeometry_7

end
