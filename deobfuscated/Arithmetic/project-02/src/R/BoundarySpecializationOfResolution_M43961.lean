import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafPullbackEqComap_M66304
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.StableUnderBaseChangedEndomorphism_M91027
import R.BoundaryStepMapEqComp_M40691
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeReductionPrinciples_M51575
import R.BoundaryIdealsEq_M76172
import R.IdealSheafImageEqKer_M03029
import R.TowerAmbientEmbedding_M28606
import R.SchemeTowerOver_M88987
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

namespace SchemeGeometry

theorem order_locus_disjoint_kernel_support
    {S X : Scheme.{u}} (ι : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion ι]
    (J : X.IdealSheafData) (m : ℕ) (h : order_at_least_locus (J.comap ι) m = ∅) :
    order_at_least_locus J m ∩ (↑(Scheme.Hom.ker ι).support : Set ↥X) = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx exists_det_difference_representation
  have nonvanishing_on_closed_ball_of_frequently : IsClosed (Set.range ⇑ι.base) :=
    (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding ι).isClosed_range
  have hx1 : x ∈ closure (Set.range ⇑ι.base) := by
    rw [Scheme.Hom.support_ker ι] at exists_det_difference_representation
    exact exists_det_difference_representation
  rw [nonvanishing_on_closed_ball_of_frequently.closure_eq] at hx1
  obtain ⟨y, hy⟩ := hx1
  have hxo : (m : ℕ∞) ≤ ideal_order_at J x := hx
  have h3 : (m : ℕ∞) ≤ ideal_order_at (J.comap ι) y := by
    refine le_trans ?_ (order_le_comap_order ι J y)
    rw [hy]
    exact hxo
  have h4 : y ∈ order_at_least_locus (J.comap ι) m := h3
  rw [h] at h4
  exact h4

theorem boundary_specialization_of_resolution
    (hres : scheme_resolution_property_3.{u}) (hno : noetherian_of_ideal_morphism_condition.{u})
    (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (s : (boundary_stage_1 T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (height_ratio_le : ∀ i < s.length,
      ∃ B : ((resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).obj
          (i + 1)).IdealSheafData,
        pullback_ideal_sheaf
            ((resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).map i)
            ((resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).center i) ^ T.mult *
            B =
          (((resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).ideal_transform_tower
              (distinguished_ideal T) T.mult i).comap
            ((resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).map i)))
    (hempty : order_at_least_locus (s.ideal s.length) T.mult = ∅) :
    order_at_least_locus
          ((resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).ideal_transform_tower
            T.ideal T.mult s.length)
          T.mult ∩
        (↑(Scheme.Hom.ker
              (boundary_resolution_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr
                s.length)).support :
          Set ↥((resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).obj s.length)) =
      ∅ := by
  have local_valuation_transfer_of_variable_family : distinguished_ideal T = T.ideal := by
    show T.ideal.comap (CategoryStruct.id T.scheme) = T.ideal
    simp
  have hcomap := boundary_step_transform_induction hres hno T j hj (distinguished_ideal T) (boundary_ideals T)
    s hpr s.length le_rfl height_ratio_le
  have h_loc_13786 :
      (resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).ideal_transform_tower
          T.ideal T.mult s.length =
        (resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).ideal_transform_tower
          (distinguished_ideal T) T.mult s.length :=
    congrArg
      (fun I => (resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).ideal_transform_tower
        I T.mult s.length) local_valuation_transfer_of_variable_family.symm
  refine order_locus_disjoint_kernel_support
    (boundary_resolution_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr s.length) _ T.mult ?_
  rw [h_loc_13786, hcomap]
  exact hempty

theorem boundary_identity_of_resolution
    (hres : scheme_resolution_property_3.{u}) (hno : noetherian_of_ideal_morphism_condition.{u})
    (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (CategoryStruct.id T.scheme) (boundary_ideal_sheaf T j hj))
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (height_ratio_le : ∀ i < s.length,
      ∃ B : ((resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr).obj
          (i + 1)).IdealSheafData,
        pullback_ideal_sheaf
            ((resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr).map i)
            ((resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr).center i) ^
              T.mult * B =
          (((resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr).ideal_transform_tower
              (boundary_ideal T j hj) T.mult i).comap
            ((resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr).map i)))
    (bounded_field_representation_one :
      (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
            (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).ideal_transform_tower
          T.ideal T.mult 1 =
        (boundary_ideal T j hj).comap
          (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr).isoZero.hom)
    (hempty : order_at_least_locus (s.ideal s.length) T.mult = ∅) :
    order_at_least_locus
          ((SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
                (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s
                  hpr)).ideal_transform_tower
            T.ideal T.mult (s.length + 1))
          T.mult ∩
        (↑(Scheme.Hom.ker
              (boundary_resolution_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr
                s.length)).support :
          Set ↥((resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr).obj
            s.length)) =
      ∅ := by
  have h1 := SchemeTowerOver.extend_tower_transform_succ (boundary_ideal_sheaf T j hj) hb
    (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)
    T.ideal (boundary_ideal T j hj) T.mult bounded_field_representation_one s.length
  have h2 := boundary_step_transform_induction hres hno T j hj (boundary_ideal T j hj)
    (boundary_at_index T j hj) s hpr s.length le_rfl height_ratio_le
  refine order_locus_disjoint_kernel_support
    (boundary_resolution_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr s.length)
    _ T.mult ?_
  rw [h1, h2]
  exact hempty

end SchemeGeometry

end SchemeGeometry_7
