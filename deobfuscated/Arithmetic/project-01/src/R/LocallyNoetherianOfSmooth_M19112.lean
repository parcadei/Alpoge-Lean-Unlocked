import Mathlib
import R.SmoothCompOfCenterCondition_M40120
import R.LaurentCoefficientBound_M09965
import R.EtaleCoordinateChart_M97060
import R.IdealBoundaryOfSmoothCenter_M97966
import R.BlowupBoundaryTransform_M78106
import R.OpenLePreimageTop_M26590
import R.MemOrderAtLeastLocus_M29553
import R.SchemeTowerOver_M88987
import R.SchemeTowerIdealConditions_M49967
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

private theorem locally_noetherian_of_smooth (k : Type u) [Field k]
    {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q] :
    IsLocallyNoetherian Y :=
  AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian q

theorem ideal_conditions_of_center_tower (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (d : SchemeTowerOver X)
    (hd : d.SchemeTowerIdealConditions p I m E) (hI : ∀ x : ↥X, ideal_order_at I x ≤ (m : ℕ∞))
    (t : ℕ) (ht : t ≤ d.length) :
    AlgebraicGeometry.Smooth (d.proj t ≫ p) ∧
      ∀ x : ↥(d.obj t), ideal_order_at (d.ideal_transform_tower I m t) x ≤ (m : ℕ∞) := by
  revert ht
  induction t with
  | zero =>
      intro _
      refine ⟨?_, ?_⟩
      · rw [SchemeTowerOver.proj_zero_1]
        infer_instance
      · intro x
        rw [SchemeTowerOver.ideal_transform_tower_zero, ideal_order_open_immersion]
        exact hI _
  | succ s ih =>
      intro hs
      have hs' : s < d.length := hs
      obtain ⟨h_arg_3852, h_arg_3923⟩ := ih (le_of_lt hs')
      have : AlgebraicGeometry.Smooth (d.proj s ≫ p) := h_arg_3852
      have hπ : ideal_morphism_condition (d.map s) (d.center s) := d.boundary_lt_eq s hs'
      have h_loc_23664 : boundary_resolution_condition (d.proj s ≫ p) (d.center s) (d.transform_ideal_list_2 E s) := hd.boundary_open_subscheme_property s hs'
      have h_loc_20402 : AlgebraicGeometry.Smooth (d.proj (s + 1) ≫ p) := by
        rw [SchemeTowerOver.proj_succ, Category.assoc]
        exact smooth_comp_of_center_condition h_loc_23664 hπ
      refine ⟨h_loc_20402, ?_⟩
      have : AlgebraicGeometry.Smooth (d.proj (s + 1) ≫ p) := h_loc_20402
      have : IsLocallyNoetherian (d.obj (s + 1)) :=
        locally_noetherian_of_smooth k (d.proj (s + 1) ≫ p)
      have h_le_4670 : d.ideal_transform_tower I m s ≤ (d.center s) ^ m :=
        ideal_boundary_of_smooth_center (d.proj s ≫ p) (d.center s) (d.ideal_transform_tower I m s) (d.transform_ideal_list_2 E s)
          h_loc_23664 m (hd.invariant_boundary_lt_eq s hs')
      have h_loc_5482 : d.ideal_transform_tower I m (s + 1)
          = controlled_transform (d.map s) (d.center s) (d.ideal_transform_tower I m s) m hπ h_le_4670 :=
        eq_controlled_transform (d.map s) (d.center s) (d.ideal_transform_tower I m s) m hπ h_le_4670
          (d.ideal_transform_tower I m (s + 1)) (d.ideal_transform_comparison I m s (hd.exists_pow_eq_point s hs'))
      intro x
      rw [h_loc_5482]
      exact boundary_resolution_transform_1 k (d.proj s ≫ p) (d.map s) (d.center s)
        (d.transform_ideal_list_2 E s) h_loc_23664 hπ (d.ideal_transform_tower I m s) m h_le_4670 h_arg_3923 x

theorem tower_conditions_initial_ideal (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (d : SchemeTowerOver X)
    (hd : d.SchemeTowerIdealConditions p I m E) (hI : ∀ x : ↥X, ideal_order_at I x ≤ (m : ℕ∞))
    (t : ℕ) (ht : t ≤ d.length) (x : ↥(d.obj t)) :
    ideal_order_at (d.ideal_transform_tower I m t) x ≤ (m : ℕ∞) :=
  (ideal_conditions_of_center_tower k p I m E d hd hI t ht).2 x

end SchemeGeometry_7
