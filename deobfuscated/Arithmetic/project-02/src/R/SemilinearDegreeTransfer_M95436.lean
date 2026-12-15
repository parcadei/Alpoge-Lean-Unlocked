import Mathlib
import R.ExistsCommonNumberField_M94334
import R.IdealSheafPullbackEqComap_M66304
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.SchemeTowerOver_M88987
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

open Classical in
noncomputable def semilinear_degree_transfer {Y : Scheme.{u}} (A F : Y.IdealSheafData) (m : ℕ) : Y.IdealSheafData :=
  if h : ∃ B : Y.IdealSheafData, F ^ m * B = A then h.choose else ⊤

theorem pow_mul_quotient {Y : Scheme.{u}} (A F : Y.IdealSheafData) (m : ℕ)
    (h : ∃ B : Y.IdealSheafData, F ^ m * B = A) : F ^ m * semilinear_degree_transfer A F m = A := by
  have hx : semilinear_degree_transfer A F m = h.choose := dif_pos h
  rw [hx]
  exact h.choose_spec

private theorem map_comap_id {X : Scheme.{u}} (E : List X.IdealSheafData) :
    E.map (fun D => D.comap (𝟙 X)) = E := by
  induction E with
  | nil => rfl
  | cons a t ih => simp [Scheme.IdealSheafData.comap_id]

@[simp]
theorem pullback_ideal_id {X : Scheme.{u}} (Z : X.IdealSheafData) :
    pullback_ideal_sheaf (𝟙 X) Z = Z := by
  rw [ideal_sheaf_pullback_eq_comap, Scheme.IdealSheafData.comap_id]

private def single_step_scheme {X : Scheme.{u}} (Z : X.IdealSheafData) : ℕ → Scheme.{u}
  | 0 => X
  | (_ + 1) => exists_extended_bound_model Z

private def single_blowup_transition {X : Scheme.{u}} (Z : X.IdealSheafData) :
    ∀ i : ℕ, single_step_scheme Z (i + 1) ⟶ single_step_scheme Z i
  | 0 => exists_extended_bound_model.proj Z
  | (_ + 1) => 𝟙 (exists_extended_bound_model Z)

private def single_step_center {X : Scheme.{u}} (Z : X.IdealSheafData) :
    ∀ i : ℕ, (single_step_scheme Z i).IdealSheafData
  | 0 => Z
  | (_ + 1) => ⊤

private def blowup_stage_projection {X : Scheme.{u}} (Z : X.IdealSheafData) : ∀ i : ℕ, single_step_scheme Z i ⟶ X
  | 0 => 𝟙 X
  | (_ + 1) => exists_extended_bound_model.proj Z

private def blowup_transform_family {X : Scheme.{u}} (I Z : X.IdealSheafData) (m : ℕ) :
    ∀ i : ℕ, (single_step_scheme Z i).IdealSheafData
  | 0 => I.comap (𝟙 X)
  | (_ + 1) => semilinear_degree_transfer (I.comap (exists_extended_bound_model.proj Z)) (Z.comap (exists_extended_bound_model.proj Z)) m

private def transform_boundary_list {X : Scheme.{u}} (Z : X.IdealSheafData) (E : List X.IdealSheafData) :
    ∀ i : ℕ, List (single_step_scheme Z i).IdealSheafData
  | 0 => E.map (fun D => D.comap (𝟙 X))
  | (_ + 1) =>
      E.map (transform_ideal_sheaf (exists_extended_bound_model.proj Z) Z) ++ [pullback_ideal_sheaf (exists_extended_bound_model.proj Z) Z]

private theorem blowup_map_ideal_condition {X : Scheme.{u}} (Z : X.IdealSheafData) (i : ℕ) (hi : i < 1) :
    ideal_morphism_condition (single_blowup_transition Z i) (single_step_center Z i) := by
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show ideal_morphism_condition (exists_extended_bound_model.proj Z) Z
  exact exists_extended_bound_model.projection_ideal_compatible Z

private def single_blowup_tower {X : Scheme.{u}} (Z : X.IdealSheafData) : SchemeTowerOver X where
  length := 1
  obj := single_step_scheme Z
  map := single_blowup_transition Z
  isoZero := Iso.refl X
  center := single_step_center Z
  boundary_lt_eq := fun i hi => blowup_map_ideal_condition Z i hi

private theorem blowup_projection_succ {X : Scheme.{u}} (Z : X.IdealSheafData) (i : ℕ) :
    blowup_stage_projection Z (i + 1) = single_blowup_transition Z i ≫ blowup_stage_projection Z i := by
  cases i with
  | zero =>
      show exists_extended_bound_model.proj Z = exists_extended_bound_model.proj Z ≫ 𝟙 X
      exact (Category.comp_id _).symm
  | succ j =>
      show exists_extended_bound_model.proj Z = 𝟙 (exists_extended_bound_model Z) ≫ exists_extended_bound_model.proj Z
      exact (Category.id_comp _).symm

private theorem center_subset_order_locus {X : Scheme.{u}} (I Z : X.IdealSheafData) (m : ℕ)
    (h_loc_11950 : (Z.support : Set ↥X) ⊆ order_at_least_locus I m) :
    ∀ i : ℕ, i < 1 →
      ((single_step_center Z i).support : Set ↥(single_step_scheme Z i)) ⊆ order_at_least_locus (blowup_transform_family I Z m i) m := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show (Z.support : Set ↥X) ⊆ order_at_least_locus (I.comap (𝟙 X)) m
  rw [Scheme.IdealSheafData.comap_id]
  exact h_loc_11950

private theorem single_center_smooth {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} (Z : X.IdealSheafData)
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)) :
    ∀ i : ℕ, i < 1 →
      AlgebraicGeometry.Smooth ((single_step_center Z i).subschemeι ≫ blowup_stage_projection Z i ≫ p) := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show AlgebraicGeometry.Smooth (Z.subschemeι ≫ 𝟙 X ≫ p)
  rw [Category.id_comp]
  exact eval2_smul_of_is_homogeneous

private theorem single_center_admissible {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (h_loc_23664 : boundary_resolution_condition p Z E) :
    ∀ i : ℕ, i < 1 →
      boundary_resolution_condition (blowup_stage_projection Z i ≫ p) (single_step_center Z i) (transform_boundary_list Z E i) := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show boundary_resolution_condition (𝟙 X ≫ p) Z (E.map (fun D => D.comap (𝟙 X)))
  rw [map_comap_id E, Category.id_comp]
  exact h_loc_23664

private theorem single_blowup_ideal_transform {X : Scheme.{u}} (I Z : X.IdealSheafData) (m : ℕ)
    (height_ratio_le : ∃ B : (exists_extended_bound_model Z).IdealSheafData,
      (Z.comap (exists_extended_bound_model.proj Z)) ^ m * B = I.comap (exists_extended_bound_model.proj Z)) :
    ∀ i : ℕ, i < 1 →
      pullback_ideal_sheaf (single_blowup_transition Z i) (single_step_center Z i) ^ m * blowup_transform_family I Z m (i + 1) =
        (blowup_transform_family I Z m i).comap (single_blowup_transition Z i) := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show pullback_ideal_sheaf (exists_extended_bound_model.proj Z) Z ^ m *
      semilinear_degree_transfer (I.comap (exists_extended_bound_model.proj Z)) (Z.comap (exists_extended_bound_model.proj Z)) m =
    (I.comap (𝟙 X)).comap (exists_extended_bound_model.proj Z)
  rw [ideal_sheaf_pullback_eq_comap, Scheme.IdealSheafData.comap_id]
  exact pow_mul_quotient _ _ _ height_ratio_le

private theorem single_blowup_boundary {X : Scheme.{u}} (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    ∀ i : ℕ, i < 1 →
      transform_boundary_list Z E (i + 1) =
        (transform_boundary_list Z E i).map (transform_ideal_sheaf (single_blowup_transition Z i) (single_step_center Z i)) ++
          [pullback_ideal_sheaf (single_blowup_transition Z i) (single_step_center Z i)] := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show E.map (transform_ideal_sheaf (exists_extended_bound_model.proj Z) Z) ++ [pullback_ideal_sheaf (exists_extended_bound_model.proj Z) Z] =
      (E.map (fun D => D.comap (𝟙 X))).map (transform_ideal_sheaf (exists_extended_bound_model.proj Z) Z) ++
        [pullback_ideal_sheaf (exists_extended_bound_model.proj Z) Z]
  rw [map_comap_id E]

namespace IdealSheafTowerWithProjections

def smooth_center_tower {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (Z : X.IdealSheafData)
    (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p))
    (h_loc_23664 : boundary_resolution_condition p Z E)
    (h_loc_11950 : (Z.support : Set ↥X) ⊆ order_at_least_locus I m)
    (height_ratio_le : ∃ B : (exists_extended_bound_model Z).IdealSheafData,
      (Z.comap (exists_extended_bound_model.proj Z)) ^ m * B = I.comap (exists_extended_bound_model.proj Z)) :
    IdealSheafTowerWithProjections p I m E where
  toSchemeTowerOver := single_blowup_tower Z
  proj := blowup_stage_projection Z
  proj_zero := rfl
  proj_succ := fun i => blowup_projection_succ Z i
  ideal := blowup_transform_family I Z m
  boundary := transform_boundary_list Z E
  eq_zero_of_pderiv_closed := rfl
  boundary_zero := rfl
  invariant_boundary_lt_eq := center_subset_order_locus I Z m h_loc_11950
  smooth_boundary_strata := single_center_smooth Z eval2_smul_of_is_homogeneous
  boundary_open_subscheme_property := single_center_admissible Z E h_loc_23664
  boundary_index_lt_1 := single_blowup_ideal_transform I Z m height_ratio_le
  local_index_lt := single_blowup_boundary Z E

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {Z : X.IdealSheafData}
  (eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)) (h_loc_23664 : boundary_resolution_condition p Z E)
  (h_loc_11950 : (Z.support : Set ↥X) ⊆ order_at_least_locus I m)
  (height_ratio_le : ∃ B : (exists_extended_bound_model Z).IdealSheafData,
    (Z.comap (exists_extended_bound_model.proj Z)) ^ m * B = I.comap (exists_extended_bound_model.proj Z))

@[simp]
theorem single_tower_length :
    (smooth_center_tower p I m E Z eval2_smul_of_is_homogeneous h_loc_23664 h_loc_11950 height_ratio_le).toSchemeTowerOver.length = 1 := rfl

@[simp]
theorem single_tower_obj_succ (i : ℕ) :
    (smooth_center_tower p I m E Z eval2_smul_of_is_homogeneous h_loc_23664 h_loc_11950 height_ratio_le).toSchemeTowerOver.obj (i + 1) = exists_extended_bound_model Z := rfl

theorem single_tower_obj_zero :
    (smooth_center_tower p I m E Z eval2_smul_of_is_homogeneous h_loc_23664 h_loc_11950 height_ratio_le).toSchemeTowerOver.obj 0 = X := rfl

theorem single_tower_map_zero :
    (smooth_center_tower p I m E Z eval2_smul_of_is_homogeneous h_loc_23664 h_loc_11950 height_ratio_le).toSchemeTowerOver.map 0 = exists_extended_bound_model.proj Z := rfl

theorem single_tower_proj_one :
    (smooth_center_tower p I m E Z eval2_smul_of_is_homogeneous h_loc_23664 h_loc_11950 height_ratio_le).proj 1 = exists_extended_bound_model.proj Z := rfl

theorem single_tower_center_zero :
    (smooth_center_tower p I m E Z eval2_smul_of_is_homogeneous h_loc_23664 h_loc_11950 height_ratio_le).toSchemeTowerOver.center 0 = Z := rfl

theorem single_tower_ideal_one :
    (smooth_center_tower p I m E Z eval2_smul_of_is_homogeneous h_loc_23664 h_loc_11950 height_ratio_le).ideal 1 =
      semilinear_degree_transfer (I.comap (exists_extended_bound_model.proj Z)) (Z.comap (exists_extended_bound_model.proj Z)) m := rfl

theorem single_tower_boundary_one :
    (smooth_center_tower p I m E Z eval2_smul_of_is_homogeneous h_loc_23664 h_loc_11950 height_ratio_le).boundary 1 =
      E.map (transform_ideal_sheaf (exists_extended_bound_model.proj Z) Z) ++ [pullback_ideal_sheaf (exists_extended_bound_model.proj Z) Z] := rfl

end IdealSheafTowerWithProjections

end SchemeGeometry_7
