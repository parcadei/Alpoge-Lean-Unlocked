import Mathlib
import R.OpenLePreimageTop_M26590
import R.LeIdealTransform_M25312
import R.ExistsMulMemOfMapMem_M69130

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeGeometry_7

private theorem ideal_transform_basic_open (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) :
    ∀ (U : X.affineOpens) (f : Γ(X, U.1)),
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
          (@ideal_transform k _ _ _ (sections_algebra k p U.1) (P.ideal U) (I.ideal U)) =
        @ideal_transform k _ _ _ (sections_algebra k p (X.affineBasicOpen f).1)
          (P.ideal (X.affineBasicOpen f)) (I.ideal (X.affineBasicOpen f)) := by
  intro U f
  have h_loc_14748 : IsAffineOpen U.1 := U.2
  let derivation_relation_of_algebraicity : Algebra k Γ(X, U.1) := sections_algebra k p U.1
  let h_loc_25023 : Algebra k Γ(X, X.basicOpen f) := sections_algebra k p (X.basicOpen f)
  let h_loc_14530 : Algebra Γ(X, U.1) Γ(X, X.basicOpen f) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom.toAlgebra
  have tower_1 : IsScalarTower k Γ(X, U.1) Γ(X, X.basicOpen f) :=
    basic_open_algebra_map_compatible k p U.1 f rfl rfl rfl
  have loc : IsLocalization.Away f Γ(X, X.basicOpen f) := h_loc_14748.isLocalization_basicOpen f
  have sum_range_mul_projector : Module.FinitePresentation Γ(X, U.1) (KaehlerDifferential k Γ(X, U.1)) :=
    affine_sections_module_property k p U rfl
  have algebra_tower_comparison : IsNoetherianRing Γ(X, U.1) := is_noetherian_of_affine_sections k p U rfl
  have hP : (P.ideal U).FG := IsNoetherian.noetherian _
  have key := map_transform_eq_localized (S' := Γ(X, X.basicOpen f)) k f hP (I.ideal U)
  rw [← P.map_ideal_basicOpen U f, ← I.map_ideal_basicOpen U f]
  exact key

noncomputable def relative_ideal_transform (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) : X.IdealSheafData where
  ideal U := @ideal_transform k _ _ _ (sections_algebra k p U.1) (P.ideal U) (I.ideal U)
  map_ideal_basicOpen := ideal_transform_basic_open k p P I

@[simp] theorem ideal_transform_sections (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) (U : X.affineOpens) :
    (relative_ideal_transform k p P I).ideal U =
      @ideal_transform k _ _ _ (sections_algebra k p U.1) (P.ideal U) (I.ideal U) :=
  rfl

theorem le_ideal_sheaf_transform_1 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (P I : X.IdealSheafData) :
    I ≤ relative_ideal_transform k p P I := by
  intro U
  exact @le_ideal_transform k _ _ _ (sections_algebra k p U.1) (P.ideal U) (I.ideal U)

theorem monotone_ideal_sheaf_transform (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (P : X.IdealSheafData) :
    Monotone (relative_ideal_transform k p P) := by
  intro I J h U
  exact @ideal_transform_mono k _ _ _ (sections_algebra k p U.1) (P.ideal U)
    (I.ideal U) (J.ideal U) (h U)

theorem transform_le_relative_differential (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) :
    relative_ideal_transform k p P I ≤ relative_differential_ideal k p I := by
  intro U
  exact @log_transform_le_relative_transform k _ _ _ (sections_algebra k p U.1) (P.ideal U) (I.ideal U)

noncomputable def iterate_ideal_sheaf (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) : ℕ → X.IdealSheafData → X.IdealSheafData
  | 0, I => I
  | (r + 1), I => relative_ideal_transform k p P (iterate_ideal_sheaf k p P r I)

@[simp] theorem iterate_ideal_sheaf_zero (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) : iterate_ideal_sheaf k p P 0 I = I :=
  rfl

theorem iterate_ideal_sheaf_succ (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) (I : X.IdealSheafData) :
    iterate_ideal_sheaf k p P (r + 1) I =
      relative_ideal_transform k p P (iterate_ideal_sheaf k p P r I) :=
  rfl

theorem iterate_ideal_sheaf_one_1 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) :
    iterate_ideal_sheaf k p P 1 I = relative_ideal_transform k p P I :=
  rfl

theorem iterate_ideal_sheaf_add_1 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r s : ℕ) (I : X.IdealSheafData) :
    iterate_ideal_sheaf k p P (r + s) I =
      iterate_ideal_sheaf k p P r (iterate_ideal_sheaf k p P s I) := by
  induction r with
  | zero =>
      rw [Nat.zero_add, iterate_ideal_sheaf_zero]
  | succ r ih =>
      have hrs : r + 1 + s = (r + s) + 1 := by omega
      rw [hrs, iterate_ideal_sheaf_succ, iterate_ideal_sheaf_succ, ih]

@[simp] theorem iterate_ideal_sheaf_affine (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) (I : X.IdealSheafData) (U : X.affineOpens) :
    (iterate_ideal_sheaf k p P r I).ideal U =
      @iterate_ideal_transform k _ _ _ (sections_algebra k p U.1) (P.ideal U) r (I.ideal U) := by
  induction r with
  | zero =>
      rw [iterate_ideal_sheaf_zero,
        @iterate_transform_zero k _ _ _ (sections_algebra k p U.1) (P.ideal U) (I.ideal U)]
  | succ r ih =>
      rw [iterate_ideal_sheaf_succ, ideal_transform_sections, ih,
        @iterate_ideal_transform_succ k _ _ _ (sections_algebra k p U.1) (P.ideal U) r (I.ideal U)]

theorem le_iterate_ideal_sheaf (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) (I : X.IdealSheafData) :
    I ≤ iterate_ideal_sheaf k p P r I := by
  induction r with
  | zero => exact le_of_eq (iterate_ideal_sheaf_zero k p P I).symm
  | succ r ih =>
      rw [iterate_ideal_sheaf_succ]
      exact le_trans ih (le_ideal_sheaf_transform_1 k p P (iterate_ideal_sheaf k p P r I))

theorem monotone_iterate_ideal_sheaf (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) :
    Monotone (iterate_ideal_sheaf k p P r) := by
  induction r with
  | zero =>
      intro I J h
      rw [iterate_ideal_sheaf_zero, iterate_ideal_sheaf_zero]
      exact h
  | succ r ih =>
      intro I J h
      rw [iterate_ideal_sheaf_succ, iterate_ideal_sheaf_succ]
      exact monotone_ideal_sheaf_transform k p P (ih h)

theorem iterate_ideal_sheaf_mono (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) {r r' : ℕ} (h : r ≤ r') (I : X.IdealSheafData) :
    iterate_ideal_sheaf k p P r I ≤ iterate_ideal_sheaf k p P r' I := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [iterate_ideal_sheaf_add_1 k p P r s I]
  exact monotone_iterate_ideal_sheaf k p P r (le_iterate_ideal_sheaf k p P s I)

theorem relative_iterate_le_absolute_iterate (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) (I : X.IdealSheafData) :
    iterate_ideal_sheaf k p P r I ≤ iterate_ideal_sheaf_1 k p r I := by
  induction r with
  | zero =>
      exact le_of_eq
        ((iterate_ideal_sheaf_zero k p P I).trans (iterate_absolute_ideal_sheaf_zero k p I).symm)
  | succ r ih =>
      rw [iterate_ideal_sheaf_succ, iterate_differential_ideal_succ]
      exact le_trans
        (transform_le_relative_differential k p P (iterate_ideal_sheaf k p P r I))
        (relative_differential_ideal_monotone k p ih)

end SchemeGeometry_7
