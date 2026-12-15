import Mathlib

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

abbrev affine_space (k : Type u) [Field k] (n : Type u) : Scheme.{u} :=
  AlgebraicGeometry.AffineSpace n (Spec (CommRingCat.of k))

abbrev structure_morphism_2 (k : Type u) [Field k] (n : Type u) :
    affine_space k n ⟶ Spec (CommRingCat.of k) :=
  affine_space k n ↘ Spec (CommRingCat.of k)

def affine_coordinate_section {k : Type u} [Field k] {Y : Scheme.{u}} {n : Type u}
    (f : Y ⟶ affine_space k n) (i : n) : Γ(Y, ⊤) :=
  f.appTop (AffineSpace.coord (Spec (CommRingCat.of k)) i)

@[simp]
theorem coordinate_eq_app_top {k : Type u} [Field k] {Y : Scheme.{u}} {n : Type u}
    (f : Y ⟶ affine_space k n) (i : n) :
    affine_coordinate_section f i = f.appTop (AffineSpace.coord (Spec (CommRingCat.of k)) i) := rfl

def left_affine_coordinates {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ affine_space k (ULift.{u} (Fin n))) :
    ULift.{u} (Fin n ⊕ Fin m) → Γ(Y, ⊤) :=
  fun i => Sum.elim (fun a => affine_coordinate_section f (ULift.up a)) (fun _ => 0) i.down

@[simp]
theorem zero_extension_inl {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ affine_space k (ULift.{u} (Fin n))) (a : Fin n) :
    left_affine_coordinates n m f (ULift.up (Sum.inl a)) = affine_coordinate_section f (ULift.up a) := rfl

@[simp]
theorem zero_extension_inr {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ affine_space k (ULift.{u} (Fin n))) (b : Fin m) :
    left_affine_coordinates n m f (ULift.up (Sum.inr b)) = 0 := rfl

def right_affine_coordinates {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ affine_space k (ULift.{u} (Fin m))) :
    ULift.{u} (Fin n ⊕ Fin m) → Γ(Y, ⊤) :=
  fun i => Sum.elim (fun _ => 0) (fun b => affine_coordinate_section f (ULift.up b)) i.down

@[simp]
theorem sum_coordinate_inl {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ affine_space k (ULift.{u} (Fin m))) (a : Fin n) :
    right_affine_coordinates n m f (ULift.up (Sum.inl a)) = 0 := rfl

@[simp]
theorem sum_coordinate_inr {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ affine_space k (ULift.{u} (Fin m))) (b : Fin m) :
    right_affine_coordinates n m f (ULift.up (Sum.inr b)) = affine_coordinate_section f (ULift.up b) := rfl

end SchemeGeometry_7
