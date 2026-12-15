import Mathlib
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

def resolution_condition_1 (R : scheme_family.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) (f' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.LocallyOfFiniteType f'] [AlgebraicGeometry.QuasiCompact f']
    [AlgebraicGeometry.IsReduced X']
    (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ],
    φ ≫ f = f' → compatible_blowup_sequences φ (R k X' f') (R k X f)

def scheme_resolution_property_1 : Prop :=
  ∃ R : scheme_family.{u},
    scheme_ring_condition_2 R ∧ resolution_condition_1 R ∧ resolution_condition_3 R

theorem resolution_of_scheme_condition
    {R : scheme_family.{u}} (h : resolution_condition_1 R) :
    scheme_rule_condition R := by
  intro k _ _ X X' f f' _ _ _ _ _ _ φ r _ hφ
  have : AlgebraicGeometry.Smooth φ := SmoothOfRelativeDimension.smooth r φ
  exact h k X X' f f' φ hφ

theorem scheme_condition_of_stronger_condition
    (h : scheme_resolution_property_1.{u}) :
    scheme_resolution_condition.{u} := by
  obtain ⟨R, hres, eval2_smul_of_is_homogeneous, h_loc_7392⟩ := h
  exact ⟨R, hres, resolution_of_scheme_condition eval2_smul_of_is_homogeneous, h_loc_7392⟩

end SchemeGeometry_7

end
