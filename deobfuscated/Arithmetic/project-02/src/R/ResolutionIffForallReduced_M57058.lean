import Mathlib
import R.StableUnderBaseChangedEndomorphism_M27649
import R.ResolutionOfSchemeCondition_M78189

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

def admissible_blowup_sequence (k : Type u) [Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    (s : BlowupSequence_1 X) : Prop :=
  AlgebraicGeometry.Smooth (s.terminal_tower_map ≫ f) ∧
  AlgebraicGeometry.IsProper s.terminal_tower_map ∧
  CategoryTheory.IsIso
    (AlgebraicGeometry.morphismRestrict s.terminal_tower_map f.smoothLocus) ∧
  Dense (s.terminal_tower_map.base ⁻¹' (f.smoothLocus : Set X)) ∧
  s.blowup_over_subset ((nonsmooth_locus f : TopologicalSpace.Closeds X) : Set X) ∧
  ideal_sheaf_condition_2 (preimage_ideal_sheaf s.terminal_tower_map (nonsmooth_locus f))

theorem resolution_iff_forall_reduced (R : scheme_family.{u}) :
    scheme_ring_condition_2 R ↔
      ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
        (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
        [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
        admissible_blowup_sequence k X f (R k X f) :=
  Iff.rfl

end SchemeGeometry_7

end
