import Mathlib
import R.CoordinateEqAppTop_M08729
import R.EtaleCoordinateChart_M97060

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

def relative_dimension_condition {X Y : Scheme.{u}} {k : Type u} [Field k]
    (s : Y ⟶ Spec (CommRingCat.of k)) (t : X ⟶ Y) (c : ℕ) : Prop :=
  ∀ x : X, ∃ (U : Y.Opens) (_ : t.base x ∈ U)
    (q : U.toScheme ⟶ affine_space k (ULift.{u} (Fin c))),
    AlgebraicGeometry.Smooth q ∧
      q ≫ structure_morphism_2 k (ULift.{u} (Fin c)) = U.ι ≫ s ∧
      restrict_ideal_sheaf t.ker U = (coordinate_ideal_sheaf k c Finset.univ).comap q

theorem relative_dimension_iff_local_charts {X Y : Scheme.{u}} {k : Type u} [Field k]
    (s : Y ⟶ Spec (CommRingCat.of k)) (t : X ⟶ Y) (c : ℕ) :
    relative_dimension_condition s t c ↔
      ∀ x : X, ∃ (U : Y.Opens) (_ : t.base x ∈ U)
        (q : U.toScheme ⟶ affine_space k (ULift.{u} (Fin c))),
        AlgebraicGeometry.Smooth q ∧
          q ≫ structure_morphism_2 k (ULift.{u} (Fin c)) = U.ι ≫ s ∧
          restrict_ideal_sheaf t.ker U = (coordinate_ideal_sheaf k c Finset.univ).comap q :=
  Iff.rfl

end SchemeGeometry_7

end
