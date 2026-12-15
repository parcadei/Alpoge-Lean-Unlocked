import Mathlib
import R.EtaleCoordinateChart_M97060

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

def relative_morphism_condition {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (c : ℕ) : Prop :=
  ∀ x : X, ∃ (U : X'.Opens) (_ : τ.base x ∈ U) (m : ℕ) (ch : EtaleCoordinateChart p U m)
    (S : Finset (Fin m)), S.card = c ∧ restrict_ideal_sheaf τ.ker U = ch.coordinate_stratum_ideal_1 S

theorem chart_condition_iff_exists_coordinates {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (c : ℕ) :
    relative_morphism_condition p τ c ↔
      ∀ x : X, ∃ (U : X'.Opens) (_ : τ.base x ∈ U) (m : ℕ) (ch : EtaleCoordinateChart p U m)
        (S : Finset (Fin m)), S.card = c ∧ restrict_ideal_sheaf τ.ker U = ch.coordinate_stratum_ideal_1 S :=
  Iff.rfl

end SchemeGeometry_7
