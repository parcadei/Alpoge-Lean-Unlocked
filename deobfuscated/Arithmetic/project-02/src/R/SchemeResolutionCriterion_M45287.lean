import Mathlib
import R.IsNoetherianOfAffineSections_M62918
import R.ComponentEqOfCommonPoint_M65300

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

def boundary_pullback_condition : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)),
    AlgebraicGeometry.Smooth p →
    ∀ C₁ ∈ irreducibleComponents ↥X, ∀ C₂ ∈ irreducibleComponents ↥X,
      C₁ ≠ C₂ → Disjoint C₁ C₂

theorem scheme_resolution_criterion_1 : boundary_pullback_condition.{u} := by
  intro k _ X p hp C₁ h₁ C₂ h₂ eva_108
  have : AlgebraicGeometry.Smooth p := hp
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact eva_108
    (component_eq_of_common_point X
      (fun y => stalk_is_domain_of_smooth p y) h₁ h₂ hx₁ hx₂)

end SchemeGeometry_7
