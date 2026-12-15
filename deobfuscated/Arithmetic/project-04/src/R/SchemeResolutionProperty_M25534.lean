import Mathlib
import R.IdealSheafPullbackEqComap_M66304
import R.EtaleCoordinateChart_M97060
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

def scheme_resolution_property_3 : Prop :=
  ∀ (X X₁ S : Scheme.{u}) [AlgebraicGeometry.IsLocallyNoetherian X]
    (j : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X)
    (Z : X.IdealSheafData), ideal_morphism_condition π Z →
    (∀ T ∈ irreducibleComponents (↥S), ¬ (j.base '' T) ⊆ (Z.support : Set ↥X)) →
    ∃ ψ : (transform_ideal_sheaf π Z j.ker).subscheme ⟶ S,
      ψ ≫ j = (transform_ideal_sheaf π Z j.ker).subschemeι ≫ π ∧
        ideal_morphism_condition ψ (Z.comap j)

def blowup_compatibility : Prop :=
  ∀ (X X' : Scheme.{u}) [AlgebraicGeometry.IsLocallyNoetherian X] (π : X' ⟶ X)
    (Z : X.IdealSheafData), ideal_morphism_condition π Z → AlgebraicGeometry.IsProper π

def ideal_transform_property : Prop :=
  ∀ (X X' : Scheme.{u}) (π : X' ⟶ X) (Z : X.IdealSheafData),
    ideal_morphism_condition π Z →
      CategoryTheory.IsIso (AlgebraicGeometry.morphismRestrict π Z.support.compl)

theorem scheme_resolution_property_3.apply (h : scheme_resolution_property_3.{u})
    (X X₁ S : Scheme.{u}) [AlgebraicGeometry.IsLocallyNoetherian X]
    (j : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (hπ : ideal_morphism_condition π Z)
    (hS : ∀ T ∈ irreducibleComponents (↥S), ¬ (j.base '' T) ⊆ (Z.support : Set ↥X)) :
    ∃ ψ : (transform_ideal_sheaf π Z j.ker).subscheme ⟶ S,
      ψ ≫ j = (transform_ideal_sheaf π Z j.ker).subschemeι ≫ π ∧
        ideal_morphism_condition ψ (Z.comap j) :=
  h X X₁ S j π Z hπ hS

def scheme_specialization_condition : Prop :=
  ∀ (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (E : List W.IdealSheafData) (Z : W.IdealSheafData),
    ideal_sheaves_over_field p E → boundary_resolution_condition p Z E →
    ∀ U : (Z.subscheme).Opens, IsClosed (U : Set ↥(Z.subscheme)) →
    (∀ D ∈ E, ∀ T ∈ irreducibleComponents (↥(U.toScheme)),
        ¬ ((U.ι ≫ Z.subschemeι).base '' T) ⊆ (D.support : Set ↥W)) →
    ideal_sheaf_condition_2 ((E.prod.comap (U.ι ≫ Z.subschemeι)).radical)

end SchemeGeometry_7
