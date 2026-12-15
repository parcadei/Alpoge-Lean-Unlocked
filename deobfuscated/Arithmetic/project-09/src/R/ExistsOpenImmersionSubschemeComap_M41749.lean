import Mathlib
import R.ExistsAlgebraicallyClosedLift_M27521
import R.EtaleCoordinateChart_M97060
import R.MarkedTransformPullback_M86067
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

namespace dual_number_valuation_condition

private theorem exists_open_immersion_subscheme_comap {V W : Scheme.{u}} (f : V ⟶ W)
    [IsOpenImmersion f] (D : W.IdealSheafData) :
    ∃ g : (D.comap f).subscheme ⟶ D.subscheme,
      IsOpenImmersion g ∧ g ≫ D.subschemeι = (D.comap f).subschemeι ≫ f := by
  have h₁ : IsOpenImmersion (Limits.pullback.snd f D.subschemeι) := inferInstance
  have h₂ : IsOpenImmersion (D.comapIso f).hom := inferInstance
  refine ⟨(D.comapIso f).hom ≫ Limits.pullback.snd f D.subschemeι, inferInstance, ?_⟩
  rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc,
    Scheme.IdealSheafData.comapIso_hom_fst]

theorem open_immersion_of_subscheme_pullback {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f]
    (D : W.IdealSheafData) (g : (D.comap f).subscheme ⟶ D.subscheme)
    (hg : g ≫ D.subschemeι = (D.comap f).subschemeι ≫ f) :
    IsOpenImmersion g := by
  obtain ⟨g', hg', h_arg_813⟩ := exists_open_immersion_subscheme_comap f D
  have : Mono D.subschemeι := inferInstance
  have : g = g' := by
    refine (cancel_mono D.subschemeι).mp ?_
    rw [hg, h_arg_813]
  rw [this]
  exact hg'

theorem ideal_sheaf_condition_open_comap {V W : Scheme.{u}} {k : Type u} [Field k]
    (f : V ⟶ W) [IsOpenImmersion f] (p : W ⟶ Spec (CommRingCat.of k))
    (D : W.IdealSheafData) (hD : ideal_sheaf_over_field_condition p D) :
    ideal_sheaf_over_field_condition (f ≫ p) (D.comap f) := by
  obtain ⟨g, hg, h_arg_6392⟩ := exists_open_immersion_subscheme_comap f D
  refine ⟨hD.1.marked_transform_pullback f, ?_⟩
  have : IsOpenImmersion g := hg
  have : AlgebraicGeometry.Smooth g := inferInstance
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth (D.subschemeι ≫ p) := hD.2
  have hcomp : (D.comap f).subschemeι ≫ f ≫ p = g ≫ D.subschemeι ≫ p := by
    rw [← Category.assoc, ← h_arg_6392, Category.assoc]
  rw [hcomp]
  infer_instance

end dual_number_valuation_condition

end SchemeGeometry_7
