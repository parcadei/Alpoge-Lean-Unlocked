import Mathlib
import R.PlacesOverSamePlace_M49179
import R.KernelFlatBaseChange_M04974

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SchemeGeometry_7

private theorem map_ideal_eq_ker {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : X ⟶ Y) :
    I.map f = (I.subschemeι ≫ f).ker := rfl

private theorem comap_eq_pullback_kernel {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y) :
    I.comap f = (pullback.fst f I.subschemeι).ker := rfl

theorem ideal_image_flat_base_change {W X X' W' : Scheme.{u}} {f : W ⟶ X} {g : X' ⟶ X}
    {g' : W' ⟶ W} {f' : W' ⟶ X'} (H : IsPullback g' f' f g)
    [QuasiCompact f] [AlgebraicGeometry.Flat g] (I : W.IdealSheafData) :
    (I.map f).comap g = (I.comap g').map f' := by
  have hqc : QuasiCompact (I.subschemeι ≫ f) := inferInstance
  have S : IsPullback (pullback.snd g' I.subschemeι) (pullback.fst g' I.subschemeι ≫ f')
      (I.subschemeι ≫ f) g := (IsPullback.of_hasPullback g' I.subschemeι).flip.paste_vert H
  have h_loc_7671 : QuasiCompact (pullback.fst g' I.subschemeι ≫ f') := quasi_compact_of_pullback S
  have h1 := kernel_flat_base_change S
  rw [map_ideal_eq_ker, ← h1, Scheme.Hom.ker_comp, comap_eq_pullback_kernel]

theorem comap_map_of_flat_square {W X X' W' : Scheme.{u}} {f : W ⟶ X} {g : X' ⟶ X}
    {g' : W' ⟶ W} {f' : W' ⟶ X'} (H : IsPullback f' g' g f)
    [QuasiCompact f] [AlgebraicGeometry.Flat g] (I : W.IdealSheafData) :
    (I.map f).comap g = (I.comap g').map f' :=
  ideal_image_flat_base_change H.flip I

theorem comap_map_of_flat_pullback {W X X' : Scheme.{u}} (f : W ⟶ X) (g : X' ⟶ X)
    [QuasiCompact f] [AlgebraicGeometry.Flat g] (I : W.IdealSheafData) :
    (I.map f).comap g = (I.comap (pullback.fst f g)).map (pullback.snd f g) :=
  ideal_image_flat_base_change (IsPullback.of_hasPullback f g) I

theorem comap_map_of_descent_1 {W X Q : Scheme.{u}} (γ : W ⟶ X)
    [QuasiCompact γ] [AlgebraicGeometry.Flat γ] {p q : Q ⟶ W} (H : IsPullback p q γ γ)
    (I : W.IdealSheafData) (hI : I.comap p = I.comap q) :
    (I.map γ).comap γ = I := by
  have key := ideal_image_flat_base_change H I
  rw [hI] at key
  rw [key]
  obtain ⟨s, hsq⟩ : ∃ s : W ⟶ Q, s ≫ q = 𝟙 W :=
    ⟨H.lift (𝟙 W) (𝟙 W) rfl, H.lift_snd _ _ _⟩
  refine le_antisymm ?_ (Scheme.IdealSheafData.le_map_comap I q)
  have h1 := Scheme.IdealSheafData.comap_map_le (I.comap q) q
  have h2 : (((I.comap q).map q).comap q).comap s ≤ ((I.comap q).comap s) :=
    Scheme.IdealSheafData.comap_mono s h1
  rwa [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hsq,
    Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id] at h2

theorem comap_map_of_descent {W X : Scheme.{u}} (γ : W ⟶ X)
    [QuasiCompact γ] [AlgebraicGeometry.Flat γ] (I : W.IdealSheafData)
    (hI : I.comap (pullback.fst γ γ) = I.comap (pullback.snd γ γ)) :
    (I.map γ).comap γ = I :=
  comap_map_of_descent_1 γ (IsPullback.of_hasPullback γ γ) I hI

theorem eq_map_of_comap_eq_faithfully_flat {W X : Scheme.{u}} (γ : W ⟶ X)
    [QuasiCompact γ] [AlgebraicGeometry.Flat γ] [AlgebraicGeometry.Surjective γ]
    (Z : X.IdealSheafData) (I : W.IdealSheafData) (hI : Z.comap γ = I) :
    Z = I.map γ := by
  subst hI
  refine FlatSchemeMorphism.places_over_same_place γ _ _ ?_
  refine (comap_map_of_descent γ (Z.comap γ) ?_).symm
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, pullback.condition]

end SchemeGeometry_7
