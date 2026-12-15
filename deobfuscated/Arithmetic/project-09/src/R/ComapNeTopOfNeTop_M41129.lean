import Mathlib
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsBoundAfterMatrixMap_M56247
import R.BoundaryPrefixInvariance_M32825
import R.IdealSheafComapLaws_M59391
import R.SmoothPushforward_M01475
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

theorem smooth_identity :
    ∀ (X : Scheme.{u}), AlgebraicGeometry.Smooth (CategoryTheory.CategoryStruct.id X) := by
  intro X
  infer_instance

theorem surjective_identity :
    ∀ (X : Scheme.{u}), AlgebraicGeometry.Surjective (CategoryTheory.CategoryStruct.id X) := by
  intro X
  constructor
  intro x
  exact ⟨x, rfl⟩

theorem comap_comap_1 :
    ∀ (X Y Z : Scheme.{u}) (f : X ⟶ Y) (g : Y ⟶ Z) (I : Z.IdealSheafData),
      (I.comap g).comap f = I.comap (f ≫ g) := by
  intro X Y Z f g I
  simp

theorem smooth_of_pullback :
    ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X) (ψ : S' ⟶ S),
      CategoryTheory.IsPullback σ' ψ φ σ → AlgebraicGeometry.Smooth φ →
        AlgebraicGeometry.Smooth ψ := by
  intro X Y S S' σ σ' φ ψ hpb hφ
  have : AlgebraicGeometry.Smooth φ := hφ
  exact MorphismProperty.of_isPullback hpb hφ

theorem comap_ne_top_of_surjective :
    ∀ (X Y : Scheme.{u}) (h : Y ⟶ X) [AlgebraicGeometry.Surjective h] (Z : X.IdealSheafData),
      Z ≠ ⊤ → Z.comap h ≠ ⊤ := by
  intro X Y h hsurj Z int_109
  have eva_108 : (↑Z.support : Set ↥X).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro he
    exact int_109 ((Scheme.IdealSheafData.eq_top_iff_support_empty Z).mpr he)
  obtain ⟨x, hx⟩ := eva_108
  obtain ⟨y, hy⟩ := hsurj.1 x
  subst hy
  refine (Scheme.IdealSheafData.support_nonempty_iff_ne_top _).mp ⟨y, ?_⟩
  simpa [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] using hx

theorem flat_base_field_fiber :
    ∀ (T : SchemeOverField.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Flat (base_field_fiber T K f) := by
  intro T K _ f
  have exists_chain_preimage : AlgebraicGeometry.Flat (spec_map_of_field_hom T.base K f) := flat_spec_map_field_hom ..
  exact MorphismProperty.of_isPullback
    ((CategoryTheory.IsPullback.of_hasPullback T.structure_morphism_to_spec (spec_map_of_field_hom T.base K f)).flip)
    exists_chain_preimage

theorem surjective_base_field_fiber :
    ∀ (T : SchemeOverField.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Surjective (base_field_fiber T K f) := by
  intro T K _ f
  have hsurj : AlgebraicGeometry.Surjective (spec_map_of_field_hom T.base K f) :=
    spec_field_map_surjective ..
  exact pullback_fst_surjective T.structure_morphism_to_spec
    (CategoryTheory.Limits.pullback.snd T.structure_morphism_to_spec (spec_map_of_field_hom T.base K f))
    (spec_map_of_field_hom T.base K f) (base_field_fiber T K f)
    (CategoryTheory.IsPullback.of_hasPullback T.structure_morphism_to_spec (spec_map_of_field_hom T.base K f)).flip

theorem comap_ne_top_of_ne_top :
    ∀ (T : SchemeOverField.{u}) (K : Type u) [Field K] (f : T.base →+* K)
      (I : T.scheme.IdealSheafData), I ≠ ⊤ → I.comap (base_field_fiber T K f) ≠ ⊤ := by
  intro T K _ f I hI
  have : AlgebraicGeometry.Surjective (base_field_fiber T K f) :=
    surjective_base_field_fiber T K f
  exact comap_ne_top_of_surjective _ _ (base_field_fiber T K f) I hI

end SchemeGeometry_7
