import Mathlib
import R.OpenLePreimageTop_M26590
import R.LeIdealTransform_M25312
import R.ExistsMulMemOfMapMem_M69130
import R.IterateIdealSheafAffine_M74765

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeGeometry_7

private theorem ring_iso_bijective {A B : CommRingCat.{u}} (i : A ≅ B) :
    Function.Bijective i.hom.hom :=
  ConcreteCategory.bijective_of_isIso i.hom

private theorem map_eq_comap_of_inverse_1 {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (ψ : B →+* A) (h1 : ∀ a, ψ (φ a) = a) (h2 : ∀ b, φ (ψ b) = b) (J : Ideal A) :
    Ideal.map φ J = Ideal.comap ψ J := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_comap, h1]
    exact ha
  · intro x hx
    rw [Ideal.mem_comap] at hx
    have hmem := Ideal.mem_map_of_mem φ hx
    rwa [h2 x] at hmem

private theorem comap_ideal_on_image {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y)
    [IsOpenImmersion f] (V : X.affineOpens) (hU : IsAffineOpen (f ''ᵁ (V : X.Opens)))
    (e : (V : X.Opens) ≤ f ⁻¹ᵁ (f ''ᵁ (V : X.Opens))) :
    (I.comap f).ideal V =
      (I.ideal ⟨f ''ᵁ (V : X.Opens), hU⟩).map
        (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I f V]
  have happ : f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e = (f.appIso (V : X.Opens)).hom :=
    (Scheme.Hom.appIso_hom' f (V : X.Opens)).symm
  rw [happ]
  have h1 : ∀ a, (f.appIso (V : X.Opens)).inv.hom ((f.appIso (V : X.Opens)).hom.hom a) = a :=
    fun a => CommRingCat.inv_hom_apply (f.appIso (V : X.Opens)) a
  have h2 : ∀ b, (f.appIso (V : X.Opens)).hom.hom ((f.appIso (V : X.Opens)).inv.hom b) = b :=
    fun b => CommRingCat.hom_inv_apply (f.appIso (V : X.Opens)) b
  exact (map_eq_comap_of_inverse_1 _ _ h1 h2 _).symm

private theorem app_le_image_bijective {Z W : Scheme.{u}} (f : W ⟶ Z) [IsOpenImmersion f]
    (V : W.Opens) (e : V ≤ f ⁻¹ᵁ (f ''ᵁ V)) :
    Function.Bijective (f.appLE (f ''ᵁ V) V e).hom := by
  have h : f.appLE (f ''ᵁ V) V e = (f.appIso V).hom := (Scheme.Hom.appIso_hom' f V).symm
  rw [h]
  exact ring_iso_bijective (f.appIso V)

private theorem app_le_base_sections (K : Type u) [CommRing K] {Z W : Scheme.{u}}
    (q : Z ⟶ Spec (CommRingCat.of K)) (f : W ⟶ Z) (U : Z.Opens) (V : W.Opens)
    (e : V ≤ f ⁻¹ᵁ U) (a : K) :
    (f.appLE U V e).hom (base_to_sections_map_1 K q U a) = base_to_sections_map_1 K (f ≫ q) V a := by
  have key : (f.appLE U V e).hom.comp (base_to_sections_map_1 K q U)
      = base_to_sections_map_1 K (f ≫ q) V := by
    rw [sections_map_eq, sections_map_eq, ← CommRingCat.hom_comp, Category.assoc,
      Scheme.Hom.appLE_comp_appLE]
  exact DFunLike.congr_fun key a

private theorem finite_presentation_of_scalar_compat (K : Type u) [CommRing K]
    {S S' : Type u} [CommRing S] [CommRing S'] [Algebra K S] [Algebra K S']
    (φ : S →+* S') (hφ : Function.Bijective φ)
    (hcomp : ∀ a : K, φ (algebraMap K S a) = algebraMap K S' a)
    [Module.FinitePresentation S Ω[S⁄K]]
    {P : Ideal S} (hP : P.FG) (r : ℕ) (J : Ideal S) :
    Ideal.map φ (iterate_ideal_transform K P r J) =
      iterate_ideal_transform K (Ideal.map φ P) r (Ideal.map φ J) := by
  let _ : Algebra S S' := φ.toAlgebra
  have : IsScalarTower K S S' := IsScalarTower.of_algebraMap_eq fun a => (hcomp a).symm
  have : IsLocalization.Away (1 : S) S' :=
    IsLocalization.away_of_isUnit_of_bijective (hr := isUnit_one) (H := hφ)
  exact iterate_transform_map K (1 : S) hP r J

private theorem iterate_transform_affine_pullback (K : Type u) [CommRing K] [IsNoetherianRing K]
    {Z W : Scheme.{u}} (q : Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    (f : W ⟶ Z) [LocallyOfFiniteType (f ≫ q)]
    (U : Z.affineOpens) (V : W.affineOpens) (e : (V : W.Opens) ≤ f ⁻¹ᵁ (U : Z.Opens))
    (hbij : Function.Bijective (f.appLE (U : Z.Opens) (V : W.Opens) e).hom)
    (P A : Ideal Γ(Z, (U : Z.Opens))) (r : ℕ) :
    Ideal.map (f.appLE (U : Z.Opens) (V : W.Opens) e).hom
        (@iterate_ideal_transform K _ _ _ (sections_algebra K q (U : Z.Opens)) P r A) =
      @iterate_ideal_transform K _ _ _ (sections_algebra K (f ≫ q) (V : W.Opens))
        (Ideal.map (f.appLE (U : Z.Opens) (V : W.Opens) e).hom P) r
        (Ideal.map (f.appLE (U : Z.Opens) (V : W.Opens) e).hom A) := by
  have hfp := @affine_sections_module_property K _ _ Z q _ U
    (sections_algebra K q (U : Z.Opens)) (algebra_map_sections_eq K q (U : Z.Opens))
  have hno := @is_noetherian_of_affine_sections K _ _ Z q _ U
    (sections_algebra K q (U : Z.Opens)) (algebra_map_sections_eq K q (U : Z.Opens))
  have hP : P.FG := IsNoetherian.noetherian P
  have hcomp : ∀ a : K, (f.appLE (U : Z.Opens) (V : W.Opens) e).hom
      (@algebraMap K Γ(Z, (U : Z.Opens)) _ _ (sections_algebra K q (U : Z.Opens)) a) =
      @algebraMap K Γ(W, (V : W.Opens)) _ _ (sections_algebra K (f ≫ q) (V : W.Opens)) a := by
    intro a
    rw [algebra_map_sections_eq, algebra_map_sections_eq]
    exact app_le_base_sections K q f (U : Z.Opens) (V : W.Opens) e a
  exact @finite_presentation_of_scalar_compat K _ Γ(Z, (U : Z.Opens)) Γ(W, (V : W.Opens)) _ _
    (sections_algebra K q (U : Z.Opens)) (sections_algebra K (f ≫ q) (V : W.Opens))
    (f.appLE (U : Z.Opens) (V : W.Opens) e).hom hbij hcomp hfp P hP r A

variable (k : Type u) [CommRing k] [IsNoetherianRing k] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
  (g : Y ⟶ X) [IsOpenImmersion g] [LocallyOfFiniteType (g ≫ p)]

theorem iterate_ideal_sheaf_comap
    (P A : X.IdealSheafData) (r : ℕ) (V : Y.affineOpens) :
    ((iterate_ideal_sheaf k p P r A).comap g).ideal V =
      (iterate_ideal_sheaf k (g ≫ p) (P.comap g) r (A.comap g)).ideal V := by
  have hU : IsAffineOpen (g ''ᵁ (V : Y.Opens)) := V.2.image_of_isOpenImmersion g
  have e : (V : Y.Opens) ≤ g ⁻¹ᵁ (g ''ᵁ (V : Y.Opens)) := by
    intro x hx
    exact ⟨x, hx, rfl⟩
  have hbij : Function.Bijective
      (g.appLE (g ''ᵁ (V : Y.Opens)) (V : Y.Opens) e).hom :=
    app_le_image_bijective g (V : Y.Opens) e
  rw [comap_ideal_on_image _ g V hU e, iterate_ideal_sheaf_affine,
    iterate_ideal_sheaf_affine, comap_ideal_on_image P g V hU e,
    comap_ideal_on_image A g V hU e]
  exact iterate_transform_affine_pullback k p g ⟨g ''ᵁ (V : Y.Opens), hU⟩ V e hbij _ _ r

theorem iterate_ideal_comap
    (P A : X.IdealSheafData) (r : ℕ) :
    (iterate_ideal_sheaf k p P r A).comap g =
      iterate_ideal_sheaf k (g ≫ p) (P.comap g) r (A.comap g) :=
  Scheme.IdealSheafData.ext
    (funext fun V => iterate_ideal_sheaf_comap k p g P A r V)

end SchemeGeometry_7
