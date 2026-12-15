import Mathlib
import R.ReesConstantLocalization_M20593
import R.LiftUnique_M92452
import R.ReesDegreeOneMem_M25636
import R.MemSupportComapOfMemSupport_M17658
import R.StableUnderBaseChangedEndomorphism_M27649

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace SchemeGeometry_7

universe u

variable {R : Type u} [CommRing R]

def ideal_sheaf_of_ideal (I : Ideal R) : (Spec (CommRingCat.of R)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I)

theorem spec_ideal_global_sections (I : Ideal R) :
    ideal_sheaf_of_ideal I =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I) := rfl

theorem spec_ideal_top_eq_map (I : Ideal R) :
    (ideal_sheaf_of_ideal I).ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩ =
      Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I :=
  Scheme.IdealSheafData.ideal_of_top_sections _

def away_iso_chart_sections (I : Ideal R) (a : ↥I) :
    CommRingCat.of (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)) ≅
      Γ(ideal_scheme I, blowup_chart_morphism I a ''ᵁ ⊤) :=
  (Scheme.ΓSpecIso
      (CommRingCat.of (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)))).symm ≪≫
    ((blowup_chart_morphism I a).appIso ⊤).symm

theorem rees_chart_iso_comp (I : Ideal R) (a : ↥I) :
    (away_iso_chart_sections I a).hom =
      (Scheme.ΓSpecIso
          (CommRingCat.of
            (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)))).inv ≫
        ((blowup_chart_morphism I a).appIso ⊤).inv := rfl

theorem away_iso_chart_sections_apply (I : Ideal R) (a : ↥I)
    (x : HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)) :
    (away_iso_chart_sections I a).hom.hom x =
      ((blowup_chart_morphism I a).appIso ⊤).inv.hom
        ((Scheme.ΓSpecIso
            (CommRingCat.of
              (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)))).inv.hom x) := rfl

private theorem restrict_eq_of_heq {Z : Scheme.{u}} {A : CommRingCat.{u}} (U : Z.Opens) (hU : U = ⊤)
    (φ : A ⟶ Γ(Z, U)) (h : (⊤ : Z.Opens) ≤ U) (ψ : A ⟶ Γ(Z, (⊤ : Z.Opens)))
    (hφ : HEq φ ψ) : φ ≫ Z.presheaf.map (homOfLE h).op = ψ := by
  subst hU
  obtain rfl : φ = ψ := eq_of_heq hφ
  rw [show (homOfLE h : (⊤ : Z.Opens) ⟶ ⊤) = 𝟙 (⊤ : Z.Opens) from rfl]
  simp

private theorem app_le_top_eq_app_top_2 {Z S : Scheme.{u}} (f : Z ⟶ S)
    (h : (⊤ : Z.Opens) ≤ f ⁻¹ᵁ (⊤ : S.Opens)) : f.appLE ⊤ ⊤ h = f.appTop :=
  restrict_eq_of_heq (f ⁻¹ᵁ (⊤ : S.Opens)) (le_antisymm le_top h) (f.app ⊤) h f.appTop HEq.rfl

private theorem app_le_comp_app_iso {Z X S : Scheme.{u}} (g : Z ⟶ X)
    [IsOpenImmersion g] (p : X ⟶ S)
    (e : (g ''ᵁ (⊤ : Z.Opens)) ≤ p ⁻¹ᵁ (⊤ : S.Opens)) :
    p.appLE ⊤ (g ''ᵁ ⊤) e ≫ (g.appIso ⊤).hom = (g ≫ p).appTop := by
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
  exact app_le_top_eq_app_top_2 (g ≫ p) _

theorem blowup_chart_map_comp_sections_iso (I : Ideal R) (a : ↥I) :
    CommRingCat.ofHom (blowup_chart_map I a) ≫ (away_iso_chart_sections I a).hom =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (SchemeBlowup.ideal_scheme_morphism I).appLE ⊤ (blowup_chart_morphism I a ''ᵁ ⊤)
          (le_top.trans_eq (Scheme.Hom.preimage_top (SchemeBlowup.ideal_scheme_morphism I)).symm) := by
  rw [rees_chart_iso_comp, ← Category.assoc, Iso.comp_inv_eq, Category.assoc,
    app_le_comp_app_iso, rees_chart_localization, blowup_chart_algebra_map]
  exact Scheme.ΓSpecIso_inv_naturality _

theorem blowup_chart_ideal_principal (I : Ideal R) (a : ↥I)
    (hW : IsAffineOpen (blowup_chart_morphism I a ''ᵁ ⊤)) :
    ((ideal_sheaf_of_ideal I).comap (SchemeBlowup.ideal_scheme_morphism I)).ideal ⟨_, hW⟩ =
      Ideal.span {(away_iso_chart_sections I a).hom.hom (blowup_chart_map I a (a : R))} := by
  have hcomp := congrArg CommRingCat.Hom.hom (blowup_chart_map_comp_sections_iso I a)
  rw [CommRingCat.hom_comp, CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hcomp
  have key : Ideal.map ((SchemeBlowup.ideal_scheme_morphism I).appLE ⊤ (blowup_chart_morphism I a ''ᵁ ⊤)
        (le_top.trans_eq (Scheme.Hom.preimage_top (SchemeBlowup.ideal_scheme_morphism I)).symm)).hom
        (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I)
      = Ideal.span {(away_iso_chart_sections I a).hom.hom (blowup_chart_map I a (a : R))} := by
    rw [Ideal.map_map, ← hcomp, ← Ideal.map_map, map_ideal_eq_span_chart_generator, Ideal.map_span,
      Set.image_singleton]
  rw [Scheme.IdealSheafData.comap_ideal_affine (ideal_sheaf_of_ideal I) (SchemeBlowup.ideal_scheme_morphism I)
      ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩ ⟨_, hW⟩
      (le_top.trans_eq (Scheme.Hom.preimage_top (SchemeBlowup.ideal_scheme_morphism I)).symm)]
  rw [spec_ideal_top_eq_map]
  exact key

theorem blowup_comap_ideal_condition (I : Ideal R) :
    ideal_sheaf_condition_3 ((ideal_sheaf_of_ideal I).comap (SchemeBlowup.ideal_scheme_morphism I)) := by
  intro x
  obtain ⟨a, hx⟩ : ∃ a : ↥I, x ∈ Set.range (blowup_chart_morphism I a).base :=
    ⟨(blowup_affine_open_cover I).idx x, (blowup_affine_open_cover I).covers x⟩
  have hW := (isAffineOpen_top (Spec (CommRingCat.of
      (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a))))).image_of_isOpenImmersion
      (blowup_chart_morphism I a)
  refine ⟨⟨_, hW⟩, (away_iso_chart_sections I a).hom.hom (blowup_chart_map I a (a : R)), ?_, ?_,
    blowup_chart_ideal_principal I a hW⟩
  · obtain ⟨y, hy⟩ := hx
    exact ⟨y, trivial, hy⟩
  · exact iso_preserves_non_zero_divisors (away_iso_chart_sections I a) (blowup_chart_generator_regular I a)

end SchemeGeometry_7
