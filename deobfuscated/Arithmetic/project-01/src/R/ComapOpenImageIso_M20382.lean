import Mathlib
import R.StableUnderBaseChangedEndomorphism_M91027
import R.SupportComapIso_M53566
import R.ExistsAlgebraicallyClosedLift_M67285
import R.MarkedIdealReductionOfTwoLe_M44920
import R.SmoothTowerStages_M86199
import R.CubicSplittingHeightTransfer_M17238
import R.CubicSplittingHeightData_M29989

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry_7

variable {A B C : Scheme.{u}}

theorem comap_open_image_iso (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (J : B.IdealSheafData) :
    ((J.comap γ).comap W.ι).comap (iso_open_image γ W h).inv = J.comap (open_image_of_restriction γ W h).ι := by
  simp [← open_image_iso_inv_comp_1 γ W h]

theorem open_image_preimage_eq (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (S : Set ↥B) :
    (iso_open_image γ W h).inv.base ⁻¹' (W.ι.base ⁻¹' (γ.base ⁻¹' S))
      = (open_image_of_restriction γ W h).ι.base ⁻¹' S := by
  ext x
  simp [← open_image_iso_inv_comp_1 γ W h]

theorem open_image_inclusion_comp (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (f : B ⟶ C) :
    (open_image_of_restriction γ W h).ι ≫ f = (iso_open_image γ W h).inv ≫ W.ι ≫ γ ≫ f :=
  (open_image_iso_inv_comp γ W h f).symm

theorem ideal_restriction_of_surjective
    (hopen : ∀ (k : Type u) [Field k], IdealRestrictionRules k)
    {k : Type u} [Field k] {W W' : Scheme.{u}} (p : W ⟶ Spec (CommRingCat.of k))
    (g : W' ⟶ W) (hg : SchemeConstructions_1.cubic_splitting_scheme_morphism_condition g)
    [AlgebraicGeometry.Surjective g]
    (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData)
    (h_loc_16015 : MarkedIdealReduction W' (g ≫ p) (N.comap g) μ (g.base ⁻¹' Mem) (Z.comap g))
    (x : ↥W) :
    ∃ V : W.Opens, x ∈ V ∧
      MarkedIdealReduction V.toScheme (V.ι ≫ p) (N.comap V.ι) μ (V.ι.base ⁻¹' Mem) (Z.comap V.ι) := by
  obtain ⟨U, hU, hxU⟩ := mem_restricted_open_image g hg x
  refine ⟨open_image_of_restriction g U hU, hxU, ?_⟩
  have hres := h_loc_16015.exists_algebraically_closed_lift (hopen k) U
  have trace_bound_of_entry_bounds := MarkedIdealReduction.transform_compatible_with_iso (iso_open_image g U hU).symm
    (open_image_inclusion_comp g U hU p) hres
  simp only [Iso.symm_hom, comap_open_image_iso, open_image_preimage_eq] at trace_bound_of_entry_bounds
  exact trace_bound_of_entry_bounds

def singleton_boundary_principle : Prop :=
  ∀ (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData),
    (∀ x : ↥W, ∃ V : W.Opens, x ∈ V ∧
      MarkedIdealReduction V.toScheme (V.ι ≫ p) (N.comap V.ι) μ (V.ι.base ⁻¹' Mem) (Z.comap V.ι)) →
    MarkedIdealReduction W p N μ Mem Z

theorem scheme_morphism_condition_comp
    (hopen : ∀ (k : Type u) [Field k], IdealRestrictionRules k)
    (h_loc_1676 : singleton_boundary_principle.{u})
    (k : Type u) [Field k] (W W' : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    (g : W' ⟶ W) (hg : SchemeConstructions_1.cubic_splitting_scheme_morphism_condition g)
    [AlgebraicGeometry.Surjective g]
    (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData)
    (h_loc_16015 : MarkedIdealReduction W' (g ≫ p) (N.comap g) μ (g.base ⁻¹' Mem) (Z.comap g)) :
    MarkedIdealReduction W p N μ Mem Z :=
  h_loc_1676 k W p N μ Mem Z
    (fun x => ideal_restriction_of_surjective hopen p g hg N μ Mem Z h_loc_16015 x)

end SchemeGeometry_7
