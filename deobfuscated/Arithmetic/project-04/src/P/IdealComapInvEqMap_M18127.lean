import P.ExtensionHomExt_M40030
import P.ComapIdealTop_M54959

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace w_arith.Hyperbolic_1.IdealLocus

variable {X X' : Scheme.{0}}

def chart_vanishing_ideal_1 (J : X.IdealSheafData) {A : Type} [CommRing A]
    (ι : Spec (CommRingCat.of A) ⟶ X) : Ideal A :=
  ((J.comap ι).ideal ⟨⊤, isAffineOpen_top _⟩).comap (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom

theorem ideal_comap_inv_eq_map {R S : CommRingCat.{0}} (e : R ≅ S) (I : Ideal R) :
    I.comap e.inv.hom = I.map e.hom.hom :=
  Ideal.comap_symm (I := I) e.commRingCatIsoToRingEquiv

theorem ideal_map_iso_inverse {R S : CommRingCat.{0}} (e : R ≅ S) (I : Ideal R) :
    (I.map e.hom.hom).map e.inv.hom = I := by
  rw [Ideal.map_map, ← CommRingCat.hom_comp, e.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]

theorem iso_inv_mem_non_zero_divisors {R S : CommRingCat.{0}} (e : R ≅ S) {f : S}
    (hf : f ∈ nonZeroDivisors S) : e.inv.hom f ∈ nonZeroDivisors R := by
  rw [mem_nonZeroDivisors_iff_right] at hf ⊢
  intro x hx
  have h1 : e.hom.hom x * f = 0 := by
    have := congrArg e.hom.hom hx
    rwa [map_mul, map_zero, ← CommRingCat.comp_apply, e.inv_hom_id, CommRingCat.id_apply]
      at this
  have h2 := congrArg e.inv.hom (hf _ h1)
  rwa [← CommRingCat.comp_apply, e.hom_inv_id, CommRingCat.id_apply, map_zero] at h2

theorem app_le_congr_3 {Y Z : Scheme.{0}} {f g : Y ⟶ Z} (h : f = g) (U : Z.Opens)
    (V : Y.Opens) (e : V ≤ f ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V (h ▸ e) := by
  subst h
  rfl

theorem chart_vanishing_ideal_base_change (J : X.IdealSheafData) {A B : Type} [CommRing A] [CommRing B]
    (ι : Spec (CommRingCat.of A) ⟶ X) (φ : A →+* B) :
    chart_vanishing_ideal_1 J (Spec.map (CommRingCat.ofHom φ) ≫ ι) = (chart_vanishing_ideal_1 J ι).map φ := by
  unfold chart_vanishing_ideal_1
  rw [Scheme.IdealSheafData.comap_comp,
    comap_ideal_affine_open (J.comap ι) (Spec.map (CommRingCat.ofHom φ)) ⟨⊤, isAffineOpen_top _⟩
      ⟨⊤, isAffineOpen_top _⟩ le_top,
    ideal_comap_inv_eq_map, ideal_comap_inv_eq_map, Ideal.map_map, Ideal.map_map]
  congr 1
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)
  rw [← CommRingCat.hom_comp]
  change _ = ((Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom φ).hom
  rw [← h]
  congr 2

theorem ideal_sheaf_condition_of_principal (J : X.IdealSheafData) {B : Type} [CommRing B]
    (ι : Spec (CommRingCat.of B) ⟶ X) (f : B) (hf : f ∈ nonZeroDivisors B)
    (h : chart_vanishing_ideal_1 J ι = Ideal.span {f}) : SchemeGeometry_7.ideal_sheaf_condition_3 (J.comap ι) := by
  refine ideal_sheaf_of_principal_sections (J.comap ι) ((Scheme.ΓSpecIso _).inv.hom f)
    (iso_inv_mem_non_zero_divisors _ hf) ?_
  unfold chart_vanishing_ideal_1 at h
  rw [ideal_comap_inv_eq_map] at h
  rw [← ideal_map_iso_inverse (Scheme.ΓSpecIso (CommRingCat.of B))
    ((J.comap ι).ideal ⟨⊤, isAffineOpen_top _⟩), h, Ideal.map_span, Set.image_singleton]

theorem chart_generator_localization (J : X.IdealSheafData) {A B : Type} [CommRing A] [CommRing B]
    [IsDomain B] (ι : Spec (CommRingCat.of A) ⟶ X) {n : ℕ} (am : Fin n → A)
    (blo_104 : chart_vanishing_ideal_1 J ι = Ideal.span (Set.range am)) (φ : A →+* B) (l : Fin n)
    (hl : φ (am l) ≠ 0) (height_ratio_le : ∀ m, φ (am l) ∣ φ (am m)) :
    SchemeGeometry_7.ideal_sheaf_condition_3 (J.comap (Spec.map (CommRingCat.ofHom φ) ≫ ι)) := by
  refine ideal_sheaf_condition_of_principal J _ (φ (am l)) (mem_nonZeroDivisors_of_ne_zero hl) ?_
  rw [chart_vanishing_ideal_base_change, blo_104, Ideal.map_span, ← Set.range_comp]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨m, rfl⟩
    exact Ideal.mem_span_singleton.mpr (height_ratio_le m)
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span ⟨l, rfl⟩

def affine_chart_to_sections (π : X' ⟶ X) {A : Type} [CommRing A] (ι : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion ι] (W : X'.Opens) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    CommRingCat.of A ⟶ Γ(X', W) :=
  (Scheme.ΓSpecIso _).inv ≫ (ι.appIso ⊤).inv ≫ π.appLE (ι ''ᵁ ⊤) W hW

theorem comap_ideal_eq_chart_map (J : X.IdealSheafData) (π : X' ⟶ X) {A : Type} [CommRing A]
    (ι : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ι] (W : X'.affineOpens)
    (hW : W.1 ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    (J.comap π).ideal W = (chart_vanishing_ideal_1 J ι).map (affine_chart_to_sections π ι W.1 hW).hom := by
  have hV : IsAffineOpen (ι ''ᵁ ⊤) := (isAffineOpen_top _).image_of_isOpenImmersion ι
  rw [comap_ideal_affine_open J π W ⟨ι ''ᵁ ⊤, hV⟩ hW]
  have h1 := J.ideal_comap_of_isOpenImmersion ι ⟨⊤, isAffineOpen_top _⟩
  rw [ideal_comap_inv_eq_map] at h1
  have h2 : J.ideal ⟨ι ''ᵁ ⊤, hV⟩ = (chart_vanishing_ideal_1 J ι).map
      ((Scheme.ΓSpecIso _).inv ≫ (ι.appIso ⊤).inv).hom := by
    rw [chart_vanishing_ideal_1, ideal_comap_inv_eq_map, CommRingCat.hom_comp, ← Ideal.map_map,
      ideal_map_iso_inverse, h1]
    exact (ideal_map_iso_inverse _ _).symm
  rw [h2, Ideal.map_map, ← CommRingCat.hom_comp]
  rfl

theorem spec_map_chart_to_sections (π : X' ⟶ X) {A : Type} [CommRing A] (ι : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion ι] (W : X'.Opens) (h_analytic_53 : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    Spec.map (affine_chart_to_sections π ι W hW) ≫ ι = h_analytic_53.fromSpec ≫ π := by
  have hV : IsAffineOpen (ι ''ᵁ ⊤) := (isAffineOpen_top _).image_of_isOpenImmersion ι
  have e1 := IsAffineOpen.SpecMap_appLE_fromSpec π hV h_analytic_53 hW
  have e2 := IsAffineOpen.SpecMap_appLE_fromSpec ι hV (isAffineOpen_top _)
    (ι.preimage_image_eq ⊤).ge
  rw [← Scheme.Hom.appIso_hom', IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at e2
  rw [affine_chart_to_sections, Spec.map_comp, Category.assoc, ← e2, Spec.map_comp, Category.assoc,
    ← Spec.map_comp_assoc (Scheme.Hom.appIso ι ⊤).hom, Iso.hom_inv_id, Spec.map_id,
    Category.id_comp]
  exact e1

theorem affine_chart_to_sections_restrict (π : X' ⟶ X) {A : Type} [CommRing A]
    (ι : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ι] {W₁ W₂ : X'.Opens} (h : W₁ ≤ W₂)
    (hW₂ : W₂ ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    affine_chart_to_sections π ι W₁ (h.trans hW₂) = affine_chart_to_sections π ι W₂ hW₂ ≫ X'.presheaf.map (homOfLE h).op := by
  simp [affine_chart_to_sections]

theorem spec_map_restriction_compatibility (π : X' ⟶ X) {A A' : Type} [CommRing A] [CommRing A']
    (ι : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ι] (φ : A →+* A')
    (ι' : Spec (CommRingCat.of A') ⟶ X') (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom φ) ≫ ι)
    (W : X'.Opens) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    affine_chart_to_sections π ι W hW ≫ ι'.app W = CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso _).inv ≫
      (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W ≤ ⊤)).op := by
  simp only [affine_chart_to_sections, Category.assoc]
  rw [Scheme.Hom.app_eq_appLE ι', Scheme.Hom.appLE_comp_appLE, app_le_congr_3 hι',
    Scheme.Hom.comp_appLE, Scheme.Hom.appIso_inv_app_assoc]
  erw [Scheme.Hom.map_appLE]
  rw [Scheme.Hom.appLE]
  erw [← Scheme.ΓSpecIso_inv_naturality_assoc]
  rfl

end w_arith.Hyperbolic_1.IdealLocus
