import Mathlib
import R.LiftUnique_M92452
import R.SchemeResolutionProperty_M25534
import R.RestrictCoordinateIdeal_M86799
import R.ExistsGeometricBoundOfGenerators_M86160
import R.AppTopCompApply_M67315
import R.ExistsGeometricBoundOfGenerators_M88175
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060
import R.CoordinateIdealSpanRestriction_M33473
import R.MemSupportComapOfMemSupport_M17658
import R.MapComapClosedImmersion_M18840
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemeGeometry_7

section projective_valuation_matrix_condition

variable {k K : Type u} [Field k] [Field K] {φ : CommRingCat.of k ⟶ CommRingCat.of K}
  {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of K)}
  {f : Y ⟶ X}

theorem affine_hom_of_spec_pullback (hsq : IsPullback q f (Spec.map φ) p) :
    AlgebraicGeometry.IsAffineHom f := by
  have hφ : AlgebraicGeometry.IsAffineHom (Spec.map φ) := inferInstance
  exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsAffineHom) hsq hφ

theorem smooth_of_base_change_square [AlgebraicGeometry.Smooth p]
    (hsq : IsPullback q f (Spec.map φ) p) :
    AlgebraicGeometry.Smooth q := by
  have hp : AlgebraicGeometry.Smooth p := inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @AlgebraicGeometry.Smooth)
    hsq.flip hp

def pulled_back_coordinates (g : Y ⟶ X) {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m) :
    ULift.{u} (Fin m) → Γ(↑(g ⁻¹ᵁ U), ⊤) :=
  fun i => (g ⁻¹ᵁ U).topIso.inv.hom ((g.appLE U (g ⁻¹ᵁ U) le_rfl).hom (c.exists_geometric_bound_of_generators i.down))

theorem etale_chart_pullback_coordinates (g : Y ⟶ X) {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (i : ULift.{u} (Fin m)) :
    pulled_back_coordinates g c i =
      (g ⁻¹ᵁ U).topIso.inv.hom ((g.appLE U (g ⁻¹ᵁ U) le_rfl).hom (c.exists_geometric_bound_of_generators i.down)) :=
  rfl

private theorem presheaf_map_endomorphism_eq_id {Z : Scheme.{u}} {A : (Z.Opens)ᵒᵖ} (g : A ⟶ A) :
    Z.presheaf.map g = 𝟙 _ := by
  obtain rfl : g = 𝟙 A := Subsingleton.elim g (𝟙 A)
  exact Z.presheaf.map_id A

private theorem app_le_top_eq_app_top_1 {Z W : Scheme.{u}} (g : Z ⟶ W)
    (e : (⊤ : Z.Opens) ≤ g ⁻¹ᵁ ⊤) : g.appLE ⊤ ⊤ e = g.appTop := by
  have h1 : Z.presheaf.map (homOfLE e).op = 𝟙 Γ(Z, ⊤) := presheaf_map_endomorphism_eq_id _
  calc g.appLE ⊤ ⊤ e = g.app ⊤ ≫ Z.presheaf.map (homOfLE e).op := rfl
    _ = g.appTop := by rw [h1]; exact Category.comp_id _

private theorem open_inclusion_sections_eq_top_iso_inv {Z : Scheme.{u}} (A : Z.Opens)
    (e : (⊤ : A.toScheme.Opens) ≤ A.ι ⁻¹ᵁ A) : A.ι.appLE A ⊤ e = A.topIso.inv := by
  simp
  exact AlgebraicGeometry.Scheme.presheaf_map_congr_2 _ _ _

private theorem app_le_comp {X₁ X₂ X₃ : Scheme.{u}} (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃)
    {A : X₃.Opens} {B : X₂.Opens} {C : X₁.Opens} (e₁ : B ≤ b ⁻¹ᵁ A) (e₂ : C ≤ a ⁻¹ᵁ B)
    (e₃ : C ≤ (a ≫ b) ⁻¹ᵁ A) :
    b.appLE A B e₁ ≫ a.appLE B C e₂ = (a ≫ b).appLE A C e₃ := by
  rw [Scheme.Hom.appLE_comp_appLE]

private theorem restricted_map_sections_apply {Z W : Scheme.{u}} (g : Z ⟶ W) {A : W.Opens}
    {B : Z.Opens} (e : B ≤ g ⁻¹ᵁ A) (r : B.toScheme ⟶ A.toScheme) (hr : r ≫ A.ι = B.ι ≫ g)
    (x : Γ(W, A)) :
    r.appTop.hom (A.topIso.inv.hom x) = B.topIso.inv.hom ((g.appLE A B e).hom x) := by
  have eA : (⊤ : A.toScheme.Opens) ≤ A.ι ⁻¹ᵁ A := by intro z _; exact z.2
  have eB : (⊤ : B.toScheme.Opens) ≤ B.ι ⁻¹ᵁ B := by intro z _; exact z.2
  have h_loc_9041 : (⊤ : B.toScheme.Opens) ≤ r ⁻¹ᵁ (⊤ : A.toScheme.Opens) := by simp
  have finite_prime_condition_of_max_valuation_diff : (⊤ : B.toScheme.Opens) ≤ (B.ι ≫ g) ⁻¹ᵁ A := by intro z _; exact e z.2
  have spe_100 : (⊤ : B.toScheme.Opens) ≤ (r ≫ A.ι) ⁻¹ᵁ A := by rw [hr]; exact finite_prime_condition_of_max_valuation_diff
  have hgen : ∀ m₁ m₂ : B.toScheme ⟶ W, m₁ = m₂ →
      ∀ (k₁ : (⊤ : B.toScheme.Opens) ≤ m₁ ⁻¹ᵁ A) (k₂ : (⊤ : B.toScheme.Opens) ≤ m₂ ⁻¹ᵁ A),
        m₁.appLE A ⊤ k₁ = m₂.appLE A ⊤ k₂ := by
    rintro m₁ m₂ rfl _ _
    rfl
  have key : A.topIso.inv ≫ r.appTop = g.appLE A B e ≫ B.topIso.inv := by
    rw [← open_inclusion_sections_eq_top_iso_inv A eA, ← open_inclusion_sections_eq_top_iso_inv B eB,
      ← app_le_top_eq_app_top_1 r h_loc_9041, app_le_comp r A.ι eA h_loc_9041 spe_100,
      app_le_comp B.ι g e eB finite_prime_condition_of_max_valuation_diff]
    exact hgen _ _ hr spe_100 finite_prime_condition_of_max_valuation_diff
  have h2 := congrArg (fun ψ : Γ(W, A) ⟶ Γ(B.toScheme, ⊤) => ψ.hom x) key
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  exact h2

theorem etale_pullback_coordinate_map (hsq : IsPullback q f (Spec.map φ) p)
    {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m) :
    AlgebraicGeometry.Etale
      (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (pulled_back_coordinates f c)) := by
  have h_loc_18782 : (f ∣_ U) ≫ U.ι = (f ⁻¹ᵁ U).ι ≫ f := morphismRestrict_ι f U
  have card_self_prod_le : IsPullback (f ∣_ U) (f ⁻¹ᵁ U).ι U.ι f := isPullback_morphismRestrict f U
  have h_loc_11877 : IsPullback ((f ⁻¹ᵁ U).ι ≫ q) (f ∣_ U) (Spec.map φ) (U.ι ≫ p) :=
    card_self_prod_le.flip.paste_horiz hsq
  have over_object : AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (pulled_back_coordinates f c)
      ≫ structure_morphism K m = (f ⁻¹ᵁ U).ι ≫ q := AffineSpace.homOfVector_over _ _
  have hmo : AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ) ≫ structure_morphism k m
      = structure_morphism K m ≫ Spec.map φ := by simp
  have real_integral_kernel : IsPullback (structure_morphism K m)
      (AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)) (Spec.map φ) (structure_morphism k m) :=
    (AffineSpace.isPullback_map (n := ULift.{u} (Fin m)) (Spec.map φ)).flip
  have hL2 : (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (pulled_back_coordinates f c)
        ≫ AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)) ≫ structure_morphism k m
      = (f ⁻¹ᵁ U).ι ≫ q ≫ Spec.map φ := by
    rw [Category.assoc, hmo, ← Category.assoc, over_object, Category.assoc]
  have h_le_389 : ((f ∣_ U) ≫ c.map) ≫ structure_morphism k m = (f ⁻¹ᵁ U).ι ≫ f ≫ p := by
    rw [Category.assoc, c.scheme_relation, ← Category.assoc, h_loc_18782, Category.assoc]
  have h_loc_10342 : AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (pulled_back_coordinates f c)
      ≫ AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ) = (f ∣_ U) ≫ c.map := by
    refine AffineSpace.hom_ext ?_ ?_
    · refine hL2.trans ?_
      rw [hsq.w]
      exact h_le_389.symm
    · intro i
      have parabolic_automorphism_and_mul_inv : (AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
          = AffineSpace.coord (Spec (CommRingCat.of K)) i := by simp
      have h_loc_13423 : (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q)
            (pulled_back_coordinates f c)).appTop.hom
              (AffineSpace.coord (Spec (CommRingCat.of K)) i)
          = pulled_back_coordinates f c i :=
        AffineSpace.homOfVector_appTop_coord _ _ i
      have hc : c.map.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) i)
          = U.topIso.inv.hom (c.exists_geometric_bound_of_generators i.down) := by
        rw [EtaleCoordinateChart.chart_coordinate_eq_pullback]
        exact (CommRingCat.inv_hom_apply ..).symm
      simp only [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
        RingHom.comp_apply]
      rw [parabolic_automorphism_and_mul_inv, h_loc_13423, hc, etale_chart_pullback_coordinates]
      exact (restricted_map_sections_apply (A := U) (B := f ⁻¹ᵁ U) f le_rfl (f ∣_ U) h_loc_18782
        (c.exists_geometric_bound_of_generators i.down)).symm
  have h_loc_10713 : IsPullback
      (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (pulled_back_coordinates f c)
        ≫ structure_morphism K m) (f ∣_ U) (Spec.map φ) (c.map ≫ structure_morphism k m) := by
    rw [over_object, c.scheme_relation]
    exact h_loc_11877
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Etale) (h_loc_10713.of_right h_loc_10342 real_integral_kernel).flip c.scheme_compatibility_2

def EtaleCoordinateChart.etale_chart_pullback {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (hsq : IsPullback q f (Spec.map φ) p) : EtaleCoordinateChart q (f ⁻¹ᵁ U) m :=
  EtaleCoordinateChart.etale_chart_of_vector q (f ⁻¹ᵁ U) (pulled_back_coordinates f c)
    (etale_pullback_coordinate_map hsq c)

theorem EtaleCoordinateChart.base_change_chart_map_eq_hom_of_vector {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (hsq : IsPullback q f (Spec.map φ) p) :
    (c.etale_chart_pullback hsq).map =
      AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (pulled_back_coordinates f c) :=
  EtaleCoordinateChart.etale_chart_of_vector_map q (f ⁻¹ᵁ U) (pulled_back_coordinates f c)
    (etale_pullback_coordinate_map hsq c)

private theorem top_iso_inv_comp_restriction {A B : Scheme.{u}} (g : B ⟶ A) {U : A.Opens}
    {V : B.Opens} (hgU : V ≤ g ⁻¹ᵁ U) :
    U.topIso.inv ≫ (g.resLE U V hgU).appTop = g.appLE U V hgU ≫ V.topIso.inv := by
  rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Iso.inv_hom_id_assoc]

private theorem top_iso_inv_comp_restriction_apply {A B : Scheme.{u}} (g : B ⟶ A) {U : A.Opens}
    {V : B.Opens} (hgU : V ≤ g ⁻¹ᵁ U) (x : Γ(A, U)) :
    (g.resLE U V hgU).appTop.hom (U.topIso.inv.hom x)
      = V.topIso.inv.hom ((g.appLE U V hgU).hom x) := by
  have h := congrArg (fun u : Γ(A, U) ⟶ Γ(V.toScheme, ⊤) => CommRingCat.Hom.hom u x)
    (top_iso_inv_comp_restriction g hgU)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  exact h

theorem EtaleCoordinateChart.pullback_chart_map_comp_affine_space_map {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (hsq : IsPullback q f (Spec.map φ) p) :
    (c.etale_chart_pullback hsq).map ≫ AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ) =
      f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ c.map := by
  rw [EtaleCoordinateChart.base_change_chart_map_eq_hom_of_vector c hsq]
  apply AffineSpace.hom_ext
  · simp [hsq.w, EtaleCoordinateChart.scheme_relation]
  · intro i
    have hc : c.map.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = U.topIso.inv.hom (c.exists_geometric_bound_of_generators i.down) := by
      rw [EtaleCoordinateChart.chart_coordinate_eq_pullback]
      exact (CommRingCat.inv_hom_apply ..).symm
    have hL : (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (pulled_back_coordinates f c) ≫
          AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = pulled_back_coordinates f c i := by
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop]
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
      rw [AffineSpace.map_appTop_coord]
      exact AffineSpace.homOfVector_appTop_coord _ _ _
    have hR : (f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ c.map).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = pulled_back_coordinates f c i := by
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop]
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
      rw [hc, etale_chart_pullback_coordinates]
      exact top_iso_inv_comp_restriction_apply f le_rfl (c.exists_geometric_bound_of_generators i.down)
    exact hL.trans hR.symm

@[simp] theorem EtaleCoordinateChart.pullback_coordinate_section {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (hsq : IsPullback q f (Spec.map φ) p) (j : Fin m) :
    (c.etale_chart_pullback hsq).exists_geometric_bound_of_generators j = (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom (c.exists_geometric_bound_of_generators j) := by
  have h1 := AffineSpace.homOfVector_appTop_coord ((f ⁻¹ᵁ U).ι ≫ q) (pulled_back_coordinates f c)
    (ULift.up j : ULift.{u} (Fin m))
  rw [EtaleCoordinateChart.chart_coordinate_eq_pullback, EtaleCoordinateChart.base_change_chart_map_eq_hom_of_vector, h1,
    etale_chart_pullback_coordinates f c (ULift.up j : ULift.{u} (Fin m))]
  exact CommRingCat.hom_inv_apply ..

private theorem presheaf_restriction_comp_apply {Z : Scheme.{u}} {A B C D : (Z.Opens)ᵒᵖ}
    (g₁ : A ⟶ B) (g₂ : B ⟶ C) (g₃ : A ⟶ D) (g₄ : D ⟶ C) (x : Z.presheaf.obj A) :
    (Z.presheaf.map g₂).hom ((Z.presheaf.map g₁).hom x)
      = (Z.presheaf.map g₄).hom ((Z.presheaf.map g₃).hom x) := by
  have h1 : (Z.presheaf.map g₂).hom ((Z.presheaf.map g₁).hom x)
      = (Z.presheaf.map (g₁ ≫ g₂)).hom x := by
    rw [Functor.map_comp]; rfl
  have h2 : (Z.presheaf.map g₄).hom ((Z.presheaf.map g₃).hom x)
      = (Z.presheaf.map (g₃ ≫ g₄)).hom x := by
    rw [Functor.map_comp]; rfl
  rw [h1, h2, AlgebraicGeometry.Scheme.presheaf_map_congr_2 Z (g₁ ≫ g₂) (g₃ ≫ g₄)]

private theorem app_le_eq_comp_restriction {Z W : Scheme.{u}} (g : Z ⟶ W) (A : W.Opens)
    (B C : Z.Opens) (e : B ≤ g ⁻¹ᵁ A) (hCB : C ≤ B) (hCA : C ≤ g ⁻¹ᵁ A) :
    g.appLE A C hCA = g.appLE A B e ≫ Z.presheaf.map (homOfLE hCB).op := by
  have hL : g.appLE A C hCA = g.app A ≫ Z.presheaf.map (homOfLE hCA).op := rfl
  have hR : g.appLE A B e = g.app A ≫ Z.presheaf.map (homOfLE e).op := rfl
  have is_unit_of_matrix_base_change : Z.presheaf.map ((homOfLE e).op ≫ (homOfLE hCB).op)
      = Z.presheaf.map (homOfLE hCA).op :=
    AlgebraicGeometry.Scheme.presheaf_map_congr_2 _ _ _
  rw [hL, hR, Category.assoc, ← Functor.map_comp, is_unit_of_matrix_base_change]

theorem exists_compatible_etale_chart (hsq : IsPullback q f (Spec.map φ) p)
    {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m) (y : ↥Y) (hy : f.base y ∈ U) :
    ∃ (V : Y.Opens) (hV : V ≤ f ⁻¹ᵁ U) (c' : EtaleCoordinateChart q V m),
      IsAffineOpen V ∧ y ∈ V ∧
        ∀ j : Fin m, c'.exists_geometric_bound_of_generators j = (f.appLE U V hV).hom (c.exists_geometric_bound_of_generators j) := by
  have h_mem_1144 : y ∈ (f ⁻¹ᵁ U : Y.Opens) := hy
  obtain ⟨V, h_loc_11180, hyV, h_loc_1727⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset h_mem_1144
  have hV : V ≤ f ⁻¹ᵁ U := h_loc_1727
  refine ⟨V, hV, (c.etale_chart_pullback hsq).exists_algebraically_closed_lift hV, h_loc_11180, hyV, fun j => ?_⟩
  have happ : f.appLE U V hV
      = f.appLE U (f ⁻¹ᵁ U) le_rfl ≫ Y.presheaf.map (homOfLE hV).op :=
    app_le_eq_comp_restriction f U (f ⁻¹ᵁ U) V le_rfl hV hV
  have h2 : (f.appLE U V hV).hom (c.exists_geometric_bound_of_generators j)
      = (Y.presheaf.map (homOfLE hV).op).hom
          ((f.appLE U (f ⁻¹ᵁ U) le_rfl).hom (c.exists_geometric_bound_of_generators j)) := by
    rw [happ]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  rw [EtaleCoordinateChart.restricted_chart_coordinate_1 (c.etale_chart_pullback hsq) hV j,
    EtaleCoordinateChart.pullback_coordinate_section c hsq j]
  exact h2.symm

private theorem restrict_eq_top_of_affine_ideal_eq_top {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) (D : Z.IdealSheafData) (hD : D.ideal ⟨V, hV⟩ = ⊤) :
    restrict_ideal_sheaf D V = ⊤ := by
  have : IsAffine V.toScheme := hV
  have e1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
    intro z _
    exact z.2
  apply AlgebraicGeometry.Scheme.IdealSheafData.ext_of_isAffine
  rw [restrict_ideal_sheaf_eq_comap_1,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_affine D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ e1, hD, Ideal.map_top]
  simp

private theorem ideal_eq_top_of_restrict_eq_top {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) (D : Z.IdealSheafData) (hD : restrict_ideal_sheaf D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have : IsAffine V.toScheme := hV
  have e1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
    intro z _
    exact z.2
  have hD' : D.comap V.ι = ⊤ := by
    rw [← restrict_ideal_sheaf_eq_comap_1]
    exact hD
  have h1 : Ideal.map (V.ι.appLE V ⊤ e1).hom (D.ideal ⟨V, hV⟩) = ⊤ := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_affine D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ e1, hD']
    simp
  rw [open_inclusion_sections_eq_top_iso_inv] at h1
  have local_valuation_transfer_of_variable_family : (V.topIso.hom.hom).comp (V.topIso.inv.hom) = RingHom.id _ := by
    rw [← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id]
  have h2 : Ideal.map V.topIso.hom.hom (Ideal.map V.topIso.inv.hom (D.ideal ⟨V, hV⟩))
      = D.ideal ⟨V, hV⟩ := by
    rw [Ideal.map_map, local_valuation_transfer_of_variable_family, Ideal.map_id]
  rw [h1, Ideal.map_top] at h2
  exact h2.symm

theorem local_ideal_condition_base_change_1 (hsq : IsPullback q f (Spec.map φ) p)
    (E : List X.IdealSheafData) (y : ↥Y) (hy : local_ideal_sheaf_condition p E (f.base y)) :
    local_ideal_sheaf_condition q (E.map fun D => D.comap f) y := by
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := hy.exists_siegel_combination_matrix
  obtain ⟨W, hW, hxW, hWU⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxU
  obtain ⟨V, hVW, c', h_loc_11180, hyV, h_loc_18213⟩ :=
    exists_compatible_etale_chart hsq (c.exists_algebraically_closed_lift hWU) y hxW
  refine boundary_chart_criterion ⟨V, hyV, m, c', a, ?_, ?_, ?_⟩
  · intro i hi j hj t h1 h2
    simp only [List.length_map] at hi hj
    exact hinj i hi j hj t h1 h2
  · intro i hi hai
    have h_lt_860 : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'h_lt_860).comap f := by simp
    rw [hgi]
    have h1 : restrict_ideal_sheaf (E[i]'h_lt_860) W = ⊤ :=
      restrict_eq_top_of_le (E[i]'h_lt_860) hWU (hnone i h_lt_860 hai)
    have h2 : (E[i]'h_lt_860).ideal ⟨W, hW⟩ = ⊤ :=
      ideal_eq_top_of_restrict_eq_top hW (E[i]'h_lt_860) h1
    refine restrict_eq_top_of_affine_ideal_eq_top h_loc_11180 ((E[i]'h_lt_860).comap f) ?_
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_affine (E[i]'h_lt_860) f
      ⟨W, hW⟩ ⟨V, h_loc_11180⟩ hVW, h2, Ideal.map_top]
  · intro i hi t hai
    have h_lt_860 : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'h_lt_860).comap f := by simp
    rw [hgi]
    have h1 : restrict_ideal_sheaf (E[i]'h_lt_860) W = (c.exists_algebraically_closed_lift hWU).coordinate_stratum_ideal_1 {t} :=
      restrict_coordinate_ideal hWU c (E[i]'h_lt_860) {t} (hsome i h_lt_860 t hai)
    have h2 : (E[i]'h_lt_860).ideal ⟨W, hW⟩
        = Ideal.span ((c.exists_algebraically_closed_lift hWU).exists_geometric_bound_of_generators '' ((({t} : Finset (Fin m))) : Set (Fin m))) :=
      EtaleCoordinateChart.ideal_eq_span_coordinates (c.exists_algebraically_closed_lift hWU) hW (E[i]'h_lt_860) {t} h1
    refine coordinate_ideal_span_restriction h_loc_11180 c' ((E[i]'h_lt_860).comap f) {t} ?_
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_span_on_open (E[i]'h_lt_860) f
      ⟨W, hW⟩ ⟨V, h_loc_11180⟩ hVW _ h2]
    congr 1
    rw [Set.image_image]
    exact Set.image_congr fun j _ => (h_loc_18213 j).symm

theorem boundary_member_condition_base_change [AlgebraicGeometry.Smooth p]
    (hsq : IsPullback q f (Spec.map φ) p) (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    ideal_sheaf_over_field_condition q (D.comap f) := by
  obtain ⟨i, hi, h_loc_24041⟩ := List.mem_iff_getElem.1 hD
  refine field_condition_of_coordinate_stratum (D.comap f) ?_
  intro y
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ :=
    (((boundary_condition_iff p E).1 hE).2 (f.base y)).exists_siegel_combination_matrix
  obtain ⟨W, h_loc_20194, hxW, hWU⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxU
  obtain ⟨V, hVW, c', h_loc_11180, hyV, h_loc_18213⟩ :=
    exists_compatible_etale_chart hsq (c.exists_algebraically_closed_lift hWU) y hxW
  have hcomap : (D.comap f).ideal ⟨V, h_loc_11180⟩
      = Ideal.map (f.appLE W V hVW).hom (D.ideal ⟨W, h_loc_20194⟩) :=
    AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_affine D f ⟨W, h_loc_20194⟩
      ⟨V, h_loc_11180⟩ hVW
  refine ⟨V, hyV, m, c', ?_⟩
  cases hai : a i with
  | none =>
      left
      have h1 := hnone i hi hai
      rw [h_loc_24041] at h1
      have h2 : restrict_ideal_sheaf D W = ⊤ := restrict_eq_top_of_le D hWU h1
      have h3 : D.ideal ⟨W, h_loc_20194⟩ = ⊤ := ideal_eq_top_of_restrict_eq_top h_loc_20194 D h2
      rw [h3, Ideal.map_top] at hcomap
      exact restrict_eq_top_of_affine_ideal_eq_top h_loc_11180 (D.comap f) hcomap
  | some t =>
      right
      refine ⟨t, ?_⟩
      have h1 := hsome i hi t hai
      rw [h_loc_24041] at h1
      have h2 : restrict_ideal_sheaf D W = (c.exists_algebraically_closed_lift hWU).coordinate_stratum_ideal_1 {t} :=
        restrict_coordinate_ideal hWU c D {t} h1
      have h3 : D.ideal ⟨W, h_loc_20194⟩
          = Ideal.span ((c.exists_algebraically_closed_lift hWU).exists_geometric_bound_of_generators '' ((({t} : Finset (Fin m)) : Finset (Fin m)) :
              Set (Fin m))) :=
        EtaleCoordinateChart.ideal_eq_span_coordinates (c.exists_algebraically_closed_lift hWU) h_loc_20194 D {t} h2
      refine coordinate_ideal_span_restriction h_loc_11180 c' (D.comap f) {t} ?_
      rw [hcomap, h3, Ideal.map_span, Set.image_image]
      exact congrArg Ideal.span (Set.image_congr fun j _ => (h_loc_18213 j).symm)

theorem boundary_ideals_base_change [AlgebraicGeometry.Smooth p]
    (hsq : IsPullback q f (Spec.map φ) p) (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E) :
    ideal_sheaves_over_field q (E.map fun D => D.comap f) := by
  rw [boundary_condition_iff]
  refine ⟨?_, ?_⟩
  · intro D hD
    rw [List.mem_map] at hD
    obtain ⟨D₀, h_loc_8654, rfl⟩ := hD
    exact boundary_member_condition_base_change hsq E hE D₀ h_loc_8654
  · intro y
    exact local_ideal_condition_base_change_1 hsq E y
      (((boundary_condition_iff p E).1 hE).2 (f.base y))

private theorem restrict_comap_eq_top {A B : Scheme.{u}} (g : A ⟶ B) {W : B.Opens}
    (hW : IsAffineOpen W) {V : A.Opens} (hV : IsAffineOpen V) (e : V ≤ g ⁻¹ᵁ W)
    (D : B.IdealSheafData) (hD : restrict_ideal_sheaf D W = ⊤) :
    restrict_ideal_sheaf (D.comap g) V = ⊤ := by
  refine restrict_eq_top_of_affine_ideal_eq_top hV (D.comap g) ?_
  rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_affine D g ⟨W, hW⟩ ⟨V, hV⟩ e,
    ideal_eq_top_of_restrict_eq_top hW D hD, Ideal.map_top]

private theorem affine_open_pullback_compatibility {A B : Scheme.{u}} {IsQuasiperiodicLift ControlledFiberMap : Type u} [Field IsQuasiperiodicLift]
    [Field ControlledFiberMap] {pB : B ⟶ Spec (CommRingCat.of IsQuasiperiodicLift)} {is_term_of_coordinate_selection : A ⟶ Spec (CommRingCat.of ControlledFiberMap)}
    (g : A ⟶ B) {W : B.Opens} (hW : IsAffineOpen W) {V : A.Opens} (hV : IsAffineOpen V)
    (e : V ≤ g ⁻¹ᵁ W) {n : ℕ} (bounded_projection_weight : EtaleCoordinateChart pB W n) (is_adic_complete_span_singleton : EtaleCoordinateChart is_term_of_coordinate_selection V n)
    (h_loc_18213 : ∀ j : Fin n, is_adic_complete_span_singleton.exists_geometric_bound_of_generators j = (g.appLE W V e).hom (bounded_projection_weight.exists_geometric_bound_of_generators j))
    (D : B.IdealSheafData) (T : Finset (Fin n)) (hD : restrict_ideal_sheaf D W = bounded_projection_weight.coordinate_stratum_ideal_1 T) :
    restrict_ideal_sheaf (D.comap g) V = is_adic_complete_span_singleton.coordinate_stratum_ideal_1 T := by
  have hlo_136 : D.ideal ⟨W, hW⟩ = Ideal.span (bounded_projection_weight.exists_geometric_bound_of_generators '' (T : Set (Fin n))) :=
    EtaleCoordinateChart.ideal_eq_span_coordinates bounded_projection_weight hW D T hD
  refine coordinate_ideal_span_restriction hV is_adic_complete_span_singleton (D.comap g) T ?_
  rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_affine D g ⟨W, hW⟩ ⟨V, hV⟩ e,
    hlo_136, Ideal.map_span, Set.image_image]
  exact congrArg Ideal.span (Set.image_congr fun j _ => (h_loc_18213 j).symm)

theorem boundary_resolution_base_change (hsq : IsPullback q f (Spec.map φ) p)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (int_109 : boundary_resolution_condition p Z E) :
    boundary_resolution_condition q (Z.comap f) (E.map fun D => D.comap f) := by
  refine exists_etale_chart_on_support ?_
  intro y hy
  have hx : f.base y ∈ Z.support := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at hy
    exact hy
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, hZU⟩ := int_109.exists_siegel_combination_matrix hx
  obtain ⟨W, h_loc_20194, hxW, hWU⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxU
  obtain ⟨V, h_loc_13353, c', h_loc_11180, hyV, h_loc_18213⟩ :=
    exists_compatible_etale_chart hsq (c.exists_algebraically_closed_lift hWU) y hxW
  refine ⟨V, hyV, m, c', a, S, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj t h1 h2
    exact hinj i (by simpa using hi) j (by simpa using hj) t h1 h2
  · intro i hi hai
    have hi' : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'hi').comap f := by simp
    rw [hgi]
    exact restrict_comap_eq_top f h_loc_20194 h_loc_11180 h_loc_13353 _
      (restrict_eq_top_of_le _ hWU (hnone i hi' hai))
  · intro i hi t hai
    have hi' : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'hi').comap f := by simp
    rw [hgi]
    exact affine_open_pullback_compatibility f h_loc_20194 h_loc_11180 h_loc_13353 (c.exists_algebraically_closed_lift hWU) c' h_loc_18213 _ {t}
      (restrict_coordinate_ideal hWU c _ {t} (hsome i hi' t hai))
  · exact affine_open_pullback_compatibility f h_loc_20194 h_loc_11180 h_loc_13353 (c.exists_algebraically_closed_lift hWU) c' h_loc_18213 Z S
      (restrict_coordinate_ideal hWU c Z S hZU)

end projective_valuation_matrix_condition

section Chosen

theorem is_pullback_field_extension {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K) :
    IsPullback (pullback.snd p (Spec.map φ)) (pullback.fst p (Spec.map φ)) (Spec.map φ) p :=
  (IsPullback.of_hasPullback p (Spec.map φ)).flip

theorem smooth_pullback_snd_field {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K) :
    AlgebraicGeometry.Smooth (pullback.snd p (Spec.map φ)) :=
  smooth_of_base_change_square (is_pullback_field_extension p φ)

theorem base_change_point_mem_chart {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m) (y : ↥(pullback p (Spec.map φ)))
    (hy : (pullback.fst p (Spec.map φ)).base y ∈ U) :
    ∃ (V : (pullback p (Spec.map φ)).Opens) (hV : V ≤ pullback.fst p (Spec.map φ) ⁻¹ᵁ U)
      (c' : EtaleCoordinateChart (pullback.snd p (Spec.map φ)) V m),
      IsAffineOpen V ∧ y ∈ V ∧
        ∀ j : Fin m,
          c'.exists_geometric_bound_of_generators j = ((pullback.fst p (Spec.map φ)).appLE U V hV).hom (c.exists_geometric_bound_of_generators j) :=
  exists_compatible_etale_chart (is_pullback_field_extension p φ) c y hy

theorem local_ideal_condition_base_change {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (E : List X.IdealSheafData) (y : ↥(pullback p (Spec.map φ)))
    (hy : local_ideal_sheaf_condition p E ((pullback.fst p (Spec.map φ)).base y)) :
    local_ideal_sheaf_condition (pullback.snd p (Spec.map φ))
      (E.map fun D => D.comap (pullback.fst p (Spec.map φ))) y :=
  local_ideal_condition_base_change_1 (is_pullback_field_extension p φ) E y hy

theorem boundary_list_pullback {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E) :
    ideal_sheaves_over_field (pullback.snd p (Spec.map φ))
      (E.map fun D => D.comap (pullback.fst p (Spec.map φ))) :=
  boundary_ideals_base_change (is_pullback_field_extension p φ) E hE

theorem ideal_sheaves_field_extension {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E) (D : X.IdealSheafData) (hD : D ∈ E) :
    ideal_sheaf_over_field_condition (pullback.snd p (Spec.map φ)) (D.comap (pullback.fst p (Spec.map φ))) :=
  boundary_member_condition_base_change (is_pullback_field_extension p φ) E hE D hD

theorem boundary_resolution_base_change_1 {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (int_109 : boundary_resolution_condition p Z E) :
    boundary_resolution_condition (pullback.snd p (Spec.map φ)) (Z.comap (pullback.fst p (Spec.map φ)))
      (E.map fun D => D.comap (pullback.fst p (Spec.map φ))) :=
  boundary_resolution_base_change (is_pullback_field_extension p φ) Z E int_109

end Chosen

end SchemeGeometry_7
