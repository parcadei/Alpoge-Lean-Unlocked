import Mathlib
import R.ExistsGeometricBoundOfGenerators_M88175
import R.EtaleCoordinateChart_M97060
import R.OpenLePreimageTop_M26590
import R.MemSupportComapOfMemSupport_M17658
import R.MapComapClosedImmersion_M18840
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem comp_restrictions_eq_direct {X₁ : Scheme.{u}} {R : CommRingCat.{u}}
    {A B C : (X₁.Opens)ᵒᵖ} (h : R ⟶ X₁.presheaf.obj A) (g₁ : A ⟶ B) (g₂ : B ⟶ C) (g₃ : A ⟶ C) :
    (h ≫ X₁.presheaf.map g₁) ≫ X₁.presheaf.map g₂ = h ≫ X₁.presheaf.map g₃ := by
  rw [Category.assoc, ← Functor.map_comp, Scheme.presheaf_map_congr_2 X₁ (g₁ ≫ g₂) g₃]

private theorem app_top_comp_open_inclusion {X₁ Y₁ : Scheme.{u}} (f : X₁ ⟶ Y₁) (V : X₁.Opens)
    (hV : V ≤ f ⁻¹ᵁ (⊤ : Y₁.Opens)) :
    (V.ι ≫ f).appTop ≫ V.topIso.hom = f.appLE ⊤ V hV := by
  have hR : f.appLE ⊤ V hV = f.app ⊤ ≫ X₁.presheaf.map (homOfLE hV).op := rfl
  simp
  rw [hR]
  exact comp_restrictions_eq_direct _ _ _ _

theorem app_le_comp_top_iso {X Y : Scheme.{u}} (f : X ⟶ Y) (V : X.Opens)
    (hV : V ≤ f ⁻¹ᵁ (⊤ : Y.Opens)) :
    f.appLE ⊤ V hV ≫ V.topIso.inv = (V.ι ≫ f).appTop := by
  rw [← app_top_comp_open_inclusion f V hV, Category.assoc, Iso.hom_inv_id, Category.comp_id]

def polynomial_to_global_sections (k : Type u) [Field k] (m : ℕ) :
    MvPolynomial (ULift.{u} (Fin m)) k →+* Γ(coordinate_space k m, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

def EtaleCoordinateChart.exists_geometric_bound_of_generators (c : EtaleCoordinateChart p U m) (j : Fin m) : Γ(X, U) :=
  U.topIso.hom.hom
    (c.map.appTop.hom
      (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m))))

theorem EtaleCoordinateChart.chart_coordinate_eq_pullback (c : EtaleCoordinateChart p U m) (j : Fin m) :
    c.exists_geometric_bound_of_generators j =
      U.topIso.hom.hom
        (c.map.appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))) :=
  rfl

def EtaleCoordinateChart.blowup_chart_map (c : EtaleCoordinateChart p U m) :
    MvPolynomial (ULift.{u} (Fin m)) k →+* Γ(X, U) :=
  (U.topIso.hom.hom.comp c.map.appTop.hom).comp (polynomial_to_global_sections k m)

theorem EtaleCoordinateChart.blowup_chart_map_eq (c : EtaleCoordinateChart p U m) :
    c.blowup_chart_map = (U.topIso.hom.hom.comp c.map.appTop.hom).comp (polynomial_to_global_sections k m) :=
  rfl

private theorem app_top_hom_inv {A B : Scheme.{u}} (e : A ≅ B) (x : Γ(A, ⊤)) :
    (Scheme.Hom.appTop e.hom).hom ((Scheme.Hom.appTop e.inv).hom x) = x := by
  have h : Scheme.Hom.appTop e.inv ≫ Scheme.Hom.appTop e.hom = 𝟙 Γ(A, ⊤) := by
    rw [← Scheme.Hom.comp_appTop, e.hom_inv_id]
    simp
  have h2 := congrArg (fun f : Γ(A, ⊤) ⟶ Γ(A, ⊤) => CommRingCat.Hom.hom f x) h
  simpa using h2

private theorem affine_space_iso_coord (K : Type u) [Field K] (n : ℕ) (j : Fin n) :
    ((AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).inv.appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up j : ULift.{u} (Fin n)))
      = ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv).hom
          (MvPolynomial.X (ULift.up j : ULift.{u} (Fin n))) := by
  exact AffineSpace.SpecIso_inv_appTop_coord (CommRingCat.of K) (ULift.up j)

private theorem base_change_affine_coordinate (K : Type u) [Field K] (n : ℕ) (j : Fin n) :
    polynomial_to_global_sections K n (MvPolynomial.X (ULift.up j : ULift.{u} (Fin n)))
      = AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up j : ULift.{u} (Fin n)) := by
  simp only [polynomial_to_global_sections, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
  rw [← affine_space_iso_coord K n j]
  exact app_top_hom_inv _ _

@[simp] theorem EtaleCoordinateChart.chart_eval_variable (c : EtaleCoordinateChart p U m) (j : Fin m) :
    c.blowup_chart_map (MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) = c.exists_geometric_bound_of_generators j := by
  rw [EtaleCoordinateChart.blowup_chart_map_eq, EtaleCoordinateChart.chart_coordinate_eq_pullback]
  simp only [RingHom.comp_apply, base_change_affine_coordinate]

private theorem affine_space_iso_comp_spec (K : Type u) [Field K] (n : ℕ) :
    (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom ≫
        Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K)) =
      structure_morphism K n := by
  have h : (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).inv ≫
      structure_morphism K n =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K)) := by
    simp
  rw [← h, Iso.hom_inv_id_assoc]

theorem EtaleCoordinateChart.blowup_chart_map_comp_const (c : EtaleCoordinateChart p U m) :
    c.blowup_chart_map.comp (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k) =
      base_to_sections_map_1 k p U := by
  have hC : CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k) ≫
        (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k))).appTop :=
    Scheme.ΓSpecIso_inv_naturality _
  have key : CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k) ≫
        (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv ≫
          (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop ≫
            c.map.appTop ≫ U.topIso.hom =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U (open_le_preimage_top k p U) := by
    rw [← Category.assoc, hC, Category.assoc,
      ← Category.assoc _ _ (c.map.appTop ≫ U.topIso.hom), ← Scheme.Hom.comp_appTop,
      affine_space_iso_comp_spec k m, ← Category.assoc _ _ U.topIso.hom,
      ← Scheme.Hom.comp_appTop, c.scheme_relation, app_top_comp_open_inclusion p U (open_le_preimage_top k p U)]
  have h := congrArg CommRingCat.Hom.hom key
  exact RingHom.ext fun x => DFunLike.congr_fun h x

theorem EtaleCoordinateChart.blowup_chart_map_constant (c : EtaleCoordinateChart p U m) (a : k) :
    c.blowup_chart_map (MvPolynomial.C a) = base_to_sections_map_1 k p U a :=
  DFunLike.congr_fun (EtaleCoordinateChart.blowup_chart_map_comp_const c) a

theorem EtaleCoordinateChart.blowup_chart_map_etale (c : EtaleCoordinateChart p U m) (hU : IsAffineOpen U) :
    c.blowup_chart_map.Etale := by
  have h_loc_14748 : IsAffine U.toScheme := hU
  have h_mem_1411 : AlgebraicGeometry.Etale c.map := c.scheme_compatibility_2
  have h_loc_3426 : IsAffine (coordinate_space k m) := inferInstance
  have h_le_4699 : IsIso (Scheme.Hom.appTop
      (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom) :=
    inferInstanceAs (IsIso
      ((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.app ⊤))
  have h_loc_8330 : RingHom.RespectsIso @RingHom.Etale := RingHom.Etale.respectsIso
  have is_unit_of_matrix_base_change : RingHom.Etale (Scheme.Hom.appTop c.map).hom :=
    AlgebraicGeometry.HasRingHomProperty.iff_of_isAffine.mp c.scheme_compatibility_2
  exact (h_loc_8330.cancel_left_isIso
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv)
      (Scheme.Hom.appTop (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom ≫
        Scheme.Hom.appTop c.map ≫ U.topIso.hom)).mpr
    ((h_loc_8330.cancel_left_isIso
        (Scheme.Hom.appTop (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom)
        (Scheme.Hom.appTop c.map ≫ U.topIso.hom)).mpr
      ((h_loc_8330.cancel_right_isIso (Scheme.Hom.appTop c.map) U.topIso.hom).mpr is_unit_of_matrix_base_change))

@[reducible] def EtaleCoordinateChart.algebra (c : EtaleCoordinateChart p U m) :
    Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
  c.blowup_chart_map.toAlgebra

theorem EtaleCoordinateChart.chart_algebra_map_eq (c : EtaleCoordinateChart p U m) :
    @algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) _ _ c.algebra = c.blowup_chart_map :=
  rfl

theorem EtaleCoordinateChart.chart_algebra_etale (c : EtaleCoordinateChart p U m) (hU : IsAffineOpen U) :
    @Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) _ _ c.algebra := by
  have h : c.blowup_chart_map.Etale := EtaleCoordinateChart.blowup_chart_map_etale c hU
  exact h

theorem EtaleCoordinateChart.formally_etale_of_affine_chart (c : EtaleCoordinateChart p U m) (hU : IsAffineOpen U) :
    @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) _ _ c.algebra := by
  have h := EtaleCoordinateChart.chart_algebra_etale c hU
  exact h.1

theorem EtaleCoordinateChart.etale_chart_is_scalar_tower (c : EtaleCoordinateChart p U m) :
    @IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)
      (@Algebra.toSMul k (MvPolynomial (ULift.{u} (Fin m)) k) _ _ _)
      (@Algebra.toSMul (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) _ _ c.algebra)
      (@Algebra.toSMul k Γ(X, U) _ _ (sections_algebra k p U)) := by
  let h_loc_4465 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  let h_loc_22113 : Algebra k Γ(X, U) := sections_algebra k p U
  refine IsScalarTower.of_algebraMap_eq fun x => ?_
  exact (EtaleCoordinateChart.blowup_chart_map_constant c x).symm

private theorem ideal_eq_of_top_iso_map_eq {X₁ : Scheme.{u}} (V : X₁.Opens)
    {J₁ J₂ : Ideal Γ(X₁, V)}
    (blo_104 : Ideal.map V.topIso.inv.hom J₁ = Ideal.map V.topIso.inv.hom J₂) : J₁ = J₂ := by
  have local_valuation_transfer_of_variable_family : (V.topIso.hom.hom).comp (V.topIso.inv.hom) = RingHom.id _ := by
    ext x
    exact Iso.inv_hom_id_apply V.topIso x
  have key : ∀ J : Ideal Γ(X₁, V),
      Ideal.map V.topIso.hom.hom (Ideal.map V.topIso.inv.hom J) = J := by
    intro J
    rw [Ideal.map_map, local_valuation_transfer_of_variable_family, Ideal.map_id]
  rw [← key J₁, blo_104, key J₂]

private theorem open_immersion_app_le_top {X₁ : Scheme.{u}} (V : X₁.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp
  exact Scheme.presheaf_map_congr_2 X₁ _ _

theorem EtaleCoordinateChart.ideal_eq_span_coordinates (c : EtaleCoordinateChart p U m) (hU : IsAffineOpen U)
    (I : X.IdealSheafData) (S : Finset (Fin m))
    (h : restrict_ideal_sheaf I U = c.coordinate_stratum_ideal_1 S) :
    I.ideal ⟨U, hU⟩ = Ideal.span (c.exists_geometric_bound_of_generators '' (S : Set (Fin m))) := by
  have h_loc_14748 : IsAffine U.toScheme := hU
  have e : (⊤ : (U.toScheme).Opens) ≤ U.ι ⁻¹ᵁ U := by
    intro x _
    exact x.2
  have hL : (restrict_ideal_sheaf I U).ideal ⟨⊤, isAffineOpen_top U.toScheme⟩
      = Ideal.map U.topIso.inv.hom (I.ideal ⟨U, hU⟩) := by
    rw [restrict_ideal_sheaf_eq_comap_1, ← open_immersion_app_le_top U e]
    exact Scheme.IdealSheafData.comap_ideal_affine I U.ι ⟨U, hU⟩
      ⟨⊤, isAffineOpen_top U.toScheme⟩ e
  have hR : (c.coordinate_stratum_ideal_1 S).ideal ⟨⊤, isAffineOpen_top U.toScheme⟩
      = Ideal.map U.topIso.inv.hom (Ideal.span (c.exists_geometric_bound_of_generators '' (S : Set (Fin m)))) := by
    rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, Scheme.IdealSheafData.comap_ideal_top_affine,
      affine_coordinate_span, AlgebraicGeometry.Scheme.IdealSheafData.ideal_of_top_sections,
      Ideal.map_span, Ideal.map_span, ← Set.image_comp, ← Set.image_comp]
    refine congrArg Ideal.span (Set.image_congr fun j _ => ?_)
    exact (Iso.hom_inv_id_apply U.topIso _).symm
  have hfin : Ideal.map U.topIso.inv.hom (I.ideal ⟨U, hU⟩)
      = Ideal.map U.topIso.inv.hom (Ideal.span (c.exists_geometric_bound_of_generators '' (S : Set (Fin m)))) := by
    rw [← hL, ← hR, h]
  exact ideal_eq_of_top_iso_map_eq U hfin

theorem EtaleCoordinateChart.etale_coordinate_ulift (c : EtaleCoordinateChart p U m) (j : Fin m) :
    @PolynomialGeometry.exists_geometric_bound_of_generators k _ (ULift.{u} (Fin m)) Γ(X, U) _ c.algebra
      (ULift.up j : ULift.{u} (Fin m)) = c.exists_geometric_bound_of_generators j := by
  have h : c.blowup_chart_map (MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) = c.exists_geometric_bound_of_generators j :=
    EtaleCoordinateChart.chart_eval_variable c j
  exact h

end SchemeGeometry_7
