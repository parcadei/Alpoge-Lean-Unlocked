import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.CompAppTopApply_M98545
import R.RestrictCoordinateIdeal_M86799
import R.ExistsGeometricBoundOfGenerators_M86160
import R.AppTopCompApply_M67315
import R.ExistsGeometricBoundOfGenerators_M88175
import R.ExistsAlgebraicallyClosedLift_M73645
import R.SumVariablesAlgebraMap_M38714
import R.EtaleCoordinateChart_M97060
import R.CoordinateIdealSpanRestriction_M33473
import R.SmoothRestriction_M63863
import R.OpenLePreimageTop_M26590
import R.SmoothPullbackDifferentialIdeal_M29073
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace SchemeGeometry_7

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

private theorem presheaf_map_square {Z : Scheme.{u}} {A B C D : (Z.Opens)ᵒᵖ} (f : A ⟶ B)
    (g : B ⟶ C) (f' : A ⟶ D) (g' : D ⟶ C) (x : Z.presheaf.obj A) :
    (Z.presheaf.map g).hom ((Z.presheaf.map f).hom x)
      = (Z.presheaf.map g').hom ((Z.presheaf.map f').hom x) := by
  have h1 : (Z.presheaf.map g).hom ((Z.presheaf.map f).hom x)
      = (Z.presheaf.map (f ≫ g)).hom x := by
    rw [Functor.map_comp]; rfl
  have h2 : (Z.presheaf.map g').hom ((Z.presheaf.map f').hom x)
      = (Z.presheaf.map (f' ≫ g')).hom x := by
    rw [Functor.map_comp]; rfl
  have h3 : Z.presheaf.map (f ≫ g) = Z.presheaf.map (f' ≫ g') := by
    apply Scheme.presheaf_map_congr_2
  rw [h1, h2, h3]

private theorem top_iso_hom_inv_apply {Z : Scheme.{u}} (V : Z.Opens) (x : Γ(Z, V)) :
    V.topIso.hom.hom (V.topIso.inv.hom x) = x :=
  V.topIso.commRingCatIsoToRingEquiv.right_inv x

private theorem open_inclusion_sections_eq_top_iso_inv {Z : Scheme.{u}} (V : Z.Opens) :
    V.ι.appLE V ⊤ (by simp) = V.topIso.inv := by
  simp
  apply Scheme.presheaf_map_congr_2

private theorem app_le_eq_restrict_comp (f : Y ⟶ X) {U W : X.Opens} {V : Y.Opens} (hWU : W ≤ U)
    (e : V ≤ f ⁻¹ᵁ W) (hVU : V ≤ f ⁻¹ᵁ U) :
    f.appLE U V hVU = X.presheaf.map (homOfLE hWU).op ≫ f.appLE W V e := by
  rw [Scheme.Hom.map_appLE]

private theorem etale_comp_ring_equiv_1 {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : B →+* C) (e : A ≃+* B) (hf : f.Etale) : (f.comp e.toRingHom).Etale :=
  RingHom.Etale.respectsIso.2 f e hf

private def ulift_fin_add_equiv_1 (m d : ℕ) :
    ULift.{u} (Fin (m + d)) ≃ ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d) :=
  Equiv.ulift.trans (finSumFinEquiv.symm.trans (Equiv.sumCongr Equiv.ulift.symm Equiv.ulift.symm))

private theorem split_fin_cast_add (m d : ℕ) (j : Fin m) :
    ulift_fin_add_equiv_1 m d (ULift.up (Fin.castAdd d j)) = Sum.inl (ULift.up j) := by
  simp [ulift_fin_add_equiv_1]

private theorem etale_of_formally_etale_finite_presentation {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (h1 : @Algebra.FormallyEtale A B _ _ f.toAlgebra)
    (h2 : @Algebra.FinitePresentation A B _ _ f.toAlgebra) : f.Etale :=
  @Algebra.Etale.mk A B _ _ f.toAlgebra h1 h2

private theorem eq_top_of_map_eq_top_of_retraction {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (g : B →+* A) (hgf : ∀ x, g (f x) = x) (I : Ideal A) (hI : Ideal.map f I = ⊤) : I = ⊤ := by
  have h2 : Ideal.map g (Ideal.map f I) = I := by
    rw [Ideal.map_map]
    have hc : g.comp f = RingHom.id A := RingHom.ext hgf
    rw [hc, Ideal.map_id]
  rw [hI, Ideal.map_top] at h2
  exact h2.symm

private theorem restrict_eq_top_of_ideal_eq_top {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) (D : Z.IdealSheafData) (hD : D.ideal ⟨V, hV⟩ = ⊤) :
    restrict_ideal_sheaf D V = ⊤ := by
  have : IsAffine V.toScheme := hV
  have e1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by simp
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [restrict_ideal_sheaf_eq_comap_1,
    Scheme.IdealSheafData.comap_ideal_affine D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ e1,
    hD, Ideal.map_top]
  simp

private theorem ideal_eq_top_of_restrict_eq_top_1 {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) (D : Z.IdealSheafData) (hD : restrict_ideal_sheaf D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have : IsAffine V.toScheme := hV
  have e1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by simp
  have h1 : Ideal.map (V.ι.appLE V ⊤ e1).hom (D.ideal ⟨V, hV⟩) = ⊤ := by
    rw [← Scheme.IdealSheafData.comap_ideal_affine D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ e1, ← restrict_ideal_sheaf_eq_comap_1, hD]
    simp
  rw [open_inclusion_sections_eq_top_iso_inv] at h1
  exact eq_top_of_map_eq_top_of_retraction _ V.topIso.hom.hom (top_iso_hom_inv_apply V) _ h1

private theorem finite_type_sections_affine_open (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X)
    [Smooth h] {V : Y.Opens} (hV : IsAffineOpen V) :
    @Algebra.FiniteType k Γ(Y, V) _ _ (sections_algebra k (h ≫ p) V) :=
  @finite_type_affine_sections k _ Y (h ≫ p) _ ⟨V, hV⟩ (sections_algebra k (h ≫ p) V)
    (algebra_map_sections_eq k (h ≫ p) V)

private theorem smooth_chart_lift (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X) [Smooth h]
    {W : X.Opens} (hW : IsAffineOpen W) {m : ℕ} (bounded_projection_weight : EtaleCoordinateChart p W m)
    {V : Y.Opens} (hV : IsAffineOpen V) (e : V ≤ h ⁻¹ᵁ W) {d : ℕ}
    (g : V.toScheme ⟶ AffineSpace (ULift.{u} (Fin d)) W.toScheme) (h_loc_2252 : Etale g)
    (hg : g ≫ (AffineSpace (ULift.{u} (Fin d)) W.toScheme ↘ W.toScheme) = h.resLE W V e) :
    ∃ ψ : MvPolynomial (ULift.{u} (Fin (m + d))) k →+* Γ(Y, V),
      ψ.Etale ∧ (∀ a : k, ψ (MvPolynomial.C a) = base_to_sections_map_1 k (h ≫ p) V a) ∧
        ∀ j : Fin m, ψ (MvPolynomial.X (ULift.up (Fin.castAdd d j)))
          = (h.appLE W V e).hom (bounded_projection_weight.exists_geometric_bound_of_generators j) := by
  have := h_loc_2252
  let _ : Algebra k Γ(X, W) := sections_algebra k p W
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, W) := bounded_projection_weight.algebra
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, W) := bounded_projection_weight.etale_chart_is_scalar_tower
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, W) :=
    bounded_projection_weight.formally_etale_of_affine_chart hW
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) Γ(Y, V) := affine_coordinate_algebra hW g
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) Γ(Y, V) :=
    etale_chart_sections_1 hW hV g
  set χ : MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k →+* Γ(Y, V) :=
    (affine_coordinate_hom hW g).comp
      (PolynomialGeometry.eval_left_variables k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)).toRingHom
    with h_arg_2246
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) Γ(Y, V) := χ.toAlgebra
  let _ := PolynomialGeometry.sum_variables_algebra_2 k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)
  have : IsScalarTower (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k)
      (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) Γ(Y, V) :=
    IsScalarTower.of_algebraMap_eq (fun x => by
      rw [PolynomialGeometry.sum_variables_algebra_map]
      rfl)
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k)
      Γ(Y, V) :=
    PolynomialGeometry.formally_etale_polynomial_tower k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)
      Γ(Y, V)
  have h_loc_15696 : ∀ a : k, χ (MvPolynomial.C a) = base_to_sections_map_1 k (h ≫ p) V a := by
    intro a
    have hc := (PolynomialGeometry.eval_left_variables k (ULift.{u} (Fin m)) (ULift.{u} (Fin d))
      Γ(X, W)).commutes a
    rw [MvPolynomial.algebraMap_eq] at hc
    have h1 : PolynomialGeometry.eval_left_variables k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)
        (MvPolynomial.C a) = MvPolynomial.C (base_to_sections_map_1 k p W a) := by
      rw [hc, MvPolynomial.algebraMap_apply, algebra_map_sections_eq]
    rw [h_arg_2246]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [h1, polynomial_section_map_const hW h e g hg, map_base_section]
  have h_loc_23846 : ∀ j : Fin m, χ (MvPolynomial.X (Sum.inl (ULift.up j)))
      = (h.appLE W V e).hom (bounded_projection_weight.exists_geometric_bound_of_generators j) := by
    intro j
    have h1 : PolynomialGeometry.eval_left_variables k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)
        (MvPolynomial.X (Sum.inl (ULift.up j)))
        = MvPolynomial.C (PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u} (Fin m)) Γ(X, W)
            (ULift.up j)) := by
      rw [← PolynomialGeometry.sum_variables_algebra_map]
      exact PolynomialGeometry.algebra_map_left_variable k (ULift.{u} (Fin m)) (ULift.{u} (Fin d))
        Γ(X, W) (ULift.up j)
    rw [h_arg_2246]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [h1, bounded_projection_weight.etale_coordinate_ulift j, polynomial_section_map_const hW h e g hg]
  let _ : Algebra k Γ(Y, V) := sections_algebra k (h ≫ p) V
  have : Algebra.FiniteType k Γ(Y, V) := finite_type_sections_affine_open p h hV
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) Γ(Y, V) :=
    IsScalarTower.of_algebraMap_eq (fun a => by
      rw [algebra_map_sections_eq, MvPolynomial.algebraMap_eq]
      exact (h_loc_15696 a).symm)
  have : Algebra.FiniteType (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) Γ(Y, V) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k
      (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) Γ(Y, V)
  have : IsNoetherianRing (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) :=
    inferInstance
  have : Algebra.FinitePresentation (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k)
      Γ(Y, V) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have h_loc_1443 : χ.Etale := etale_of_formally_etale_finite_presentation χ inferInstance inferInstance
  refine ⟨χ.comp (MvPolynomial.renameEquiv k (ulift_fin_add_equiv_1 m d)).toRingEquiv.toRingHom,
    etale_comp_ring_equiv_1 χ (MvPolynomial.renameEquiv k (ulift_fin_add_equiv_1 m d)).toRingEquiv h_loc_1443,
    ?_, ?_⟩
  · intro a
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      AlgEquiv.coe_ringEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
    exact h_loc_15696 a
  · intro j
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      AlgEquiv.coe_ringEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    rw [split_fin_cast_add]
    exact h_loc_23846 j

private theorem exists_extended_etale_chart (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X)
    [Smooth h] {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m) (y : Y) (hy : h.base y ∈ U) :
    ∃ (V : Y.Opens) (d : ℕ) (c' : EtaleCoordinateChart (h ≫ p) V (m + d)) (hVU : V ≤ h ⁻¹ᵁ U),
      IsAffineOpen V ∧ y ∈ V ∧
      (∀ j : Fin m, c'.exists_geometric_bound_of_generators (Fin.castAdd d j) = (h.appLE U V hVU).hom (c.exists_geometric_bound_of_generators j)) ∧
      (∀ D : X.IdealSheafData, restrict_ideal_sheaf D U = ⊤ → restrict_ideal_sheaf (D.comap h) V = ⊤) ∧
      (∀ (D : X.IdealSheafData) (S : Finset (Fin m)), restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 S →
        restrict_ideal_sheaf (D.comap h) V = c'.coordinate_stratum_ideal_1 (S.map (Fin.castAddEmb d))) := by
  obtain ⟨W, V, d, e, hW, hV, hyV, hWU, -, g, h_loc_2252, mem_bot_of_is_algebraic⟩ :=
    absolute_value_condition_12.exists_affine_chart_at_point h y U hy ⊤ (by trivial)
  obtain ⟨ψ, h_arg_595, h_loc_5758, h_loc_18362⟩ := smooth_chart_lift p h hW (c.exists_algebraically_closed_lift hWU) hV e g h_loc_2252 mem_bot_of_is_algebraic
  have hVU : V ≤ h ⁻¹ᵁ U := fun z hz => hWU (e hz)
  set v : ULift.{u} (Fin (m + d)) → Γ(V.toScheme, ⊤) :=
    fun i => V.topIso.inv.hom (ψ (MvPolynomial.X i)) with h_arg_12360
  have h_mem_1411 : Etale (AffineSpace.homOfVector (V.ι ≫ (h ≫ p)) v) :=
    polynomial_hom_of_coefficients (h ≫ p) hV ψ h_loc_5758 h_arg_595
      (y := fun i => ψ (MvPolynomial.X i)) (hX := fun _ => rfl)
  have h_loc_13901 : ∀ j : Fin m,
      (EtaleCoordinateChart.etale_chart_of_vector (h ≫ p) V v h_mem_1411).exists_geometric_bound_of_generators (Fin.castAdd d j)
        = ψ (MvPolynomial.X (ULift.up (Fin.castAdd d j))) := by
    intro j
    rw [EtaleCoordinateChart.chart_coordinate_eq_pullback, EtaleCoordinateChart.etale_chart_of_vector_map,
      show (AffineSpace.homOfVector (V.ι ≫ (h ≫ p)) v).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up (Fin.castAdd d j)))
          = v (ULift.up (Fin.castAdd d j)) from
        AffineSpace.homOfVector_appTop_coord _ _ _]
    rw [h_arg_12360]
    exact top_iso_hom_inv_apply V _
  refine ⟨V, d, EtaleCoordinateChart.etale_chart_of_vector (h ≫ p) V v h_mem_1411, hVU, hV, hyV, ?_, ?_, ?_⟩
  · intro j
    refine (h_loc_13901 j).trans ((h_loc_18362 j).trans ?_)
    rw [EtaleCoordinateChart.restricted_chart_coordinate_1 c hWU j]
    have h5 := congrArg (fun φ : Γ(X, U) ⟶ Γ(Y, V) => φ.hom (c.exists_geometric_bound_of_generators j))
      (app_le_eq_restrict_comp h hWU e hVU)
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h5
    exact h5.symm
  · intro D hD
    have h1 : restrict_ideal_sheaf D W = ⊤ := restrict_eq_top_of_le D hWU hD
    have h2 : D.ideal ⟨W, hW⟩ = ⊤ := ideal_eq_top_of_restrict_eq_top_1 hW D h1
    have h3 : (D.comap h).ideal ⟨V, hV⟩ = ⊤ := by
      rw [Scheme.IdealSheafData.comap_ideal_affine D h ⟨W, hW⟩ ⟨V, hV⟩ e, h2, Ideal.map_top]
    exact restrict_eq_top_of_ideal_eq_top hV (D.comap h) h3
  · intro D S hD
    have h1 : restrict_ideal_sheaf D W = (c.exists_algebraically_closed_lift hWU).coordinate_stratum_ideal_1 S :=
      restrict_coordinate_ideal hWU c D S hD
    have h2 : D.ideal ⟨W, hW⟩
        = Ideal.span ((c.exists_algebraically_closed_lift hWU).exists_geometric_bound_of_generators '' (S : Set (Fin m))) :=
      EtaleCoordinateChart.ideal_eq_span_coordinates (c.exists_algebraically_closed_lift hWU) hW D S h1
    apply coordinate_ideal_span_restriction hV
    rw [Scheme.IdealSheafData.comap_ideal_affine D h ⟨W, hW⟩ ⟨V, hV⟩ e, h2, Ideal.map_span]
    congr 1
    rw [Finset.coe_map, Set.image_image, Set.image_image]
    have h_loc_5482 : ∀ i : Fin m, (h.appLE W V e).hom ((c.exists_algebraically_closed_lift hWU).exists_geometric_bound_of_generators i)
        = (EtaleCoordinateChart.etale_chart_of_vector (h ≫ p) V v h_mem_1411).exists_geometric_bound_of_generators (Fin.castAddEmb d i) := by
      intro i
      rw [Fin.castAddEmb_apply]
      exact ((h_loc_13901 i).trans (h_loc_18362 i)).symm
    exact Set.image_congr (fun i _ => h_loc_5482 i)

theorem exists_etale_chart_extension_1 (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    (h : Y ⟶ X) [Smooth h] {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m) (y : Y)
    (hy : h.base y ∈ U) :
    ∃ (V : Y.Opens) (hVU : V ≤ h ⁻¹ᵁ U) (d : ℕ) (c' : EtaleCoordinateChart (h ≫ p) V (m + d)),
      IsAffineOpen V ∧ y ∈ V ∧
        ∀ j : Fin m,
          c'.exists_geometric_bound_of_generators (Fin.castAdd d j) = (h.appLE U V hVU).hom (c.exists_geometric_bound_of_generators j) := by
  obtain ⟨V, d, c', hVU, hV, hyV, h_loc_18213, -, -⟩ := exists_extended_etale_chart p h c y hy
  exact ⟨V, hVU, d, c', hV, hyV, h_loc_18213⟩

theorem boundary_member_comap (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    (h : Y ⟶ X) [Smooth h] (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    ideal_sheaf_over_field_condition (h ≫ p) (D.comap h) := by
  obtain ⟨i, hi, h_loc_24041⟩ := List.mem_iff_getElem.1 hD
  refine field_condition_of_coordinate_stratum (D.comap h) ?_
  intro y
  obtain ⟨U, hxU, m, c, a, _, hnone, hsome⟩ := ((boundary_condition_iff p E).1 hE).2 (h.base y)
  obtain ⟨V, d, c', _, _, hyV, _, htop, h_arg_1635⟩ := exists_extended_etale_chart p h c y hxU
  refine ⟨V, hyV, m + d, c', ?_⟩
  cases hai : a i with
  | none =>
      left
      have h1 := hnone i hi hai
      rw [h_loc_24041] at h1
      exact htop D h1
  | some t =>
      right
      refine ⟨Fin.castAdd d t, ?_⟩
      have h1 := hsome i hi t hai
      rw [h_loc_24041] at h1
      have h2 := h_arg_1635 D {t} h1
      rw [Finset.map_singleton, Fin.castAddEmb_apply] at h2
      exact h2

private theorem coordinate_assignment_injective (p : X ⟶ Spec (CommRingCat.of k)) (h : Y ⟶ X)
    (E : List X.IdealSheafData) {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (a : ℕ → Option (Fin m))
    (hinj : ∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j)
    (hnone : ∀ (i : ℕ) (hi : i < E.length), a i = none → restrict_ideal_sheaf E[i] U = ⊤)
    (hsome : ∀ (i : ℕ) (hi : i < E.length) (t : Fin m), a i = some t →
      restrict_ideal_sheaf E[i] U = c.coordinate_stratum_ideal_1 {t})
    {V : Y.Opens} {d : ℕ} (c' : EtaleCoordinateChart (h ≫ p) V (m + d))
    (htop : ∀ D : X.IdealSheafData, restrict_ideal_sheaf D U = ⊤ → restrict_ideal_sheaf (D.comap h) V = ⊤)
    (h_arg_1635 : ∀ (D : X.IdealSheafData) (S : Finset (Fin m)), restrict_ideal_sheaf D U = c.coordinate_stratum_ideal_1 S →
      restrict_ideal_sheaf (D.comap h) V = c'.coordinate_stratum_ideal_1 (S.map (Fin.castAddEmb d))) :
    (∀ i < (E.map (fun D => D.comap h)).length, ∀ j < (E.map (fun D => D.comap h)).length,
        ∀ t : Fin (m + d), Option.map (Fin.castAdd d) (a i) = some t →
          Option.map (Fin.castAdd d) (a j) = some t → i = j) ∧
      (∀ (i : ℕ) (hi : i < (E.map (fun D => D.comap h)).length),
          Option.map (Fin.castAdd d) (a i) = none →
          restrict_ideal_sheaf (E.map (fun D => D.comap h))[i] V = ⊤) ∧
      (∀ (i : ℕ) (hi : i < (E.map (fun D => D.comap h)).length) (t : Fin (m + d)),
          Option.map (Fin.castAdd d) (a i) = some t →
          restrict_ideal_sheaf (E.map (fun D => D.comap h))[i] V = c'.coordinate_stratum_ideal_1 {t}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj t h1 h2
    have hi' : i < E.length := by simpa using hi
    have hj' : j < E.length := by simpa using hj
    cases hai : a i with
    | none => rw [hai] at h1; simp at h1
    | some t₁ =>
      cases haj : a j with
      | none => rw [haj] at h2; simp at h2
      | some t₂ =>
        rw [hai] at h1
        rw [haj] at h2
        have e1 : Fin.castAdd d t₁ = t := Option.some.inj h1
        have e2 : Fin.castAdd d t₂ = t := Option.some.inj h2
        have ht : t₁ = t₂ := (Fin.castAddEmb d).injective (by
          rw [Fin.castAddEmb_apply, Fin.castAddEmb_apply, e1, e2])
        exact hinj i hi' j hj' t₁ hai (by rw [haj, ht])
  · intro i hi hni
    have hi' : i < E.length := by simpa using hi
    have hgi : (E.map (fun D => D.comap h))[i]'hi = (E[i]'hi').comap h := by simp
    rw [hgi]
    cases hai : a i with
    | none => exact htop _ (hnone i hi' hai)
    | some _ => rw [hai] at hni; simp at hni
  · intro i hi t h1
    have hi' : i < E.length := by simpa using hi
    have hgi : (E.map (fun D => D.comap h))[i]'hi = (E[i]'hi').comap h := by simp
    rw [hgi]
    cases hai : a i with
    | none => rw [hai] at h1; simp at h1
    | some t₁ =>
      rw [hai] at h1
      have e1 : Fin.castAdd d t₁ = t := Option.some.inj h1
      have h2 := h_arg_1635 _ {t₁} (hsome i hi' t₁ hai)
      rw [Finset.map_singleton, Fin.castAddEmb_apply, e1] at h2
      exact h2

theorem boundary_list_comap (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X) [Smooth h]
    (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E) :
    ideal_sheaves_over_field (h ≫ p) (E.map (fun D => D.comap h)) := by
  rw [boundary_condition_iff]
  refine ⟨?_, ?_⟩
  · intro D hD
    rw [List.mem_map] at hD
    obtain ⟨D₀, h_loc_8654, rfl⟩ := hD
    exact boundary_member_comap p h E hE D₀ h_loc_8654
  · intro y
    obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := ((boundary_condition_iff p E).1 hE).2 (h.base y)
    obtain ⟨V, d, c', _, _, hyV, _, htop, h_arg_1635⟩ := exists_extended_etale_chart p h c y hxU
    have hL := coordinate_assignment_injective p h E c a hinj hnone hsome c' htop h_arg_1635
    exact ⟨V, hyV, m + d, c', fun i => Option.map (Fin.castAdd d) (a i),
      hL.1, hL.2.1, hL.2.2⟩

theorem singleton_boundary_comap (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    (h : Y ⟶ X) [Smooth h] (H : X.IdealSheafData) (hH : ideal_sheaves_over_field p [H]) :
    ideal_sheaves_over_field (h ≫ p) [H.comap h] := by
  have hcomp := boundary_list_comap p h [H] hH
  rw [List.map_cons, List.map_nil] at hcomp
  exact hcomp

private theorem mem_support_of_mem_comap_support (f : Y ⟶ X) (I : X.IdealSheafData) (y : Y)
    (hy : y ∈ (I.comap f).support) : f.base y ∈ I.support := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at hy
  exact hy

theorem ideal_condition_smooth_pullback (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X) [Smooth h]
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (int_109 : boundary_resolution_condition p Z E) :
    boundary_resolution_condition (h ≫ p) (Z.comap h) (E.map (fun D => D.comap h)) := by
  intro y hy
  have h_loc_21712 : h.base y ∈ Z.support := mem_support_of_mem_comap_support h Z y hy
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, hZU⟩ := int_109 (h.base y) h_loc_21712
  obtain ⟨V, d, c', _, _, hyV, _, htop, h_arg_1635⟩ := exists_extended_etale_chart p h c y hxU
  have hL := coordinate_assignment_injective p h E c a hinj hnone hsome c' htop h_arg_1635
  exact ⟨V, hyV, m + d, c', fun i => Option.map (Fin.castAdd d) (a i), S.map (Fin.castAddEmb d),
    hL.1, hL.2.1, hL.2.2, h_arg_1635 Z S hZU⟩

end SchemeGeometry_7
