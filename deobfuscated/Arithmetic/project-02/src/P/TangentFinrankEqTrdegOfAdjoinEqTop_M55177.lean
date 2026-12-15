import P.StalkFormallySmoothOfSmooth_M75719
import P.AnalyticPolynomialHypothesis_M10149
noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1.integer_integral_estimate
open CategoryTheory AlgebraicGeometry

theorem stalk_formally_smooth_of_app {X Y : Scheme.{0}} (f : X ⟶ Y) (x : X) (V : Y.Opens) (W : X.Opens) (hV : IsAffineOpen V)
    (hW : IsAffineOpen W) (hxV : f x ∈ V) (hxW : x ∈ W) (hWV : W ≤ f ⁻¹ᵁ V)
    (hs : (f.appLE V W hWV).hom.FormallySmooth) : (f.stalkMap x).hom.FormallySmooth := by
  let h_loc_16516 : W := ⟨x, hxW⟩
  let h_loc_14089 : V := ⟨f x, hxV⟩
  let R := Γ(Y, V)
  let B := Γ(X, W)
  let S := X.presheaf.stalk (h_loc_16516 : X)
  let LieRepresentationData := Y.presheaf.stalk (h_loc_14089 : Y)
  letI : Algebra R B := (f.appLE V W hWV).hom.toAlgebra
  letI : Algebra B S := (X.presheaf.germ W x hxW).hom.toAlgebra
  letI : Algebra R LieRepresentationData := (Y.presheaf.germ V (f x) hxV).hom.toAlgebra
  have : IsLocalization.AtPrime S (hW.primeIdealOf h_loc_16516).asIdeal := hW.isLocalization_stalk h_loc_16516
  have : IsLocalization.AtPrime LieRepresentationData (hV.primeIdealOf h_loc_14089).asIdeal := hV.isLocalization_stalk h_loc_14089
  letI : Algebra LieRepresentationData S := (f.stalkMap x).hom.toAlgebra
  letI : Algebra R S := ((algebraMap B S).comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower R LieRepresentationData S := IsScalarTower.of_algebraMap_eq (fun r => by
    change (X.presheaf.germ W x hxW).hom ((f.appLE V W hWV).hom r) =
      (f.stalkMap x).hom ((Y.presheaf.germ V (f x) hxV).hom r)
    rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply,
      TopCat.Presheaf.germ_res_apply])
  have : Algebra.FormallySmooth R B := hs
  have : Algebra.FormallySmooth B S := Algebra.FormallySmooth.of_isLocalization (hW.primeIdealOf h_loc_16516).asIdeal.primeCompl
  have : Algebra.FormallySmooth R S := Algebra.FormallySmooth.comp R B S
  exact Algebra.FormallySmooth.localization_base (hV.primeIdealOf h_loc_14089).asIdeal.primeCompl

theorem spec_stalk_formally_smooth (A E : Type) [CommRing A] [CommRing E] [Algebra A E] [Algebra.FormallySmooth A E]
    (p : Spec (.of E)) : (Spec.map (CommRingCat.ofHom (algebraMap A E))).stalkMap p |>.hom.FormallySmooth := by
  let s := Spec.map (CommRingCat.ofHom (algebraMap A E))
  refine stalk_formally_smooth_of_app s p ⊤ (s ⁻¹ᵁ ⊤) (isAffineOpen_top _) (isAffineOpen_top _) trivial trivial le_rfl ?_
  rw [Scheme.Hom.appLE_eq_app]
  have nat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap A E))
  have h2 : s.appTop = ((Scheme.ΓSpecIso (.of A)).hom ≫ CommRingCat.ofHom (algebraMap A E)) ≫
      (Scheme.ΓSpecIso (.of E)).inv := by
    rw [← nat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change (s.appTop).hom.FormallySmooth
  rw [h2, CommRingCat.hom_comp, RingHom.FormallySmooth.respectsIso.cancel_right_isIso, CommRingCat.hom_comp,
    RingHom.FormallySmooth.respectsIso.cancel_left_isIso, CommRingCat.hom_ofHom, RingHom.formallySmooth_algebraMap]
  infer_instance

theorem curve_lift_local_compatibility {E : Type} [Field E] (C : SmoothCurve_1 E) {𝒳 : Scheme.{0}} [IsIntegral 𝒳] (i : C.X ⟶ 𝒳)
    (e : 𝒳.functionField ≃+* C.field)
    (h_loc_18476 : ∀ U g h a, e (𝒳.presheaf.germ U _ g a) = exists_algebraically_closed_lift C i U h a)
    (hloc : ∀ x φ, e φ ∈ SmoothCurve_1.localRing_1 x ↔ φ ∈ SmoothCurve_1.localRing_1 (i x)) (x : C.X) :
    IsIso (i.stalkMap x) := by
  have key : ∀ s : 𝒳.presheaf.stalk (i x), algebraMap (C.X.presheaf.stalk x) C.field ((i.stalkMap x).hom s) =
      e (algebraMap _ 𝒳.functionField s) := by
    intro s
    obtain ⟨U, hx, t, rfl⟩ := TopCat.Presheaf.germ_exist 𝒳.presheaf s
    have h1 := congrArg (fun φ => φ.hom t) (Scheme.Hom.germ_stalkMap i U x hx)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
    show algebraMap (C.X.presheaf.stalk x) C.field ((i.stalkMap x).hom ((𝒳.presheaf.germ U (i x) hx).hom t)) =
      e (algebraMap _ 𝒳.functionField ((𝒳.presheaf.germ U (i x) hx).hom t))
    rw [h1, generic_germ_restriction]
    exact (generic_germ_restriction (X := C.X) (i ⁻¹ᵁ U) x hx _).trans
      (h_loc_18476 U (generic_point_mem_of_affine_cover U (i x) hx) (generic_point_mem_of_affine_cover (i ⁻¹ᵁ U) x hx) t).symm
  have hinj : Function.Injective (i.stalkMap x).hom := fun s s' h => by
    have := key s
    rw [h, key s'] at this
    exact IsFractionRing.injective _ 𝒳.functionField (e.injective this).symm
  have hsurj : Function.Surjective (i.stalkMap x).hom := fun s' => by
    have hm : e (e.symm (algebraMap _ C.field s')) ∈ SmoothCurve_1.localRing_1 x := by
      rw [RingEquiv.apply_symm_apply]; exact ⟨s', rfl⟩
    obtain ⟨t, ht⟩ := (hloc x _).mp hm
    refine ⟨t, IsFractionRing.injective _ C.field ?_⟩
    rw [key, ht, RingEquiv.apply_symm_apply]
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hinj, hsurj⟩

theorem tangent_finrank_eq_trdeg_of_adjoin_eq_top (hint : Integral) : analytic_polynomial_hypothesis_6 := by
  intro E A _ _ _ _ _ _ C _ _ 𝒳 f i hm y hy
  obtain ⟨hI, e, -, -, h_loc_18476, hloc, hrange⟩ := hint E A C 𝒳 f i hm
  obtain ⟨x, rfl⟩ := (hrange y).mpr hy
  have hiso : IsIso (i.stalkMap x) := curve_lift_local_compatibility C i e h_loc_18476 hloc x
  have : Smooth C.hom := SmoothOfRelativeDimension.smooth 1 C.hom
  have : Algebra.FormallySmooth A E := Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors A)
  have binary_cubic_covariant : (Scheme.Hom.stalkMap (C.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A E))) x).hom.FormallySmooth := by
    rw [Scheme.Hom.stalkMap_comp]
    exact RingHom.FormallySmooth.comp (spec_stalk_formally_smooth A E _) (stalk_formally_smooth_of_smooth C.hom x)
  have H2 : (Scheme.Hom.stalkMap (i ≫ f) x).hom.FormallySmooth := by
    rw [Scheme.Hom.stalkMap_congr_hom _ _ hm.fibre.w x]
    exact (RingHom.FormallySmooth.respectsIso.cancel_left_isIso _ _).mpr binary_cubic_covariant
  have H : ((i.stalkMap x).hom.comp (f.stalkMap (i x)).hom).FormallySmooth := by
    rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp]
    exact H2
  exact (RingHom.FormallySmooth.respectsIso.cancel_right_isIso _ _).mp H

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1.integer_integral_estimate
