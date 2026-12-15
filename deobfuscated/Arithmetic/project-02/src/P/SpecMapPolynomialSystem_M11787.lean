import P.PrimeRetractionAlgebraMap_M05289
import P.GaloisRestrictionProperties_M19316

noncomputable section

open CategoryTheory AlgebraicGeometry w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.Log_1.SchemePrimeIdeals

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem generic_point_specializes (A : Subalgebra k K) (q : PrimeSpectrum A) :
    (Spec.map (CommRingCat.ofHom A.val.toRingHom)).base (universal_witt_vectors K) ⤳ q := by
  refine (PrimeSpectrum.le_iff_specializes (R := A) _ q).mp ?_
  intro a ha
  have ha' : A.val.toRingHom a ∈ IsLocalRing.maximalIdeal K := ha
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not] at ha'
  have : a = 0 := Subtype.ext ha'
  rw [this]
  exact q.asIdeal.zero_mem

theorem spec_map_polynomial_system (A : Subalgebra k K) :
    polynomial_system_point_condition (Spec.map (CommRingCat.ofHom A.val.toRingHom)) :=
  fun q => generic_point_specializes A q

theorem injective_stalk_specializes {X : Scheme.{0}} [IsIntegral X] {x y : X} (h : y ⤳ x) :
    Function.Injective (X.presheaf.stalkSpecializes h).hom := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  obtain ⟨U, hxU, a, rfl⟩ := X.presheaf.exists_germ_eq s
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes] at hs
  have ha : a = 0 :=
    germ_injective_of_isIntegral X y (h.mem_open U.isOpen hxU) (by rw [hs, map_zero])
  rw [ha, map_zero]

theorem closure_generic_image_eq_univ {X : Scheme.{0}} {η : Spec (CommRingCat.of K) ⟶ X}
    (hη : polynomial_system_point_condition η) : closure {η.base (universal_witt_vectors K)} = (Set.univ : Set X) :=
  Set.eq_univ_of_forall fun x => specializes_iff_mem_closure.mp (hη x)

theorem localization_map_algebra_map (y : K) :
    localization_to_field_1 (algebraMap K (Localization.AtPrime (universal_witt_vectors K).asIdeal) y) = y :=
  IsLocalization.lift_eq _ _

theorem stalk_to_generic_field_spec_map (A : Subalgebra k K) (q : PrimeSpectrum A)
    (s : (Spec (CommRingCat.of A)).presheaf.stalk q) :
    localization_to_field A q ((Spec.stalkIso (CommRingCat.of A) q).hom s) =
      stalk_to_generic_field (Spec.map (CommRingCat.ofHom A.val.toRingHom)) (spec_map_polynomial_system A) q s := by
  suffices H : localization_to_field A q = (stalk_to_generic_field (Spec.map (CommRingCat.ofHom A.val.toRingHom))
      (spec_map_polynomial_system A) q).comp (Spec.stalkIso (CommRingCat.of A) q).inv.hom by
    rw [H, RingHom.comp_apply, ← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
  refine IsLocalization.ringHom_ext q.asIdeal.primeCompl (RingHom.ext fun a => ?_)
  rw [RingHom.comp_apply, prime_retraction_algebra_map, RingHom.comp_apply, RingHom.comp_apply]
  set φ := CommRingCat.ofHom A.val.toRingHom
  set u := (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a
  have h1 : (Spec.stalkIso (CommRingCat.of A) q).inv.hom (algebraMap A _ a) =
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial).hom u :=
    congrArg (fun g => g.hom a) (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of A) (x := q))
  have h2 : ((Spec (CommRingCat.of A)).presheaf.stalkSpecializes (spec_map_polynomial_system A q)).hom
      (((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial).hom u) =
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ ((Spec.map φ).base (universal_witt_vectors K)) trivial).hom u :=
    congrArg (fun g => g.hom u)
      (TopCat.Presheaf.germ_stalkSpecializes (Spec (CommRingCat.of A)).presheaf (U := ⊤)
        (show q ∈ (⊤ : (Spec (CommRingCat.of A)).Opens) from trivial) (spec_map_polynomial_system A q))
  have h3 := Scheme.localRingHom_comp_stalkIso_apply φ (universal_witt_vectors K)
    (((Spec (CommRingCat.of A)).presheaf.germ ⊤ ((Spec.map φ).base (universal_witt_vectors K)) trivial).hom u)
  have h4 : (Spec.stalkIso (CommRingCat.of A) (PrimeSpectrum.comap φ.hom (universal_witt_vectors K))).hom
      (((Spec (CommRingCat.of A)).presheaf.germ ⊤ ((Spec.map φ).base (universal_witt_vectors K)) trivial).hom u) =
      algebraMap A _ ((Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom u) :=
    congrArg (fun g => g.hom u) (Spec.germ_stalkMapIso_hom (R := CommRingCat.of A)
      (x := PrimeSpectrum.comap φ.hom (universal_witt_vectors K)))
  have h5 : (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom u = a :=
    congrArg (fun g => g.hom a) (Scheme.ΓSpecIso (CommRingCat.of A)).inv_hom_id
  change (a : K) = localization_to_field_1 ((Spec.stalkIso (CommRingCat.of K) (universal_witt_vectors K)).hom.hom
    (((Spec.map φ).stalkMap (universal_witt_vectors K)).hom
      (((Spec (CommRingCat.of A)).presheaf.stalkSpecializes (spec_map_polynomial_system A q)).hom
        ((Spec.stalkIso (CommRingCat.of A) q).inv.hom (algebraMap A _ a)))))
  erw [h1, h2, ← h3, Iso.inv_hom_id_apply, h4, h5, Localization.localRingHom_to_map]
  exact (localization_map_algebra_map _).symm

theorem polynomial_condition_of_fiber {Y : ProjectiveImageCriterion k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)) ⟶ X}
    (hι : chart_morphism_condition Y f η ι) : polynomial_system_point_condition η := by
  obtain ⟨hb, hcov, -⟩ := hι
  intro x
  obtain ⟨b, q, rfl⟩ := hcov x
  rw [← (hb b).2.2, Scheme.Hom.comp_apply]
  exact (ι b).base.hom.map_specializes (generic_point_specializes (Y.exists_chart_for_parameter_fiber b) q)

theorem integral_of_chart_condition {Y : ProjectiveImageCriterion k K} {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X}
    {ι : ∀ b, Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)) ⟶ X} (hι : chart_morphism_condition Y f η ι) : IsIntegral X := by
  have hgen := polynomial_condition_of_fiber hι
  obtain ⟨-, -, h_loc_10644, -⟩ := ReducedSchemes.galois_restriction_properties (Y := Y) (f := f) ⟨ι, η, hι⟩
  have : IrreducibleSpace X := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← closure_generic_image_eq_univ hgen]
    exact isIrreducible_singleton.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced X

theorem stalk_to_generic_injective {X : Scheme.{0}} [IsIntegral X] (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : polynomial_system_point_condition η) (x : X) : Function.Injective (stalk_to_generic_field η hη x) := by
  have h_loc_7392 : IsField (X.presheaf.stalk (η.base (universal_witt_vectors K))) :=
    isField_stalk_of_closure_mem_irreducibleComponents X _ (by
      simp [closure_generic_image_eq_univ hη, irreducibleComponents_eq_singleton])
  let _ := h_loc_7392.toField
  have h1 : Function.Injective
      (localization_to_field_1.comp (η.stalkMap (universal_witt_vectors K) ≫ (Spec.stalkIso _ _).hom).hom) :=
    RingHom.injective _
  exact h1.comp (injective_stalk_specializes (hη x))

theorem stalk_map_generic_compatibility {X X' : Scheme.{0}} (π : X' ⟶ X) {η : Spec (CommRingCat.of K) ⟶ X}
    {η' : Spec (CommRingCat.of K) ⟶ X'} (hη : polynomial_system_point_condition η) (complex_coordinates : polynomial_system_point_condition η') (h : η' ≫ π = η)
    (x' : X') (r : X.presheaf.stalk (π.base x')) :
    stalk_to_generic_field η' complex_coordinates x' ((π.stalkMap x').hom r) = stalk_to_generic_field η hη (π.base x') r := by
  subst h
  have key : X.presheaf.stalkSpecializes (hη (π.base x')) ≫ (η' ≫ π).stalkMap (universal_witt_vectors K) =
      π.stalkMap x' ≫ X'.presheaf.stalkSpecializes (complex_coordinates x') ≫ η'.stalkMap (universal_witt_vectors K) := by
    rw [Scheme.Hom.stalkMap_comp, ← Category.assoc]
    exact (congrArg (· ≫ η'.stalkMap (universal_witt_vectors K))
      (Scheme.Hom.stalkSpecializes_stalkMap π _ _ (complex_coordinates x'))).trans (Category.assoc _ _ _)
  change localization_to_field_1 ((π.stalkMap x' ≫ X'.presheaf.stalkSpecializes (complex_coordinates x') ≫
      η'.stalkMap (universal_witt_vectors K) ≫ (Spec.stalkIso _ _).hom).hom r) =
    localization_to_field_1 ((X.presheaf.stalkSpecializes (hη (π.base x')) ≫ (η' ≫ π).stalkMap (universal_witt_vectors K) ≫
      (Spec.stalkIso _ _).hom).hom r)
  rw [← Category.assoc (X.presheaf.stalkSpecializes _), key]
  simp only [Category.assoc]

theorem generic_chart_comparison {Y : ProjectiveImageCriterion k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)) ⟶ X}
    (hι : chart_morphism_condition Y f η ι) (hη : polynomial_system_point_condition η) (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b))
    (x : X) (hx : (ι b).base q = x) : ∃ e : X.presheaf.stalk x ≃+* Localization.AtPrime q.asIdeal,
      ∀ r, localization_to_field (Y.exists_chart_for_parameter_fiber b) q (e r) = stalk_to_generic_field η hη x r := by
  subst hx
  obtain ⟨hb, -, -⟩ := hι
  have := (hb b).1
  have : IsIso ((ι b).stalkMap q) :=
    (fun y => (inferInstance : IsIso ((ι b).stalkMap y))) q
  refine ⟨(asIso ((ι b).stalkMap q) ≪≫
    Spec.stalkIso (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)) q).commRingCatIsoToRingEquiv, fun r => ?_⟩
  rw [← stalk_map_generic_compatibility (ι b) hη (spec_map_polynomial_system (Y.exists_chart_for_parameter_fiber b)) (hb b).2.2 q r]
  exact stalk_to_generic_field_spec_map (Y.exists_chart_for_parameter_fiber b) q _

end w_arith.Hyperbolic_1.Log_1.SchemePrimeIdeals
