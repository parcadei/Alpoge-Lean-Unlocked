import P.ValuationGrowthHypotheses_M42263

noncomputable section

namespace w_arith.SmoothCurve_1



section h_arg_4307

open CategoryTheory AlgebraicGeometry MeasureTheory Polynomial IntermediateField

variable {F : Type} [Field F] (C : SmoothCurve_1 F)

def constant_stalk_hom (x : C.X) : F →+* C.X.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫ C.X.presheaf.germ ⊤ x trivial).hom

lemma stalk_constant_to_function_field (x : C.X) (c : F) :
    algebraMap (C.X.presheaf.stalk x) C.field (constant_stalk_hom C x c) =
      algebraMap F C.field c := by
  have h : ((Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫ C.X.presheaf.germ ⊤ x trivial) ≫
      C.X.presheaf.stalkSpecializes ((genericPoint_spec C.X).specializes trivial) =
      (Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫
        C.X.presheaf.germ ⊤ (genericPoint C.X) trivial := by
    simp only [Category.assoc]
    congr 2
    exact TopCat.Presheaf.germ_stalkSpecializes _ _ _
  exact congrArg (fun f => f.hom c) h

lemma generic_stalk_algebra_map_eq_self_1 (a : C.X.presheaf.stalk (genericPoint C.X)) :
    @algebraMap _ C.field _ _ (stalkFunctionFieldAlgebra C.X (genericPoint C.X)) a = a := by
  change (C.X.presheaf.stalkSpecializes _).hom a = a
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

lemma spec_stalk_composite_app_top (x : C.X) (φ : C.X.presheaf.stalk x ⟶ CommRingCat.of ℂ) :
    ((Spec.map φ ≫ C.X.fromSpecStalk x) ≫ C.hom).appTop =
      C.hom.appTop ≫ C.X.presheaf.germ ⊤ x trivial ≫ φ ≫ (Scheme.ΓSpecIso _).inv := by
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop]
  have : (Spec (C.X.presheaf.stalk x)).presheaf.map (homOfLE (le_top (a := ⊤))).op = 𝟙 _ := by
    rw [← (Spec (C.X.presheaf.stalk x)).presheaf.map_id]; rfl
  simp only [Category.assoc]
  rw [Scheme.ΓSpecIso_inv_naturality, this, Category.id_comp]

lemma spec_map_comp_iff_ring_hom_comp (σ : F →+* ℂ) (x : C.X)
    (φ : C.X.presheaf.stalk x ⟶ CommRingCat.of ℂ) :
    (Spec.map φ ≫ C.X.fromSpecStalk x) ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ↔
      φ.hom.comp (constant_stalk_hom C x) = σ := by
  have grading_compatibility_of_conjugation : (Spec.map (CommRingCat.ofHom σ)).appTop =
      (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom σ ≫ (Scheme.ΓSpecIso _).inv := by
    rw [← Category.assoc, ← Scheme.ΓSpecIso_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  constructor
  · intro h
    have h2 := congrArg (fun f => f.appTop) h
    simp only [spec_stalk_composite_app_top, grading_compatibility_of_conjugation] at h2
    ext c
    have h3 := congrArg (fun f => ((Scheme.ΓSpecIso (.of F)).inv ≫ f ≫
      (Scheme.ΓSpecIso (.of ℂ)).hom).hom c) h2
    simpa [constant_stalk_hom] using h3
  · intro h
    apply ext_of_isAffine
    rw [spec_stalk_composite_app_top, grading_compatibility_of_conjugation]
    rw [← h]
    have e : CommRingCat.ofHom (φ.hom.comp (constant_stalk_hom C x)) =
        (Scheme.ΓSpecIso (.of F)).inv ≫
        C.hom.appTop ≫ C.X.presheaf.germ ⊤ x trivial ≫ φ := by
      ext c; rfl
    rw [e]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

lemma generic_point_of_transcendental_value (g : ValuationGrowthHypotheses) [NumberField F] (σ : F →+* ℂ) (x : C.X)
    (φ : C.X.presheaf.stalk x ⟶ CommRingCat.of ℂ) [IsLocalHom φ.hom]
    (hσ : φ.hom.comp (constant_stalk_hom C x) = σ) (t : C.field) (T : ℂ)
    (hT : ∀ p : F[X], p.eval₂ σ T = 0 → p = 0)
    (a : C.X.presheaf.stalk x) (ha : algebraMap _ C.field a = t) (h_loc_10277 : φ a = T) :
    x = genericPoint C.X := by
  have hunit : ∀ p : F[X], p ≠ 0 → IsUnit (p.eval₂ (constant_stalk_hom C x) a) := by
    intro p hp
    apply isUnit_of_map_unit φ.hom
    rw [Polynomial.hom_eval₂, hσ, h_loc_10277]
    exact IsUnit.mk0 _ (fun h => hp (hT p h))
  have exi_115 : ∀ p : F[X], algebraMap _ C.field (p.eval₂ (constant_stalk_hom C x) a) = aeval t p := by
    intro p
    rw [Polynomial.hom_eval₂, ha, aeval_def]
    congr 1
    ext c
    exact stalk_constant_to_function_field C x c
  have trace_bound_of_entry_bounds : Transcendental F t := by
    rintro ⟨p, hp, exists_ad_nilpotent_eigenvector_of_row_pairings⟩
    have h1 := (hunit p hp).map (algebraMap (C.X.presheaf.stalk x) C.field)
    rw [exi_115, exists_ad_nilpotent_eigenvector_of_row_pairings] at h1
    exact not_isUnit_zero h1
  obtain ⟨bounded_field_representation_one, e, he⟩ := g.dedekind_domain_data_1 F C
  have hfin : FiniteDimensional F⟮t⟯ C.field := (g.finite_index_condition_42 F C.field bounded_field_representation_one).1 t trace_bound_of_entry_bounds
  have hmem : ∀ y : C.field, (∃ b : C.X.presheaf.stalk x, algebraMap _ C.field b = y) →
      y ∈ (e x).1 := by
    intro y hy
    rw [← ValuationSubring.mem_toSubring, (he x).1]
    exact hy
  have hsub : ∀ y ∈ F⟮t⟯, y ∈ (e x).1 := by
    intro y hy
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff F y).1 hy
    by_cases hs : s = 0
    · simp [hs]
    · obtain ⟨u, hu⟩ := hunit s hs
      apply hmem
      refine ⟨r.eval₂ (constant_stalk_hom C x) a * ↑u⁻¹, ?_⟩
      rw [map_mul, exi_115, div_eq_mul_inv, map_units_inv, hu, exi_115]
  have htop : (e x).1 = ⊤ := by
    ext y
    simp only [ValuationSubring.mem_top, iff_true]
    have hint : IsIntegral F⟮t⟯ y := IsIntegral.of_finite F⟮t⟯ y
    let ψ : F⟮t⟯ →+* (e x).1 :=
      (algebraMap F⟮t⟯ C.field).codRestrict (e x).1 (fun z => hsub z z.2)
    have hW : IsIntegral (e x).1 y := by
      obtain ⟨p, projection_intertwines_matrix, hp⟩ := hint
      refine ⟨p.map ψ, projection_intertwines_matrix.map ψ, ?_⟩
      rw [eval₂_map]
      exact hp
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hW
    rw [← hw]
    exact w.2
  have h_mem_1482 : (e (genericPoint C.X)).1 = ⊤ := by
    by_contra h
    exact ((he _).2 h).2 rfl
  exact e.injective (Subtype.ext (htop.trans h_mem_1482.symm))

lemma field_hom_is_local_1 (K : Type) [Field K] (χ : K →+* ℂ) : IsLocalHom χ :=
  ⟨fun a h => isUnit_iff_ne_zero.2 (fun h0 => by simp [h0] at h)⟩

lemma generic_point_has_value
    (χ : C.X.presheaf.stalk (genericPoint C.X) ⟶ CommRingCat.of ℂ)
    [IsLocalHom χ.hom] (f : C.field) :
    has_value_at (Spec.map χ ≫ C.X.fromSpecStalk (genericPoint C.X)) f (χ f) := by
  obtain ⟨U, hU, u, hu⟩ := C.X.presheaf.exists_germ_eq f
  have exists_ad_nilpotent_eigenvector_of_row_pairings := congrArg Sigma.fst ((SpecToEquivOfLocalRing C.X (CommRingCat.of ℂ)).apply_symm_apply
    ⟨genericPoint C.X, χ, inferInstance⟩)
  refine ⟨C.X.presheaf.germ U _ ?_ u, ?_, ?_⟩
  · convert hU using 1
    exact exists_ad_nilpotent_eigenvector_of_row_pairings
  · change (C.X.presheaf.germ U _ _ ≫ C.X.presheaf.stalkSpecializes _).hom u = f
    rw [TopCat.Presheaf.germ_stalkSpecializes]
    exact hu
  · rw [← CommRingCat.comp_apply, Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk,
      CommRingCat.comp_apply, hu]

lemma spec_map_factors_through_generic_stalk (x : C.X) (φ : C.X.presheaf.stalk x ⟶ CommRingCat.of ℂ)
    (hx : x = genericPoint C.X) :
    ∃ χ : C.X.presheaf.stalk (genericPoint C.X) ⟶ CommRingCat.of ℂ,
      Spec.map φ ≫ C.X.fromSpecStalk x = Spec.map χ ≫ C.X.fromSpecStalk (genericPoint C.X) ∧
      ∀ a, φ a = χ (algebraMap _ C.field a) := by
  subst hx
  exact ⟨φ, rfl, fun a => by rw [generic_stalk_algebra_map_eq_self_1]⟩

lemma exists_complex_point_with_value (g : ValuationGrowthHypotheses) [NumberField F] (σ : F →+* ℂ) (m : ℕ)
    (s t : C.field) (T : ℂ)
    (hT : ∀ p : F[X], p.eval₂ σ T = 0 → p = 0) :
    ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × ℂ // q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
      has_value_at q.1 t T ∧ has_value_at q.1 s q.2}, ‖q.1.2‖ₑ ^ (2 / m : ℝ) =
    ∑' χ : {χ : ProjectiveCoordinateCover C.field σ // χ.1 t = T}, ‖χ.1.1 s‖ₑ ^ (2 / m : ℝ) := by
  have loc : ∀ χ : ProjectiveCoordinateCover C.field σ,
      IsLocalHom (CommRingCat.ofHom (R := C.field) χ.1 :
        C.X.presheaf.stalk (genericPoint C.X) ⟶ CommRingCat.of ℂ).hom :=
    fun χ => field_hom_is_local_1 C.field χ.1
  let f : {χ : ProjectiveCoordinateCover C.field σ // χ.1 t = T} → {q : (Spec (.of ℂ) ⟶ C.X) × ℂ //
      q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧ has_value_at q.1 t T ∧ has_value_at q.1 s q.2} :=
    fun χ => ⟨(Spec.map (CommRingCat.ofHom (R := C.field) χ.1.1 :
        C.X.presheaf.stalk (genericPoint C.X) ⟶ CommRingCat.of ℂ) ≫
          C.X.fromSpecStalk (genericPoint C.X), χ.1.1 s),
      (spec_map_comp_iff_ring_hom_comp C σ _ _).2 χ.1.2,
      by
        have := loc χ.1
        obtain ⟨χ, hχ⟩ := χ
        subst hχ
        exact generic_point_has_value C _ t,
      by have := loc χ.1; exact generic_point_has_value C _ s⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨χ₁, h₁⟩, _⟩ ⟨⟨χ₂, h₂⟩, _⟩ h
      have h1 := congrArg (fun q => q.1.1) h
      have h2 : (⟨genericPoint C.X, (CommRingCat.ofHom (R := C.field) χ₁ :
            C.X.presheaf.stalk (genericPoint C.X) ⟶ CommRingCat.of ℂ), loc ⟨χ₁, h₁⟩⟩ :
            Σ x, {f : C.X.presheaf.stalk x ⟶ CommRingCat.of ℂ // IsLocalHom f.hom}) =
          ⟨genericPoint C.X, (CommRingCat.ofHom (R := C.field) χ₂ :
            C.X.presheaf.stalk (genericPoint C.X) ⟶ CommRingCat.of ℂ), loc ⟨χ₂, h₂⟩⟩ :=
        (SpecToEquivOfLocalRing C.X (CommRingCat.of ℂ)).symm.injective h1
      simp only [Sigma.mk.inj_iff, heq_eq_eq, Subtype.mk.injEq, true_and] at h2
      have h3 : χ₁ = χ₂ := congrArg CommRingCat.Hom.hom h2
      subst h3
      rfl
    · rintro ⟨⟨q₀, c⟩, over_object, hvt, hvs⟩
      obtain ⟨a, ha, h_loc_10277⟩ := hvt
      obtain ⟨b, hb, hbc⟩ := hvs
      have hq := Scheme.Spec_stalkClosedPointTo_fromSpecStalk q₀
      have h_loc_23259 := over_object
      rw [← hq] at h_loc_23259
      have hx := generic_point_of_transcendental_value C g σ _ (Scheme.stalkClosedPointTo q₀)
        ((spec_map_comp_iff_ring_hom_comp C σ _ _).1 h_loc_23259)
        t T hT a ha h_loc_10277
      obtain ⟨χ, h_arg_12072, hχ⟩ := spec_map_factors_through_generic_stalk C _ (Scheme.stalkClosedPointTo q₀) hx
      rw [h_arg_12072] at h_loc_23259
      have h_loc_6245 := (spec_map_comp_iff_ring_hom_comp C σ _ _).1 h_loc_23259
      refine ⟨⟨⟨χ.hom, h_loc_6245⟩, ?_⟩, ?_⟩
      · change χ t = T
        rw [← ha, ← hχ, h_loc_10277]
      · apply Subtype.ext
        apply Prod.ext
        · exact h_arg_12072.symm.trans hq
        · change χ s = c
          rw [← hb, ← hχ, hbc]
  calc _ = ∑' χ : {χ : ProjectiveCoordinateCover C.field σ // χ.1 t = T},
        (fun q : {q : (Spec (.of ℂ) ⟶ C.X) × ℂ // q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
          has_value_at q.1 t T ∧ has_value_at q.1 s q.2} => ‖q.1.2‖ₑ ^ (2 / m : ℝ)) (f χ) :=
        (Equiv.tsum_eq (Equiv.ofBijective f hf) _).symm
    _ = _ := rfl

theorem number_field_of_valuation_growth (g : ValuationGrowthHypotheses) : absolute_value_comparison_3 := by
  intro F _ _ C σ m s t
  unfold SmoothCurve_1.paired_integrals_eq_diagonal embedding_pair_size
  apply lintegral_congr_ae
  have hA : {T : ℂ | ∃ p : F[X], p ≠ 0 ∧ p.eval₂ σ T = 0}.Countable := by
    refine (Algebraic.countable ℚ ℂ).mono ?_
    rintro T ⟨p, hp, hpT⟩
    let _ : Algebra F ℂ := σ.toAlgebra
    have : IsScalarTower ℚ F ℂ :=
      IsScalarTower.of_algebraMap_eq fun q => by simp [RingHom.algebraMap_toAlgebra]
    have h1 : IsAlgebraic F T := ⟨p, hp, hpT⟩
    exact h1.restrictScalars (R := ℚ)
  have hae : ∀ᵐ T ∂(volume : Measure ℂ), T ∉ {T : ℂ | ∃ p : F[X], p ≠ 0 ∧ p.eval₂ σ T = 0} :=
    measure_eq_zero_iff_ae_notMem.1 (hA.measure_zero volume)
  filter_upwards [hae] with T hT
  exact exists_complex_point_with_value C g σ m s t T (fun p hp => by_contra fun h => hT ⟨p, h, hp⟩)

end h_arg_4307

theorem core_reduction_condition : geometric_hypothesis_2 := by
  exact number_field_of_valuation_growth

end w_arith.SmoothCurve_1
