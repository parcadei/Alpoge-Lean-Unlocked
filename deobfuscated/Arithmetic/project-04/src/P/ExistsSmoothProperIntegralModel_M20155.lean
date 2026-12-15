import R.SchemeSectionProperty_M68094
import P.BombieriLangConjecture_M17540
import P.VariableMemProjectiveAlgebra_M61474

open CategoryTheory AlgebraicGeometry

namespace w_arith.V.SchemeSetting_1

private theorem germ_iso_commutes_with_restriction {X Y : Scheme.{0}} (π : Y ⟶ X) (y : Y) (x : X)
    (h : π y = x) [IsIso (π.stalkMap y)] :
    ∃ e : X.presheaf.stalk x ≅ Y.presheaf.stalk y, ∀ (U : X.Opens) (hx : x ∈ U),
      X.presheaf.germ U x hx ≫ e.hom =
        π.app U ≫ Y.presheaf.germ (π ⁻¹ᵁ U) y (show π y ∈ U from h ▸ hx) := by
  subst h
  exact ⟨asIso (π.stalkMap y), fun U hx => Scheme.Hom.germ_stalkMap π U y hx⟩

private theorem exists_smooth_proper_integral_model (k : Type) [Field k] [CharZero k] (X : Scheme.{0})
    (f : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X] [IsProper f] :
    ∃ (Z : Scheme.{0}) (g : Z ⟶ Spec (CommRingCat.of k)) (_ : IsIntegral Z), Smooth g ∧
      IsProper g ∧ letI := function_field_algebra f; letI := function_field_algebra g;
        Nonempty (Z.functionField ≃ₐ[k] X.functionField) := by
  obtain ⟨Y, π, eval2_smul_of_is_homogeneous, h_loc_758, hiso, h_loc_17519⟩ :=
    SchemeGeometry_7.geometric_criterion_of_scheme_criteria.{0} k X f
  have hgen : genericPoint X ∈ f.smoothLocus := f.genericPoint_mem_smoothLocus_of_perfectField
  have h_loc_10644 : IsReduced Y := SchemeGeometry_7.is_reduced_of_smooth_over_field (π ≫ f) eval2_smul_of_is_homogeneous
  set S := f.smoothLocus
  have hS : IrreducibleSpace S :=
    Subtype.irreducibleSpace ⟨⟨_, hgen⟩,
      (IrreducibleSpace.isIrreducible_univ X).isPreirreducible.open_subset S.isOpen
        (Set.subset_univ _)⟩
  have hV : IrreducibleSpace (π ⁻¹ᵁ S) :=
    (asIso (π ∣_ S)).symm.hom.homeomorph.irreducibleSpace_iff.mp hS
  have h_irred_3 : IsIrreducible ((π ⁻¹ᵁ S : Y.Opens) : Set Y) := by
    have := (IrreducibleSpace.isIrreducible_univ (π ⁻¹ᵁ S)).image (π ⁻¹ᵁ S).ι
      (π ⁻¹ᵁ S).ι.continuous.continuousOn
    simpa [Set.image_univ, Scheme.Opens.range_ι] using this
  have hY : IrreducibleSpace Y := by
    rw [irreducibleSpace_def]
    show IsIrreducible (Set.univ : Set Y)
    rw [← h_loc_17519.closure_eq]
    exact h_irred_3.closure
  have hint : IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced Y
  refine ⟨Y, π ≫ f, hint, eval2_smul_of_is_homogeneous, inferInstance, ?_⟩
  have hmem : genericPoint Y ∈ π ⁻¹ᵁ S :=
    ((genericPoint_spec Y).mem_open_set_iff (π ⁻¹ᵁ S).isOpen).mpr (by
      rw [Set.univ_inter]
      exact h_irred_3.nonempty)
  have h1 : (π ⁻¹ᵁ S).ι (genericPoint (π ⁻¹ᵁ S)) = genericPoint Y :=
    genericPoint_eq_of_isOpenImmersion _
  have h2 : (π ∣_ S) (genericPoint (π ⁻¹ᵁ S)) = genericPoint S :=
    genericPoint_eq_of_isOpenImmersion _
  have h3 : S.ι (genericPoint S) = genericPoint X := genericPoint_eq_of_isOpenImmersion _
  have exists_ad_nilpotent_eigenvector_of_row_pairings : π (genericPoint Y) = genericPoint X := by
    rw [← h1, ← h3, ← h2, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, morphismRestrict_ι]
  have hst : IsIso (π.stalkMap (genericPoint Y)) :=
    ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
      (morphismRestrictStalkMap π S ⟨_, hmem⟩)).mp (by
        have : IsOpenImmersion (π ∣_ S) := inferInstance
        have key : ∀ x, IsIso ((π ∣_ S).stalkMap x) := fun x => inferInstance
        exact key _)
  obtain ⟨e, he⟩ := germ_iso_commutes_with_restriction π _ _ exists_ad_nilpotent_eigenvector_of_row_pairings
  let _ := function_field_algebra f
  let _ := function_field_algebra (π ≫ f)
  refine ⟨AlgEquiv.ofRingEquiv (f := e.symm.commRingCatIsoToRingEquiv) fun a => ?_⟩
  apply e.commRingCatIsoToRingEquiv.injective
  have key := congr($(he ⊤ trivial) ((f.appTop) ((Scheme.ΓSpecIso (CommRingCat.of k)).inv a)))
  have h4 : ∀ z, e.commRingCatIsoToRingEquiv (e.symm.commRingCatIsoToRingEquiv z) = z :=
    fun z => congrArg (fun φ => CommRingCat.Hom.hom φ z) e.inv_hom_id
  rw [h4]
  exact key.symm

private theorem integral_scheme_constant_section (k : Type) [Field k] (Z : Scheme.{0})
    (g : Z ⟶ Spec (CommRingCat.of k)) [IsIntegral Z] (U : Z.Opens) [Nonempty U] (a : k) :
    letI := function_field_algebra g
    Z.germToFunctionField U ((g.appLE ⊤ U (fun _ _ => trivial)).hom
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom a)) = algebraMap k Z.functionField a := by
  show Z.presheaf.germ U _ _ ((g.app ⊤ ≫ Z.presheaf.map (homOfLE _).op).hom _) =
    Z.presheaf.germ ⊤ _ _ (g.app ⊤ _)
  rw [CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
  rfl

private theorem smooth_affine_open_sections (k : Type) [Field k] (Z : Scheme.{0})
    (g : Z ⟶ Spec (CommRingCat.of k)) [IsIntegral Z] [Smooth g] (U : Z.Opens)
    (hU : IsAffineOpen U) [Nonempty U] :
    letI := function_field_algebra g
    ∃ A : Subalgebra k Z.functionField, Algebra.Smooth k A ∧
      (∀ y : Z.functionField, ∃ a s, a ∈ A ∧ s ∈ A ∧ s ≠ 0 ∧ y = a / s) ∧
      ∀ a ∈ A, ∃ b : Γ(Z, U), Z.germToFunctionField U b = a := by
  let := function_field_algebra g
  let : Algebra k Γ(Z, U) := ((g.appLE ⊤ U (fun _ _ => trivial)).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).toAlgebra
  let φ : Γ(Z, U) →ₐ[k] Z.functionField :=
    { (Z.germToFunctionField U).hom with commutes' := integral_scheme_constant_section k Z g U }
  have hφ : Function.Injective φ := Z.germToFunctionField_injective U
  have eval2_smul_of_is_homogeneous : Algebra.Smooth k Γ(Z, U) := by
    have h1 : (g.appLE ⊤ U (fun _ _ => trivial)).hom.Smooth :=
      HasRingHomProperty.appLE @Smooth g ‹_› ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ _
    exact RingHom.Smooth.respectsIso.right _
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv h1
  refine ⟨φ.range, Algebra.Smooth.of_equiv (AlgEquiv.ofInjective φ hφ), ?_, ?_⟩
  · intro y
    have := functionField_isFractionRing_of_isAffineOpen Z U hU
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := Γ(Z, U)) y
    refine ⟨φ a, φ s, ⟨a, rfl⟩, ⟨s, rfl⟩, ?_, rfl⟩
    exact IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors _ le_rfl hs
  · rintro _ ⟨b, rfl⟩
    exact ⟨b, rfl⟩

private theorem proper_scheme_valuation_center (k : Type) [Field k] (Z : Scheme.{0})
    (g : Z ⟶ Spec (CommRingCat.of k)) [IsIntegral Z] [IsProper g]
    (O : ValuationSubring Z.functionField)
    (hO : letI := function_field_algebra g; ∀ a : k, algebraMap k Z.functionField a ∈ O) :
    ∃ x : Z, ∀ (U : Z.Opens) (_ : x ∈ U), haveI : Nonempty U := ⟨⟨x, ‹_›⟩⟩
      ∀ b : Γ(Z, U), Z.germToFunctionField U b ∈ O := by
  let := function_field_algebra g
  let ι : k →+* O := (algebraMap k Z.functionField).codRestrict O.toSubring hO
  let i₂ : Spec (CommRingCat.of O) ⟶ Spec (CommRingCat.of k) := Spec.map (CommRingCat.ofHom ι)
  let i₁ : Spec (CommRingCat.of Z.functionField) ⟶ Z := Z.fromSpecStalk (genericPoint Z)
  have hsq : CommSq i₁ (Spec.map (CommRingCat.ofHom (algebraMap O Z.functionField))) g i₂ := by
    constructor
    apply ext_of_isAffine
    rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of k)).inv]
    simp only [i₁, i₂, Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop, ← Spec.map_comp]
    rw [← Scheme.ΓSpecIso_inv_naturality]
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  have hex : ValuativeCriterion.Existence g := by
    have h : UniversallyClosed g := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  let S : ValuativeCommSq g := ⟨O, Z.functionField, i₁, i₂, hsq⟩
  let lift := (hex S).exists_lift.some
  let l : Spec (CommRingCat.of O) ⟶ Z := lift.l
  have hl : Spec.map (CommRingCat.ofHom (algebraMap O Z.functionField)) ≫ l = i₁ := lift.fac_left
  refine ⟨l.base (IsLocalRing.closedPoint O), fun U hU => ?_⟩
  have htop : (⊤ : (Spec (CommRingCat.of O)).Opens) ≤ l ⁻¹ᵁ U := fun p _ =>
    ((IsLocalRing.specializes_closedPoint p).map l.base.hom.continuous).mem_open U.isOpen hU
  have hη : genericPoint Z ∈ U :=
    ((genericPoint_spec Z).mem_open_set_iff U.isOpen).mpr ⟨_, Set.mem_univ _, hU⟩
  have key : l.appLE U ⊤ htop ≫ (Spec.map (CommRingCat.ofHom (algebraMap O Z.functionField))).appTop
      = Z.presheaf.germ U (genericPoint Z) hη ≫
        (Scheme.ΓSpecIso (CommRingCat.of Z.functionField)).inv := by
    have hm : ∀ (m : Spec (CommRingCat.of Z.functionField) ⟶ Z) (hm : m = i₁) (e),
        m.appLE U ⊤ e = i₁.appLE U ⊤ (hm ▸ e) := by
      rintro m rfl e
      rfl
    have hle : (⊤ : (Spec (CommRingCat.of Z.functionField)).Opens) ≤
        Spec.map (CommRingCat.ofHom (algebraMap O Z.functionField)) ⁻¹ᵁ ⊤ := fun _ _ => trivial
    have hA : (Spec.map (CommRingCat.ofHom (algebraMap O Z.functionField))).appLE ⊤ ⊤ hle =
        (Spec.map (CommRingCat.ofHom (algebraMap O Z.functionField))).appTop := by
      show (Spec.map _).app ⊤ ≫ (Spec _).presheaf.map (𝟙 _) = _
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rw [← hA, Scheme.Hom.appLE_comp_appLE, hm _ hl]
    simp only [i₁, Scheme.Hom.appLE, Scheme.fromSpecStalk_app hη, Category.assoc]
    show _ ≫ _ ≫ (Spec _).presheaf.map (𝟙 _) = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  have key₂ : l.appLE U ⊤ htop ≫ (Scheme.ΓSpecIso (CommRingCat.of O)).hom ≫
      CommRingCat.ofHom (algebraMap O Z.functionField) = Z.presheaf.germ U (genericPoint Z) hη := by
    have := key =≫ (Scheme.ΓSpecIso (CommRingCat.of Z.functionField)).hom
    simpa only [Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id,
      Category.comp_id] using this
  intro b
  have := congrArg (fun f => f.hom b) key₂
  simp only [CommRingCat.comp_apply, CommRingCat.hom_ofHom] at this
  rw [← this]
  exact SetLike.coe_mem _

private theorem smooth_proper_model_properties (k : Type) [Field k] (Z : Scheme.{0})
    (g : Z ⟶ Spec (CommRingCat.of k)) [IsIntegral Z] [Smooth g] [IsProper g] :
    letI := function_field_algebra g
    ∃ (J : ℕ) (A : Fin J → Subalgebra k Z.functionField), (∀ j, Algebra.Smooth k (A j)) ∧
      (∀ j, ∀ y : Z.functionField, ∃ a s, a ∈ A j ∧ s ∈ A j ∧ s ≠ 0 ∧ y = a / s) ∧
      ∀ O : ValuationSubring Z.functionField, (∀ a : k, algebraMap k _ a ∈ O) →
        ∃ j, ∀ a ∈ A j, (a : Z.functionField) ∈ O := by
  let := function_field_algebra g
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace g
  have hb : ∀ x : Z, ∃ U : Z.Opens, IsAffineOpen U ∧ x ∈ U := fun x => by
    obtain ⟨U, hU, hx, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens)
      (show x ∈ (⊤ : Z.Opens) from trivial)
    exact ⟨U, hU, hx⟩
  choose V hV hxV using hb
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set Z))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hxV x⟩)
  have eva_108 : ∀ x, Nonempty (V x) := fun x => ⟨⟨x, hxV x⟩⟩
  choose A hAs h_finite_2 h_measurable_7 using fun x =>
    haveI := eva_108 x
    smooth_affine_open_sections k Z g (V x) (hV x)
  refine ⟨t.card, fun j => A (t.equivFin.symm j), fun j => hAs _, fun j => h_finite_2 _, ?_⟩
  intro O hO
  obtain ⟨x, hx⟩ := proper_scheme_valuation_center k Z g O hO
  obtain ⟨i, hi, hxi⟩ : ∃ i ∈ t, x ∈ V i := by simpa using ht (Set.mem_univ x)
  refine ⟨t.equivFin ⟨i, hi⟩, fun a ha => ?_⟩
  simp only [Equiv.symm_apply_apply] at ha
  obtain ⟨b, rfl⟩ := h_measurable_7 _ a ha
  exact hx (V i) hxi b

private theorem smooth_subalgebra_fraction_criterion (k L K : Type) [Field k] [Field L] [Field K]
    [Algebra k L] [Algebra k K] (e : L ≃ₐ[k] K) (J : ℕ) (A : Fin J → Subalgebra k L)
    (hs : ∀ j, Algebra.Smooth k (A j))
    (hf : ∀ j, ∀ y : L, ∃ a s, a ∈ A j ∧ s ∈ A j ∧ s ≠ 0 ∧ y = a / s)
    (wed_100 : ∀ O : ValuationSubring L, (∀ a : k, algebraMap k L a ∈ O) →
      ∃ j, ∀ a ∈ A j, (a : L) ∈ O) :
    ∃ B : Fin J → Subalgebra k K, (∀ j, Algebra.Smooth k (B j)) ∧
      (∀ j, ∀ y : K, ∃ a s : K, a ∈ B j ∧ s ∈ B j ∧ s ≠ 0 ∧ y = a / s) ∧
      ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
        ∃ j, ∀ a ∈ B j, (a : K) ∈ O := by
  refine ⟨fun j => (A j).map e.toAlgHom, fun j => ?_, fun j y => ?_, fun O hO => ?_⟩
  · have := hs j
    exact Algebra.Smooth.of_equiv (Subalgebra.equivMapOfInjective (A j) e.toAlgHom e.injective)
  · obtain ⟨a, s, ha, hs', hs0, hy⟩ := hf j (e.symm y)
    refine ⟨e a, e s, ⟨a, ha, rfl⟩, ⟨s, hs', rfl⟩, by simpa using hs0, ?_⟩
    rw [← map_div₀, ← hy]
    simp
  · obtain ⟨j, hj⟩ := wed_100 (O.comap e.toRingHom) (fun a => by simpa using hO a)
    refine ⟨j, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact hj a ha

private theorem exists_smooth_subalgebra_cover (k K : Type) [Field k] [CharZero k] [Field K]
    [Algebra k K] (Y : ProjectiveImageCriterion k K) :
    ∃ (J : ℕ) (A : Fin J → Subalgebra k K), (∀ j, Algebra.Smooth k (A j)) ∧
      (∀ j, ∀ y : K, ∃ a s : K, a ∈ A j ∧ s ∈ A j ∧ s ≠ 0 ∧ y = a / s) ∧
      ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
        ∃ j, ∀ a ∈ A j, (a : K) ∈ O := by
  obtain ⟨X, f, _, _, ⟨e₁⟩⟩ := exists_proper_integral_model_of_criterion k K Y
  obtain ⟨Z, g, _, _, _, ⟨e₂⟩⟩ := exists_smooth_proper_integral_model k X f
  let := function_field_algebra f
  let := function_field_algebra g
  obtain ⟨J, A, hs, hf, wed_100⟩ := smooth_proper_model_properties k Z g
  obtain ⟨B, hB⟩ := smooth_subalgebra_fraction_criterion k _ K (e₂.trans e₁) J A hs hf wed_100
  exact ⟨J, B, hB⟩

private theorem is_regular_local_ring_at_prime_of_smooth (k A : Type) [Field k] [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] (q : PrimeSpectrum A) :
    IsRegularLocalRing (Localization.AtPrime q.asIdeal) := by
  have hs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr ‹_›)
  have := SchemeGeometry_7.regular_stalk_of_smooth
    (Spec.map (CommRingCat.ofHom (algebraMap k A))) (show Spec (CommRingCat.of A) from q)
  exact IsRegularLocalRing.of_ringEquiv (R := (Spec (CommRingCat.of A)).presheaf.stalk q)
    (StructureSheaf.stalkIso A q).toRingEquiv.symm

private theorem span_differentials_transcendence_basis {k K : Type} [Field k] [CharZero k] [Field K]
    [Algebra k K] {ι : Type} (s : ι → K) (hs : IsTranscendenceBasis k s) :
    Submodule.span K (Set.range fun i => KaehlerDifferential.D k K (s i)) = ⊤ := by
  set V := Submodule.span K (Set.range fun i => KaehlerDifferential.D k K (s i))
  let F : IntermediateField k K :=
    { carrier := {x | KaehlerDifferential.D k K x ∈ V}
      mul_mem' := fun {a b} ha hb => by
        change KaehlerDifferential.D k K a ∈ V at ha
        change KaehlerDifferential.D k K b ∈ V at hb
        change KaehlerDifferential.D k K (a * b) ∈ V
        rw [Derivation.leibniz]
        exact V.add_mem (V.smul_mem _ hb) (V.smul_mem _ ha)
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        change KaehlerDifferential.D k K a ∈ V at ha
        change KaehlerDifferential.D k K b ∈ V at hb
        change KaehlerDifferential.D k K (a + b) ∈ V
        rw [map_add]
        exact V.add_mem ha hb
      zero_mem' := by simp
      algebraMap_mem' := fun c => by simp
      inv_mem' := fun x hx => by
        change KaehlerDifferential.D k K x ∈ V at hx
        change KaehlerDifferential.D k K x⁻¹ ∈ V
        rw [Derivation.leibniz_inv]
        exact V.smul_mem _ hx }
  have hsF : ∀ i, s i ∈ F := fun i => Submodule.subset_span ⟨i, rfl⟩
  have halg : Algebra.IsAlgebraic F K := by
    have := hs.isAlgebraic
    refine ⟨fun x => ?_⟩
    have hle : Algebra.adjoin k (Set.range s) ≤ F.toSubalgebra :=
      Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hsF i)
    exact IsAlgebraic.tower_top_of_subalgebra_le hle (Algebra.IsAlgebraic.isAlgebraic x)
  have : Algebra.FormallyUnramified F K := Algebra.FormallyUnramified.of_isSeparable F K
  have hsurj : Function.Surjective (KaehlerDifferential.mapBaseChange k F K) := fun x =>
    (KaehlerDifferential.exact_mapBaseChange_map k F K x).mp (Subsingleton.elim _ _)
  have is_unit_of_matrix_base_change : ∀ ω : Ω[F⁄k], KaehlerDifferential.map k k F K ω ∈ V := by
    intro ω
    have hω : ω ∈ Submodule.span F (Set.range (KaehlerDifferential.D k F)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hω using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      rw [KaehlerDifferential.map_D]
      exact f.2
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact V.add_mem hx hy
    | smul a x _ hx =>
      rw [LinearMap.map_smul]
      exact V.smul_of_tower_mem a hx
  rw [eq_top_iff]
  rintro x -
  obtain ⟨t, rfl⟩ := hsurj x
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a ω =>
    rw [KaehlerDifferential.mapBaseChange_tmul]
    exact V.smul_mem a (is_unit_of_matrix_base_change ω)
  | add x y hx hy => rw [map_add]; exact V.add_mem hx hy

private theorem kaehler_differentials_fraction_field {k R K : Type} [Field k] [CommRing R]
    [IsLocalRing R] [IsDomain R] [Algebra k R] [Algebra.FormallySmooth k R]
    [Module.Finite R Ω[R⁄k]] [Field K] [Algebra R K] [Algebra k K] [IsScalarTower k R K]
    [IsFractionRing R K] (n : ℕ) (hn : Module.finrank K Ω[K⁄k] ≤ n) :
    ∃ y : Fin n → R,
      Submodule.span R (Set.range fun i => KaehlerDifferential.D k R (y i)) = ⊤ := by
  have : Module.Free R Ω[R⁄k] := Module.free_of_flat_of_isLocalRing
  have : Module.FinitePresentation R Ω[R⁄k] := Module.finitePresentation_of_projective _ _
  obtain ⟨κ, a, b, hb⟩ := Module.exists_basis_of_span_of_flat
    (KaehlerDifferential.D k R : R → Ω[R⁄k]) (KaehlerDifferential.span_range_derivation k R)
  have : Algebra.FormallyEtale R K :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  have hr : Module.finrank K Ω[K⁄k] = Module.finrank R Ω[R⁄k] := by
    rw [← (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k R K).finrank_eq,
      Module.finrank_baseChange]
  have : Finite κ := Module.Finite.finite_basis b
  have : Fintype κ := Fintype.ofFinite κ
  have hκ : Fintype.card κ ≤ n := by rw [← Module.finrank_eq_card_basis b, ← hr]; exact hn
  let e := Fintype.equivFin κ
  refine ⟨fun i => if h : (i : ℕ) < Fintype.card κ then a (e.symm ⟨i, h⟩) else 0, ?_⟩
  rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  apply Submodule.subset_span
  refine ⟨⟨e j, lt_of_lt_of_le (e j).2 hκ⟩, ?_⟩
  simp [hb]

private theorem exists_local_parameters_of_smooth (k K : Type) [Field k] [CharZero k] [Field K]
    [Algebra k K] (n : ℕ) (hK : HasTrdeg_1 k K n) (A : Subalgebra k K) [Algebra.Smooth k A]
    (hA : ∀ y : K, ∃ a s : K, a ∈ A ∧ s ∈ A ∧ s ≠ 0 ∧ y = a / s) (q : PrimeSpectrum A) :
    ∃ y : Fin n → K, (∀ i, y i ∈ localization_at_prime_1 A q) ∧
      ∀ z ∈ localization_at_prime_1 A q, ∃ c : Fin n → K, (∀ i, c i ∈ localization_at_prime_1 A q) ∧
        KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (y i) := by
  classical
  obtain ⟨s, hs⟩ := hK
  have hfin : Module.finrank K Ω[K⁄k] ≤ n := by
    have h := span_differentials_transcendence_basis s hs
    calc Module.finrank K Ω[K⁄k] = Module.finrank K (⊤ : Submodule K Ω[K⁄k]) := Submodule.topEquiv.finrank_eq.symm
      _ ≤ Fintype.card (Fin n) := by
        rw [← h]; exact finrank_range_le_card _
      _ = n := Fintype.card_fin n
  let local_transform_compatibility := Localization.AtPrime q.asIdeal
  have hsub : ∀ t : q.asIdeal.primeCompl, IsUnit (algebraMap A K t) := by
    intro t
    refine isUnit_iff_ne_zero.mpr fun h0 => t.2 ?_
    have : (t : A) = 0 := Subtype.ext h0
    rw [this]
    exact q.asIdeal.zero_mem
  let ι : local_transform_compatibility →+* K := IsLocalization.lift (M := q.asIdeal.primeCompl) hsub
  have h_loc_12117 : ∀ a : A, ι (algebraMap A local_transform_compatibility a) = a := fun a => IsLocalization.lift_eq hsub a
  let : Algebra local_transform_compatibility K := ι.toAlgebra
  have : IsScalarTower k local_transform_compatibility K := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k K c = ι (algebraMap k local_transform_compatibility c)
    rw [IsScalarTower.algebraMap_apply k A local_transform_compatibility c, h_loc_12117]
    rfl
  have h_inj_48 : Function.Injective (algebraMap A local_transform_compatibility) :=
    IsLocalization.injective local_transform_compatibility q.asIdeal.primeCompl_le_nonZeroDivisors
  have uniform_intermediate_valuation_condition_1 : ∀ (a : A) (t : q.asIdeal.primeCompl),
      ((t : A) : K) * ι (IsLocalization.mk' local_transform_compatibility a t) = a := by
    intro a t
    rw [← h_loc_12117, ← map_mul, mul_comm, IsLocalization.mk'_spec, h_loc_12117]
  have hι : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.asIdeal.primeCompl w
    have h := uniform_intermediate_valuation_condition_1 a t
    rw [hw, mul_zero] at h
    have : a = 0 := Subtype.ext h.symm
    rw [this]
    exact IsLocalization.mk'_zero _
  have : FaithfulSMul local_transform_compatibility K := (faithfulSMul_iff_algebraMap_injective local_transform_compatibility K).mpr hι
  have : IsFractionRing local_transform_compatibility K := by
    refine IsFractionRing.of_field local_transform_compatibility K fun z => ?_
    obtain ⟨a, t, ha, ht, -, rfl⟩ := hA z
    exact ⟨algebraMap A local_transform_compatibility ⟨a, ha⟩, algebraMap A local_transform_compatibility ⟨t, ht⟩, by
      change a / t = ι _ / ι _
      rw [h_loc_12117, h_loc_12117]⟩
  have : Algebra.FormallySmooth A local_transform_compatibility :=
    Algebra.FormallySmooth.of_isLocalization q.asIdeal.primeCompl
  have : Algebra.FormallySmooth k local_transform_compatibility := Algebra.FormallySmooth.comp k A local_transform_compatibility
  obtain ⟨Y, hY⟩ := kaehler_differentials_fraction_field (k := k) (R := local_transform_compatibility) (K := K) n hfin
  have hmem : ∀ w : local_transform_compatibility, ι w ∈ localization_at_prime_1 A q := by
    intro w
    obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.asIdeal.primeCompl w
    exact ⟨t, t.2, by rw [uniform_intermediate_valuation_condition_1]; exact a.2⟩
  have hsurj : ∀ z ∈ localization_at_prime_1 A q, ∃ w : local_transform_compatibility, ι w = z := by
    intro z hz
    obtain ⟨t, ht, hz⟩ := hz
    refine ⟨IsLocalization.mk' local_transform_compatibility (⟨(t : K) * z, hz⟩ : A) (⟨t, ht⟩ : q.asIdeal.primeCompl), ?_⟩
    have h := uniform_intermediate_valuation_condition_1 ⟨(t : K) * z, hz⟩ ⟨t, ht⟩
    have exc_101 : ((t : A) : K) ≠ 0 := (hsub ⟨t, ht⟩).ne_zero
    exact mul_left_cancel₀ exc_101 h
  refine ⟨fun i => ι (Y i), fun i => hmem _, fun z hz => ?_⟩
  obtain ⟨w, rfl⟩ := hsurj z hz
  have hw : KaehlerDifferential.D k local_transform_compatibility w ∈
      Submodule.span local_transform_compatibility (Set.range fun i => KaehlerDifferential.D k local_transform_compatibility (Y i)) := by
    rw [hY]; trivial
  obtain ⟨C, hC⟩ := Submodule.mem_span_range_iff_exists_fun local_transform_compatibility |>.mp hw
  refine ⟨fun i => ι (C i), fun i => hmem _, ?_⟩
  have h := congrArg (KaehlerDifferential.map k k local_transform_compatibility K) hC
  simp only [map_sum, map_smul, KaehlerDifferential.map_D] at h
  show KaehlerDifferential.D k K (algebraMap local_transform_compatibility K w) =
    ∑ i, algebraMap local_transform_compatibility K (C i) • KaehlerDifferential.D k K (algebraMap local_transform_compatibility K (Y i))
  rw [← h]
  simp only [algebraMap_smul]

private theorem prime_ideal_condition_of_smooth (k K : Type) [Field k] [CharZero k] [Field K]
    [Algebra k K] (n : ℕ) (hK : HasTrdeg_1 k K n) (A : Subalgebra k K) (hs : Algebra.Smooth k A)
    (hA : ∀ y : K, ∃ a s : K, a ∈ A ∧ s ∈ A ∧ s ≠ 0 ∧ y = a / s) : subalgebra_dimension_condition n A := by
  refine ⟨?_, hA, is_regular_local_ring_at_prime_of_smooth k A,
    exists_local_parameters_of_smooth k K n hK A hA⟩
  have : Algebra.FiniteType k A := inferInstance
  exact Subalgebra.fg_iff_finiteType A |>.mpr this

theorem field_valuation_principle : finite_subalgebra_cover_of_valuations := by
  intro k K _ _ _ _ n hK ⟨Y⟩
  obtain ⟨J, A, hs, hf, wed_100⟩ := exists_smooth_subalgebra_cover k K Y
  exact ⟨J, A, fun j => prime_ideal_condition_of_smooth k K n hK (A j) (hs j) (hf j), wed_100⟩

end w_arith.V.SchemeSetting_1
