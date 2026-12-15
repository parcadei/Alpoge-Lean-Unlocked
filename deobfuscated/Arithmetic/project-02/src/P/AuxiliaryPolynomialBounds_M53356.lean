import P.UniformEndpointHypotheses_M64048

noncomputable section
namespace w_arith.UniformTestBounds.ExtensionValuation
open has_bounded_polynomial_representation.V Polynomial IntermediateField TensorProduct CategoryTheory AlgebraicGeometry SmoothCurve_1 Limits
open scoped Classical

theorem spec_map_comp_assoc {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    spec g ≫ spec f = spec (g.comp f) := (Spec.map_comp _ _).symm

theorem aeval_aeval_eq_zero_or_pow_mul_unit {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (h : Function.Injective f) :
    IsDominant (spec f) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).2
      (by rw [(RingHom.injective_iff_ker_eq_bot f).1 h]; exact bot_le)⟩

theorem lift_unique_1 {A M : Type} [CommRing A] [Field M] (j : A →+* M) (h : Function.Injective j) {Z : Scheme.{0}}
    [Z.IsSeparated] {f g : Spec (.of A) ⟶ Z} (e : spec j ≫ f = spec j ≫ g) : f = g := by
  have := aeval_aeval_eq_zero_or_pow_mul_unit j h
  have : IsDomain (CommRingCat.of A) := h.isDomain j
  exact ext_of_isDominant (spec j) e

theorem lattice_condition_of_norm_data {X : Scheme.{0}} {A : CommRingCat.{0}} (t : X ⟶ Spec A) [IsSeparated t] : X.IsSeparated :=
  ⟨by rw [← terminal.comp_from t]; infer_instance⟩

theorem spec_is_iso_of_ring_equiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) : IsIso (spec e.toRingHom) := by
  have : IsIso (CommRingCat.ofHom e.toRingHom) := e.toCommRingCatIso.isIso_hom
  infer_instance

theorem exists_continuous_linear_equiv_uniformization {A F : Type} [CommRing A] [Field F] (j : A →+* F) (h : Function.Injective j) (S : Subring F)
    (hS : Set.range j = S) : ∃ e : A ≃+* S, S.subtype.comp e.toRingHom = j := by
  have m : ∀ a, j a ∈ S := fun a => by rw [← SetLike.mem_coe, ← hS]; exact ⟨a, rfl⟩
  refine ⟨.ofBijective (j.codRestrict S m) ⟨fun a b e => h (congrArg Subtype.val e), fun s => ?_⟩, rfl⟩
  obtain ⟨a, e⟩ : s.1 ∈ Set.range j := hS ▸ s.2
  exact ⟨a, Subtype.ext e⟩

variable {M ι : Type} [Field M] {A : ι → Subring M}

structure AuxiliaryPolynomialBounds (Y : Scheme.{0}) (w : ∀ b, Spec (.of (A b)) ⟶ Y) : Prop where
  isOpen : ∀ b, IsOpenImmersion (w b)
  cover : ∀ y, ∃ b q, w b q = y
  agree : ∀ b b', spec (A b).subtype ≫ w b = spec (A b').subtype ≫ w b'

theorem AuxiliaryPolynomialBounds.flat_bound_of_surjective_tests {Y Z : Scheme.{0}} [Z.IsSeparated] {w : ∀ b, Spec (.of (A b)) ⟶ Y} (h : AuxiliaryPolynomialBounds Y w)
    (g : ∀ b, Spec (.of (A b)) ⟶ Z) (e : ∀ b b', spec (A b).subtype ≫ g b = spec (A b').subtype ≫ g b') :
    ∃ f : Y ⟶ Z, ∀ b, w b ≫ f = g b := by
  have := h.isOpen
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers ι _ w h.cover h.isOpen
  have H : ∀ b b', pullback.fst (w b) (w b') ≫ g b = pullback.snd _ _ ≫ g b' := fun b b' => by
    let l : Spec (.of M) ⟶ pullback (w b) (w b') := pullback.lift _ _ (h.agree b b')
    have : IsDominant (l ≫ pullback.fst (w b) (w b')) := by
      rw [pullback.lift_fst]; exact aeval_aeval_eq_zero_or_pow_mul_unit _ Subtype.val_injective
    have := IsDominant.of_comp_of_isOpenImmersion l (pullback.fst (w b) (w b'))
    have := isReduced_of_isOpenImmersion (pullback.fst (w b) (w b'))
    refine ext_of_isDominant l ?_
    rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, e b b']
  exact ⟨𝒰.glueMorphisms g H, fun b => 𝒰.ι_glueMorphisms g H b⟩

theorem AuxiliaryPolynomialBounds.ext {Y Z : Scheme.{0}} {w : ∀ b, Spec (.of (A b)) ⟶ Y} (h : AuxiliaryPolynomialBounds Y w) {f g : Y ⟶ Z}
    (e : ∀ b, w b ≫ f = w b ≫ g) : f = g :=
  Scheme.Cover.hom_ext (Scheme.Cover.mkOfCovers ι _ w h.cover h.isOpen : Y.OpenCover) f g e

theorem AuxiliaryPolynomialBounds.symplectic_similitude_product_transport {Y Z : Scheme.{0}} [Y.IsSeparated] [Z.IsSeparated] {w : ∀ b, Spec (.of (A b)) ⟶ Y}
    {w' : ∀ b, Spec (.of (A b)) ⟶ Z} (h : AuxiliaryPolynomialBounds Y w) (h' : AuxiliaryPolynomialBounds Z w') : ∃ e : Y ≅ Z, ∀ b, w b ≫ e.hom = w' b := by
  obtain ⟨f, hf⟩ := h.flat_bound_of_surjective_tests w' h'.agree
  obtain ⟨g, hg⟩ := h'.flat_bound_of_surjective_tests w h.agree
  exact ⟨⟨f, g, h.ext fun b => by rw [reassoc_of% hf, hg, Category.comp_id],
    h'.ext fun b => by rw [reassoc_of% hg, hf, Category.comp_id]⟩, hf⟩

theorem gen_eq_adjoin_of_range_eq {E R : Type} [Field E] [Algebra E M] [CommRing R] [Algebra R M]
    (h : Set.range (algebraMap R M) = Set.range (algebraMap E M)) (s : Set M) :
    gen (⊤ : Subring E) s = (Algebra.adjoin R s).toSubring := by
  rw [Algebra.adjoin_eq_ring_closure, h, gen, Subring.coe_top, Set.image_univ]

theorem mem_top_iff_mem_generated {E R : Type} [Field E] [Algebra E M] [CommRing R] [Algebra R M]
    (h : Set.range (algebraMap R M) = Set.range (algebraMap E M)) (x y : M) :
    y ∈ preserves_product_and_polynomial_of_approx (⊤ : Subring E) x ↔ y ∈ exists_seq_lift_with_algebraic_extension R x := by
  rw [mem_integral_closure_adjoin_iff, gen_eq_adjoin_of_range_eq h]; rfl

theorem exists_auxiliary_polynomial_model {E : Type} [Field E] [CharZero E] (C : SmoothCurve_1 E) (x : C.field) (hx : Transcendental E x) :
    ∃ w : ∀ b : Bool, Spec (.of (preserves_product_and_polynomial_of_approx (⊤ : Subring E) (if b then x⁻¹ else x))) ⟶ C.X, AuxiliaryPolynomialBounds C.X w ∧
      ∀ b, C.X.fromSpecStalk (genericPoint C.X) = spec (Subring.subtype _) ≫ w b := by
  obtain ⟨G⟩ := core_data_of_valuation_growth.pole_bound_data (⊤ : ValuationSubring E) C.field x hx.ne_zero
  obtain ⟨i, hi, ha⟩ := field_condition_of_valued_scheme core_data_of_valuation_growth.toSlopeComparisonHypotheses E C ⊤ x G hx
  have hb := ha.trans (geometric_valuation_criterion_1.spec_chart_transition_eq G)
  have : IsIso (spec (⊤ : ValuationSubring E).subtype) := spec_is_iso_of_ring_equiv (.ofBijective (⊤ : ValuationSubring E).subtype
    ⟨Subtype.val_injective, fun a => ⟨⟨a, trivial⟩, rfl⟩⟩)
  have : IsIso i := hi.isIso_fst_of_isIso
  have hr : Set.range (algebraMap (⊤ : ValuationSubring E) C.field) = Set.range (algebraMap E C.field) :=
    Set.ext fun y => ⟨fun ⟨a, e⟩ => ⟨a, e⟩, fun ⟨a, e⟩ => ⟨⟨a, trivial⟩, e⟩⟩
  have key : ∀ (φ : C.field) (a : Spec (.of (exists_seq_lift_with_algebraic_extension (⊤ : ValuationSubring E) φ)) ⟶ G.X), IsOpenImmersion a →
      C.X.fromSpecStalk (genericPoint C.X) ≫ i = spec (exists_seq_lift_with_algebraic_extension _ φ).val.toRingHom ≫ a →
      ∃ w : Spec (.of (preserves_product_and_polynomial_of_approx (⊤ : Subring E) φ)) ⟶ C.X, IsOpenImmersion w ∧ (∀ y, i y ∈ Set.range a → ∃ q, w q = y) ∧
        C.X.fromSpecStalk (genericPoint C.X) = spec (Subring.subtype _) ≫ w := fun φ a _ h => by
    obtain ⟨e, he⟩ := exists_continuous_linear_equiv_uniformization (exists_seq_lift_with_algebraic_extension (⊤ : ValuationSubring E) φ).val.toRingHom Subtype.val_injective
      (preserves_product_and_polynomial_of_approx (⊤ : Subring E) φ) (Set.ext fun y => ⟨fun ⟨z, e⟩ => (mem_top_iff_mem_generated hr φ y).2 (e ▸ z.2),
        fun m => ⟨⟨y, (mem_top_iff_mem_generated hr φ y).1 m⟩, rfl⟩⟩)
    have := spec_is_iso_of_ring_equiv e
    refine ⟨spec e.toRingHom ≫ a ≫ inv i, inferInstance, fun y ⟨q, hq⟩ => ?_, ?_⟩
    · obtain ⟨q', rfl⟩ := (spec e.toRingHom).surjective q
      refine ⟨q', i.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← hq]; rfl
    · rw [← Category.assoc, spec_map_comp_assoc, he, ← reassoc_of% h, IsIso.hom_inv_id, Category.comp_id]
  obtain ⟨w, o, c, g⟩ := key x G.a G.first_chart_condition ha
  obtain ⟨w', o', c', g'⟩ := key x⁻¹ G.b G.second_chart_condition hb
  let v : ∀ b : Bool, Spec (.of (preserves_product_and_polynomial_of_approx (⊤ : Subring E) (if b then x⁻¹ else x))) ⟶ C.X := fun b => Bool.rec w w' b
  have hg : ∀ b, C.X.fromSpecStalk (genericPoint C.X) = spec (Subring.subtype _) ≫ v b := fun b => Bool.rec g g' b
  refine ⟨v, ⟨fun b => Bool.rec o o' b, fun y => ?_, fun b b' => (hg b).symm.trans (hg b')⟩, hg⟩
  rcases (G.cover ▸ Set.mem_univ (i y) : i y ∈ Set.range G.a ∪ Set.range G.b) with h | h
  · exact ⟨false, c y h⟩
  · exact ⟨true, c' y h⟩

theorem is_unit_at_iff_valuation_eq_one {F : Type} [Field F] (V : ProperIntegralVariety F) (y : V.X) (g : V.X.functionField) :
    subring_element_condition (V.Pol_101 y) (V.ι g) ↔ is_unit_at y g := by
  have m : ∀ g, V.ι g ∈ V.Pol_101 y ↔ g ∈ localRing_1 y := fun g =>
    ⟨fun ⟨g', h, e⟩ => V.ι.injective e ▸ h, fun h => ⟨g, h, rfl⟩⟩
  rw [subring_element_condition, is_unit_at, ← map_inv₀, m, m, _root_.map_ne_zero]

theorem exists_affine_open_at_generic_point {F : Type} [Field F] (V : ProperIntegralVariety F) {U : V.X.Opens} {B : Subring F} (h : V.AnalyticGroupCoordinatesAtOne U B) :
    ∃ u : Spec (.of B) ⟶ V.X, IsOpenImmersion u ∧ Set.range u = U ∧
      spec B.subtype ≫ u = spec V.ι ≫ V.X.fromSpecStalk (genericPoint V.X) ∧
        ∀ (q : PrimeSpectrum B) (a : B), subring_element_condition (V.Pol_101 (u q)) a.1 ↔ a ∉ q.asIdeal := by
  obtain ⟨hU, hg, hB, -⟩ := h
  obtain ⟨e, he⟩ := exists_continuous_linear_equiv_uniformization (V.ι.comp (V.X.presheaf.germ U _ hg).hom)
    (V.ι.injective.comp (germ_injective_of_isIntegral V.X _ hg)) B (by
      rw [← hB]; exact Set.ext fun y => ⟨fun ⟨a, e⟩ => ⟨_, ⟨hg, a, rfl⟩, e⟩, fun ⟨_, ⟨_, a, rfl⟩, e⟩ => ⟨a, e⟩⟩)
  have := spec_is_iso_of_ring_equiv e
  have hr : Set.range (spec e.toRingHom ≫ hU.fromSpec) = U := by
    rw [← hU.range_fromSpec, Scheme.Hom.comp_base, TopCat.coe_comp]
    exact (spec e.toRingHom).surjective.range_comp _
  refine ⟨spec e.toRingHom ≫ hU.fromSpec, inferInstance, hr, ?_, fun q a => ?_⟩
  · rw [← Category.assoc, spec_map_comp_assoc, he, ← hU.fromSpecStalk_eq_fromSpecStalk hg, IsAffineOpen.fromSpecStalk,
      ← spec_map_comp_assoc, Category.assoc]; rfl
  · obtain ⟨s, rfl⟩ := e.surjective a
    have e1 : (e s).1 = V.ι (V.X.presheaf.germ U _ hg s) := RingHom.congr_fun he s
    rw [e1, is_unit_at_iff_valuation_eq_one, (((CyclicInvariantDivisor.bound_index witt_homogeneous_certificate.model_lifting_principles_1 core_data_of_valuation_growth).witt_integrality V.X).2.2 U hg s _
      (by rw [← SetLike.mem_coe, ← hr]; exact ⟨q, rfl⟩)).2]
    change spec e.toRingHom q ∈ hU.fromSpec ⁻¹ᵁ V.X.basicOpen s ↔ _
    rw [hU.fromSpec_preimage_basicOpen]; rfl

end w_arith.UniformTestBounds.ExtensionValuation
