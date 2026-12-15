import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace is_adapted_family_of_polynomial_condition

open CategoryTheory AlgebraicGeometry IsLocalRing

variable {F : Type} [Field F] (C : SmoothCurve_1 F)

def constants_to_stalk (x : C.X) : F →+* C.X.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫ C.X.presheaf.germ ⊤ x trivial).hom

theorem eq_of_valuation_sub_lt_one (x : C.X) (c : F) :
    algebraMap F C.field c = algebraMap (C.X.presheaf.stalk x) C.field (constants_to_stalk C x c) := by
  have h := TopCat.Presheaf.germ_stalkSpecializes C.X.presheaf (U := ⊤) (y := x) trivial
    ((genericPoint_spec C.X).specializes trivial)
  exact (congrArg (fun g => g.hom (C.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv c))) h).symm

theorem valuation_aeval_lt_one_iff_mem_span {x : C.X} (W : ValuationSubring C.field) (hW : W.toSubring = localRing_1 x)
    (a : C.X.presheaf.stalk x) :
    W.valuation (algebraMap _ C.field a) < 1 ↔ a ∈ maximalIdeal (C.X.presheaf.stalk x) := by
  have hmem : ∀ b : C.X.presheaf.stalk x, algebraMap _ C.field b ∈ W := by
    intro b
    change _ ∈ W.toSubring
    rw [hW]
    exact ⟨b, rfl⟩
  have hinj : Function.Injective (algebraMap (C.X.presheaf.stalk x) C.field) :=
    IsFractionRing.injective _ _
  rw [← W.valuation_lt_one_iff ⟨_, hmem a⟩, mem_maximalIdeal, mem_maximalIdeal,
    mem_nonunits_iff, mem_nonunits_iff, not_iff_not]
  constructor
  · rintro ⟨U, hU⟩
    have wed_100 : ((↑U⁻¹ : W) : C.field) ∈ W.toSubring := (↑U⁻¹ : W).2
    rw [hW] at wed_100
    obtain ⟨b, hb⟩ := wed_100
    refine IsUnit.of_mul_eq_one b (hinj ?_)
    have h1 := congrArg Subtype.val U.mul_inv
    rw [hU] at h1
    rw [map_mul, map_one, hb]
    simpa using h1
  · rintro ⟨⟨u, v, huv, -⟩, rfl⟩
    refine IsUnit.of_mul_eq_one (a := (⟨_, hmem u⟩ : W)) ⟨_, hmem v⟩ (Subtype.ext ?_)
    simp [← map_mul, huv]

theorem stalk_residue_of_sub_mem_maximal_ideal {x : C.X} (τ : C.X.presheaf.stalk x ⟶ CommRingCat.of F) (hl : IsLocalHom τ.hom)
    (hτ : τ.hom.comp (constants_to_stalk C x) = RingHom.id F) (a : C.X.presheaf.stalk x) (c : F)
    (h : a - constants_to_stalk C x c ∈ maximalIdeal (C.X.presheaf.stalk x)) : τ a = c := by
  by_contra eva_108
  have := hl
  apply h
  apply isUnit_of_map_unit τ.hom
  have : τ.hom (constants_to_stalk C x c) = c := by rw [← RingHom.comp_apply, hτ]; rfl
  rw [map_sub, this]
  exact (sub_ne_zero.mpr eva_108).isUnit

theorem local_ring_mem_places {x : C.X} (W : ValuationSubring C.field) (hW : W.toSubring = localRing_1 x)
    (τ : C.X.presheaf.stalk x ⟶ CommRingCat.of F) (hl : IsLocalHom τ.hom)
    (hτ : τ.hom.comp (constants_to_stalk C x) = RingHom.id F) : W ∈ exists_finsupp_finite_place_exponents F C.field := by
  have := hl
  refine ⟨fun c => ?_, fun y hy => ?_⟩
  · rw [eq_of_valuation_sub_lt_one C x]
    change _ ∈ W.toSubring
    rw [hW]
    exact ⟨_, rfl⟩
  · have hy' : y ∈ W.toSubring := hy
    rw [hW] at hy'
    obtain ⟨a, rfl⟩ := hy'
    refine ⟨τ a, ?_⟩
    rw [eq_of_valuation_sub_lt_one C x, ← map_sub, valuation_aeval_lt_one_iff_mem_span C W hW, mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h2 := hu.map τ.hom
    have : τ.hom (constants_to_stalk C x (τ a)) = τ a := by rw [← RingHom.comp_apply, hτ]; rfl
    rw [map_sub, this, sub_self] at h2
    exact not_isUnit_zero h2

theorem local_hom_unique_at_place {x : C.X} (W : ValuationSubring C.field) (hW : W.toSubring = localRing_1 x)
    (hP : W ∈ exists_finsupp_finite_place_exponents F C.field) (τ τ' : C.X.presheaf.stalk x ⟶ CommRingCat.of F)
    (hl : IsLocalHom τ.hom) (hl' : IsLocalHom τ'.hom) (hτ : τ.hom.comp (constants_to_stalk C x) = RingHom.id F)
    (hτ' : τ'.hom.comp (constants_to_stalk C x) = RingHom.id F) : τ = τ' := by
  ext a
  have hmem : algebraMap _ C.field a ∈ W := by
    change _ ∈ W.toSubring
    rw [hW]
    exact ⟨a, rfl⟩
  obtain ⟨c, hc⟩ := hP.2 _ hmem
  rw [eq_of_valuation_sub_lt_one C x, ← map_sub, valuation_aeval_lt_one_iff_mem_span C W hW] at hc
  rw [stalk_residue_of_sub_mem_maximal_ideal C τ hl hτ a c hc, stalk_residue_of_sub_mem_maximal_ideal C τ' hl' hτ' a c hc]

theorem exists_local_retraction_stalk {x : C.X} (W : ValuationSubring C.field) (hW : W.toSubring = localRing_1 x)
    (hP : W ∈ exists_finsupp_finite_place_exponents F C.field) : ∃ σ : C.X.presheaf.stalk x ⟶ CommRingCat.of F,
      IsLocalHom σ.hom ∧ σ.hom.comp (constants_to_stalk C x) = RingHom.id F := by
  let r : F →+* ResidueField (C.X.presheaf.stalk x) :=
    (residue (C.X.presheaf.stalk x)).comp (constants_to_stalk C x)
  have hsurj : Function.Surjective r := by
    intro z
    obtain ⟨a, rfl⟩ := residue_surjective z
    have hmem : algebraMap _ C.field a ∈ W := by
      change _ ∈ W.toSubring
      rw [hW]
      exact ⟨a, rfl⟩
    obtain ⟨c, hc⟩ := hP.2 _ hmem
    rw [eq_of_valuation_sub_lt_one C x, ← map_sub, valuation_aeval_lt_one_iff_mem_span C W hW] at hc
    refine ⟨c, ?_⟩
    change residue _ (constants_to_stalk C x c) = residue _ a
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← neg_sub]
    exact neg_mem hc
  let eqv := RingEquiv.ofBijective r ⟨r.injective, hsurj⟩
  refine ⟨CommRingCat.ofHom (eqv.symm.toRingHom.comp (residue (C.X.presheaf.stalk x))),
    ⟨fun a ha => ?_⟩, ?_⟩
  · by_contra hna
    have h0 : residue _ a = 0 := (residue_eq_zero_iff a).mpr hna
    have h1 : eqv.symm (residue (C.X.presheaf.stalk x) a) = 0 := by rw [h0, map_zero]
    exact ha.ne_zero h1
  · ext c
    change eqv.symm (r c) = c
    exact eqv.symm_apply_apply c

theorem stalk_closed_point_comp_eq (s : Spec (.of F) ⟶ C.X) (φ : CommRingCat.of F ⟶ CommRingCat.of F)
    (h : s ≫ C.hom = Spec.map φ) :
    (Scheme.stalkClosedPointTo s).hom.comp (constants_to_stalk C (s (closedPoint _))) = φ.hom := by
  have key : ∀ g : Spec (.of F) ⟶ Spec (.of F), g = Spec.map φ →
      (Spec (.of F)).presheaf.germ ⊤ (g (closedPoint _)) trivial ≫ Scheme.stalkClosedPointTo g =
        (Scheme.ΓSpecIso (.of F)).hom ≫ φ := by
    rintro _ rfl
    exact Scheme.germ_stalkClosedPointTo_Spec φ
  have h1 : (Spec (.of F)).presheaf.germ ⊤ (C.hom (s (closedPoint _))) trivial ≫
      C.hom.stalkMap (s (closedPoint _)) ≫ Scheme.stalkClosedPointTo s =
        (Scheme.ΓSpecIso (.of F)).hom ≫ φ := by
    have h0 := key _ h
    rw [Scheme.stalkClosedPointTo_comp] at h0
    exact h0
  erw [Scheme.Hom.germ_stalkMap_assoc] at h1
  have h2 := congrArg (fun f => ((Scheme.ΓSpecIso (.of F)).inv ≫ f).hom) h1
  simp only [Iso.inv_hom_id_assoc] at h2
  refine Eq.trans ?_ h2
  ext c
  rfl

theorem stalk_maps_of_point_eq {x y : C.X} (hxy : x = y) (W : ValuationSubring C.field)
    (hW : W.toSubring = localRing_1 x) (hP : W ∈ exists_finsupp_finite_place_exponents F C.field)
    (τ : C.X.presheaf.stalk x ⟶ CommRingCat.of F) (τ' : C.X.presheaf.stalk y ⟶ CommRingCat.of F)
    (hl : IsLocalHom τ.hom) (hl' : IsLocalHom τ'.hom)
    (hτ : τ.hom.comp (constants_to_stalk C x) = RingHom.id F)
    (hτ' : τ'.hom.comp (constants_to_stalk C y) = RingHom.id F) :
    Spec.map τ ≫ C.X.fromSpecStalk x = Spec.map τ' ≫ C.X.fromSpecStalk y := by
  subst hxy
  have := hl
  have := hl'
  rw [local_hom_unique_at_place C W hW hP τ τ' hl hl' hτ hτ']

end is_adapted_family_of_polynomial_condition

open is_adapted_family_of_polynomial_condition CategoryTheory AlgebraicGeometry IsLocalRing in
theorem is_adapted_family_of_polynomial_condition : intermediate_field_integrality_condition_1 := by
  intro hL F _ C
  obtain ⟨-, e, he⟩ := hL F C
  have : IsLocalRing (CommRingCat.of F) := inferInstanceAs (IsLocalRing F)
  have hloc : ∀ s : C.FieldValuedPoint, IsLocalHom (Scheme.stalkClosedPointTo s.1).hom :=
    fun s => Scheme.isLocalHom_stalkClosedPointTo' s.1
  have local_valuation_transfer_of_variable_family : ∀ s : C.FieldValuedPoint, (Scheme.stalkClosedPointTo s.1).hom.comp (constants_to_stalk C s.exists_balanced_affine_rescaling) =
      RingHom.id F := by
    intro s
    have := stalk_closed_point_comp_eq C s.1 (𝟙 _) (by rw [s.2, Spec.map_id])
    exact this
  let f : C.FieldValuedPoint → exists_finsupp_finite_place_exponents F C.field := fun s =>
    ⟨(e s.exists_balanced_affine_rescaling).1,
      local_ring_mem_places C _ (he s.exists_balanced_affine_rescaling).1 (Scheme.stalkClosedPointTo s.1) (hloc s) (local_valuation_transfer_of_variable_family s)⟩
  have hinj : Function.Injective f := by
    intro s s' h
    have h' : (e s.exists_balanced_affine_rescaling).1 = (e s'.exists_balanced_affine_rescaling).1 := by
      have h'' := congrArg Subtype.val h
      exact h''
    have hc : s.exists_balanced_affine_rescaling = s'.exists_balanced_affine_rescaling := e.injective (Subtype.ext h')
    apply Subtype.ext
    refine (Scheme.Spec_stalkClosedPointTo_fromSpecStalk s.1).symm.trans
      (Eq.trans ?_ (Scheme.Spec_stalkClosedPointTo_fromSpecStalk s'.1))
    exact stalk_maps_of_point_eq C hc _ (he s.exists_balanced_affine_rescaling).1 (f s).2 _ _ (hloc s) (hloc s') (local_valuation_transfer_of_variable_family s) (local_valuation_transfer_of_variable_family s')
  have hsurj : Function.Surjective f := by
    rintro ⟨W, hP⟩
    set x := e.symm ⟨W, hP.1⟩ with h_arg_1444
    have hx : (e x).1 = W := by simp [x]
    have hW : W.toSubring = localRing_1 x := hx ▸ (he x).1
    obtain ⟨σ, hloc, hσ⟩ := exists_local_retraction_stalk C W hW hP
    let s : Spec (.of F) ⟶ C.X := Spec.map σ ≫ C.X.fromSpecStalk x
    have exists_ad_nilpotent_eigenvector_of_row_pairings : s (closedPoint _) = x := by
      change C.X.fromSpecStalk x ((Spec.map σ) (closedPoint (CommRingCat.of F))) = x
      rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (s ≫ C.hom)
    have h1 := stalk_closed_point_comp_eq C s φ hφ.symm
    have h2 : (Scheme.stalkClosedPointTo s).hom.comp (constants_to_stalk C (s (closedPoint _))) =
        RingHom.id F := by
      have h3 := Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk σ ⊤ trivial
      have h4 := congrArg (fun g => ((Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫ g).hom) h3
      rw [← hσ]
      refine Eq.trans ?_ (h4.trans ?_) <;> ext c <;> rfl
    have hφ1 : φ = 𝟙 _ := by
      ext c
      rw [← h1, h2]
      rfl
    refine ⟨⟨s, by rw [← hφ, hφ1, Spec.map_id]⟩, Subtype.ext ?_⟩
    change (e (s (closedPoint _))).1 = W
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings, hx]
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun s => (he s.exists_balanced_affine_rescaling).1⟩

end w_arith.SmoothCurve_1
