import P.UniformEndpointHypotheses_M64048

noncomputable section
namespace w_arith.UniformTestBounds.ValuationSchemes
open CategoryTheory AlgebraicGeometry SmoothCurve_1

variable {F : Type} [Field F] (M : ProperIntegralVariety F)

def exists_map_of_aeval_eq_zero_iff : M.X.presheaf.stalk (genericPoint M.X) ⟶ .of F := CommRingCat.ofHom M.ι

def field_range_le_of_ratios_generate : Spec (.of F) ⟶ M.X :=
  Spec.map (exists_map_of_aeval_eq_zero_iff M) ≫ M.X.fromSpecStalk (genericPoint M.X)

def exists_column_choice_for_det_product (y : M.X) : M.X.presheaf.stalk y ⟶ .of F :=
  M.X.presheaf.stalkSpecializes ((genericPoint_spec M.X).specializes trivial) ≫
    exists_map_of_aeval_eq_zero_iff M

theorem loc_apply (y : M.X) (a : M.X.presheaf.stalk y) : exists_column_choice_for_det_product M y a = M.ι (algebraMap _ _ a) := rfl

theorem from_spec_stalk_comp_generic (y : M.X) : Spec.map (exists_column_choice_for_det_product M y) ≫ M.X.fromSpecStalk y = field_range_le_of_ratios_generate M := by
  rw [exists_column_choice_for_det_product, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk, field_range_le_of_ratios_generate]

theorem local_section_valuation_estimate {y : M.X} {x : F} : x ∈ M.Pol_101 y ↔ ∃ a, exists_column_choice_for_det_product M y a = x := by
  simp [ProperIntegralVariety.Pol_101, localRing_1, ← loc_apply]

theorem stalk_map_injective (y : M.X) : Function.Injective (exists_column_choice_for_det_product M y) :=
  M.ι.injective.comp (IsFractionRing.injective (M.X.presheaf.stalk y) M.X.functionField)

def ev {U : M.X.Opens} (h : genericPoint M.X ∈ U) : Γ(M.X, U) ⟶ .of F :=
  M.X.presheaf.germ U _ h ≫ exists_map_of_aeval_eq_zero_iff M

theorem witt_lift_and_cartier_image {U : M.X.Opens} (hU : IsAffineOpen U) (h : genericPoint M.X ∈ U) :
    Spec.map (ev M h) ≫ hU.fromSpec = field_range_le_of_ratios_generate M := by
  rw [ev, Spec.map_comp, Category.assoc, field_range_le_of_ratios_generate, ← hU.fromSpecStalk_eq_fromSpecStalk h]
  rfl

theorem irreducible_cover_bound {U : M.X.Opens} (h : genericPoint M.X ∈ U) : M.ι '' exists_polynomial_of_independent_ratios U = (ev M h).hom.range := by
  ext x
  constructor
  · rintro ⟨_, ⟨_, a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨h, a, rfl⟩, rfl⟩

theorem generic_evaluation_injective {U : M.X.Opens} (h : genericPoint M.X ∈ U) : Function.Injective (ev M h) :=
  M.ι.injective.comp (germ_injective_of_isIntegral M.X _ h)

theorem single_divisor_apply (p : Spec (.of F)) : field_range_le_of_ratios_generate M p = genericPoint M.X := by
  rw [field_range_le_of_ratios_generate, Scheme.Hom.comp_apply]
  convert Scheme.fromSpecStalk_closedPoint (X := M.X) (x := genericPoint M.X)
  exact congrArg _ (Subsingleton.elim (α := PrimeSpectrum M.X.functionField) _ _)

instance : IsDominant (field_range_le_of_ratios_generate M) := by
  refine ⟨Dense.mono (s₁ := {genericPoint M.X}) ?_ ?_⟩
  · rintro _ rfl
    exact ⟨IsLocalRing.closedPoint F, single_divisor_apply M _⟩
  · rw [dense_iff_closure_eq]
    exact (genericPoint_spec M.X).def

instance : M.X.IsSeparated := ⟨by
  rw [← Limits.terminal.comp_from M.b]
  infer_instance⟩

theorem spec_map_commutes_iff {F' : Type} [Field F'] (i : F →+* F') (M' : ProperIntegralVariety F') (π : M'.X ⟶ M.X) (y : M'.X) :
    (∀ a : M.X.presheaf.stalk (π y), M'.ι (algebraMap _ _ (π.stalkMap y a)) = i (M.ι (algebraMap _ _ a))) ↔
      field_range_le_of_ratios_generate M' ≫ π = Spec.map (CommRingCat.ofHom i) ≫ field_range_le_of_ratios_generate M := by
  rw [← from_spec_stalk_comp_generic M' y, ← from_spec_stalk_comp_generic M (π y), Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
    ← Category.assoc, ← Category.assoc, cancel_mono, ← Spec.map_comp, ← Spec.map_comp, Spec.map_injective.eq_iff]
  constructor
  · intro h
    ext a
    exact h a
  · intro h a
    exact congrArg (fun f => f.hom a) h

def BoundedArithmeticTheta (W : ValuationSubring F) (y : M.X) : Prop := Dominates_1 W (M.Pol_101 y : Set F)

theorem degree_supermodular_on_lattice (y : M.X) : ∃ W, BoundedArithmeticTheta M W y := by
  let A : LocalSubring F := .range (exists_column_choice_for_det_product M y).hom
  obtain ⟨W, hW⟩ := A.exists_le_valuationSubring
  obtain ⟨h, hl⟩ := LocalSubring.le_def.1 hW
  have e : ∀ x, x ∈ M.Pol_101 y ↔ x ∈ A.toSubring := fun x => by
    rw [local_section_valuation_estimate]; rfl
  refine ⟨W, fun x hx => h ((e x).1 hx), fun f hf h1 => ?_⟩
  have hu : IsUnit (Subring.inclusion h ⟨f, (e f).1 hf⟩) := (W.valuation_eq_one_iff ⟨f, h ((e f).1 hf)⟩).2 h1
  obtain ⟨u, hu⟩ := (hl.1 _ hu).exists_right_inv
  have : f * u = 1 := congrArg Subtype.val hu
  rw [← eq_inv_of_mul_eq_one_right this]
  exact (e _).2 u.2

theorem valuation_comap_eq_one {K : Type} [Field K] (W : ValuationSubring F) (i : K →+* F) {f : K}
    (h : (W.comap i).valuation f = 1) : W.valuation (i f) = 1 := by
  have pair_eq_code_of_equality : f ≠ 0 := fun e => by simp [e] at h
  have h1 : f ∈ W.comap i := ((W.comap i).valuation_le_one_iff f).1 h.le
  have h2 : f⁻¹ ∈ W.comap i := ((W.comap i).valuation_le_one_iff _).1 (by simp [h])
  have h3 := (W.valuation_le_one_iff _).2 h1
  have h4 := (W.valuation_le_one_iff (i f⁻¹)).2 h2
  rw [map_inv₀, map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using pair_eq_code_of_equality)] at h4
  exact le_antisymm h3 h4

theorem center_mem_open_of_ring_le {W : ValuationSubring F} {y : M.X} (h : BoundedArithmeticTheta M W y) {U : M.X.Opens} (hU : IsAffineOpen U)
    (hη : genericPoint M.X ∈ U) (hA : M.ι '' exists_polynomial_of_independent_ratios U ⊆ W) : y ∈ U := by
  have d : Dominates_1 (W.comap M.ι) (localRing_1 y) := by
    refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, fun f hf h1 => ?_⟩
    obtain ⟨g, hg, e⟩ := h.2 _ ⟨f, hf, rfl⟩ (valuation_comap_eq_one W _ h1)
    rwa [M.ι.injective (e.trans (map_inv₀ _ _).symm)] at hg
  obtain ⟨h1, -, h2⟩ := exists_germ_representative ℚ M.X M.b U hη
  have hs : exists_polynomial_of_independent_ratios U ⊆ W.comap M.ι := fun x hx => hA ⟨x, hx, rfl⟩
  obtain ⟨x, hx, has_deriv_at_linear_exp_action⟩ := (h2 hU).2 _ hs
  exact ((valuation_tuple_compatible ℚ M.X M.b (W.comap M.ι) fun a => hs (h1 a)).unique has_deriv_at_linear_exp_action d) ▸ hx

theorem BoundedArithmeticTheta.pow_mul_mem_of_span_mul_le {M : ProperIntegralVariety F} {W : ValuationSubring F} {y : M.X} (h : BoundedArithmeticTheta M W y) {U : M.X.Opens} {A : Subring F}
    (hU : M.AnalyticGroupCoordinatesAtOne U A) (hA : A ≤ W.toSubring) : y ∈ U := center_mem_open_of_ring_le M h hU.1 hU.2.1 (hU.2.2.1 ▸ hA)

theorem smooth_coordinates_of_affine_open {U : M.X.Opens} (hU : IsAffineOpen U) (h : genericPoint M.X ∈ U) : M.AnalyticGroupCoordinatesAtOne U (ev M h).hom.range := by
  refine ⟨hU, h, irreducible_cover_bound M h, fun y => ⟨fun hy x hx => ?_, fun hy => ?_⟩⟩
  · have hx' : x ∈ M.ι '' exists_polynomial_of_independent_ratios U := by rw [irreducible_cover_bound M h]; exact hx
    obtain ⟨g, hg, rfl⟩ := hx'
    exact ⟨g, ((exists_germ_representative ℚ M.X M.b U h).2.1 g).1 hg y hy, rfl⟩
  · obtain ⟨W, hW⟩ := degree_supermodular_on_lattice M y
    refine center_mem_open_of_ring_le M hW hU h ?_
    rw [irreducible_cover_bound M h]
    exact fun x hx => hW.1 (hy hx)

theorem uniformization_comparison_of_kernel_and_action {X : Scheme.{0}} {B : CommRingCat.{0}} (a : Spec B ⟶ X) [IsOpenImmersion a] :
    ∃ e : Γ(X, a.opensRange) ⟶ B, Function.Bijective e ∧ Spec.map e ≫ (isAffineOpen_opensRange a).fromSpec = a := by
  let j := IsOpenImmersion.isoOfRangeEq a (isAffineOpen_opensRange a).fromSpec
    (by rw [IsAffineOpen.range_fromSpec]; rfl)
  obtain ⟨e, he⟩ := Spec.map_surjective j.hom
  have : IsIso (Spec.map e) := he ▸ inferInstance
  refine ⟨e, ?_, by rw [he]; exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _⟩
  have : IsIso e := isIso_SpecMap_iff.1 this |> fun h => (ConcreteCategory.isIso_iff_bijective e).2 h
  exact ConcreteCategory.bijective_of_isIso e

theorem smooth_local_coordinates_of_open_immersion {P : Scheme.{0}} (c : M.X ⟶ P) [IsClosedImmersion c] {B : CommRingCat.{0}} (a : Spec B ⟶ P)
    [IsOpenImmersion a] (φ : B ⟶ .of F) (h : Spec.map φ ≫ a = field_range_le_of_ratios_generate M ≫ c) :
    M.AnalyticGroupCoordinatesAtOne (c ⁻¹ᵁ a.opensRange) φ.hom.range := by
  have hV := isAffineOpen_opensRange a
  have hU : IsAffineOpen (c ⁻¹ᵁ a.opensRange) := hV.preimage c
  have hη : genericPoint M.X ∈ c ⁻¹ᵁ a.opensRange := by
    obtain ⟨p⟩ : Nonempty (Spec (.of F)) := inferInstance
    refine ⟨Spec.map φ p, ?_⟩
    rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply, single_divisor_apply]
  obtain ⟨e, he, ha⟩ := uniformization_comparison_of_kernel_and_action a
  have key : c.app a.opensRange ≫ ev M hη = e ≫ φ := by
    apply Spec.map_injective
    rw [← cancel_mono hV.fromSpec, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, ha, h,
      c.app_eq_appLE, IsAffineOpen.SpecMap_appLE_fromSpec c hV hU, ← Category.assoc, witt_lift_and_cartier_image]
  convert smooth_coordinates_of_affine_open M hU hη using 1
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨b, rfl⟩ := he.2 b
    exact ⟨_, congrArg (fun f => f.hom b) key⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨b, rfl⟩ := c.app_surjective _ hV b
    exact ⟨_, congrArg (fun f => f.hom b) key.symm⟩

theorem exists_affine_open_presentation {U : M.X.Opens} {A : Subring F} (h : M.AnalyticGroupCoordinatesAtOne U A) : ∃ χ : Spec (.of A) ⟶ M.X,
    IsOpenImmersion χ ∧ Set.range χ = U ∧ Spec.map (CommRingCat.ofHom A.subtype) ≫ χ = field_range_le_of_ratios_generate M := by
  obtain ⟨hU, hη, hA, -⟩ := h
  rw [irreducible_cover_bound M hη] at hA
  have hA := SetLike.coe_injective hA
  subst hA
  let e : Γ(M.X, U) ≅ .of (ev M hη).hom.range := (RingEquiv.ofBijective (ev M hη).hom.rangeRestrict
    ⟨fun a b h => generic_evaluation_injective M hη (congrArg Subtype.val h), (ev M hη).hom.rangeRestrict_surjective⟩).toCommRingCatIso
  refine ⟨Spec.map e.hom ≫ hU.fromSpec, inferInstance, ?_, ?_⟩
  · rw [Scheme.Hom.comp_base, TopCat.coe_comp, (Spec.map e.hom).surjective.range_comp, hU.range_fromSpec]
  · rw [← Category.assoc, ← Spec.map_comp, ← witt_lift_and_cartier_image M hU hη]
    rfl

end w_arith.UniformTestBounds.ValuationSchemes
