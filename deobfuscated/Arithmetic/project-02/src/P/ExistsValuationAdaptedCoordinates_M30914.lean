import P.BoundedLatticePairsOfMem_M14448

noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential SmoothCurve_1 TopologicalSpace
open scoped TensorProduct

namespace polynomial_property_of_valuation

theorem exists_s_integer_to_valuation_subring (hc : witt_homogeneous_certificate.linear_system_solution_quot_size_bound) {A B K M : Type} [CommRing A] [CommRing B] [Algebra A B] [Field K]
    [AddCommGroup M] [Module K M] (δ : Derivation A B B) (hD : relative_derivation_condition_1 δ) (hN : mordell_derivation_hypothesis δ) (φ : B →+* K)
    (hφ : Function.Injective φ) (d : B → M) (ha : ∀ a b, d (a + b) = d a + d b)
    (hl : ∀ a b, d (a * b) = φ a • d b + φ b • d a) (hA : ∀ a, d (algebraMap A B a) = 0) :
    ∃ θ : M, ∀ a, d a = φ (δ a) • θ := by
  let mul_pair_indexed_matrix_apply : Module B M := Module.compHom M φ
  let image_mem_of_dual_frames : Module A M := Module.compHom M (φ.comp (algebraMap A B))
  have : IsScalarTower A B M := ⟨fun a b m => by
    show φ (a • b) • m = φ (algebraMap A B a) • (φ b • m)
    rw [Algebra.smul_def, map_mul, mul_smul]⟩
  let d' : Derivation A B M :=
    { toFun := d
      map_add' := ha
      map_smul' := fun a b => by
        show d (a • b) = φ (algebraMap A B a) • d b
        rw [Algebra.smul_def, hl, hA, smul_zero, add_zero]
      map_one_eq_zero' := by
        have := hA 1
        rwa [map_one] at this
      leibniz' := hl }
  by_cases h0 : ∃ u, δ u ≠ 0
  · obtain ⟨u, hu⟩ := h0
    have hu' : φ (δ u) ≠ 0 := fun h => hu (hφ (by rw [h, map_zero]))
    refine ⟨(φ (δ u))⁻¹ • d u, fun a => ?_⟩
    have h1 : φ (δ u) • d a = φ (δ a) • d u := hc A B δ hD M d' u a
    rw [smul_comm, ← h1, smul_smul, inv_mul_cancel₀ hu', one_smul]
  · push Not at h0
    have hb : Ideal.span (Set.range δ) = ⊥ := Ideal.span_eq_bot.mpr (by rintro _ ⟨u, rfl⟩; exact h0 u)
    have h1 : Algebra.FormallyUnramified A (B ⧸ Ideal.span (Set.range δ)) := hN
    have h2 : Algebra.FormallyUnramified A B := Algebra.FormallyUnramified.of_equiv
      ((Ideal.quotientEquivAlgOfEq A hb).trans (AlgEquiv.quotientBot A B))
    refine ⟨0, fun a => ?_⟩
    rw [smul_zero]
    show d' a = 0
    rw [← d'.liftKaehlerDifferential_comp_D, Subsingleton.elim (D A B a) 0, map_zero]

theorem bijective_prod_of_basis_lifts {X Y : Scheme.{0}} (i : X ⟶ Y) [IsPreimmersion i] [Flat i] (x : X) :
    Function.Bijective (i.stalkMap x) := by
  refine ⟨?_, i.stalkMap_surjective x⟩
  have h := Flat.stalkMap i x
  algebraize [(i.stalkMap x).hom]
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (i x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (i.stalkMap x).hom)
  have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := Y.presheaf.stalk (i x)) (B := X.presheaf.stalk x)
  exact FaithfulSMul.algebraMap_injective (Y.presheaf.stalk (i x)) (X.presheaf.stalk x)

theorem jacobian_common_zero {E A : Type} [Field E] [CommRing A] [Algebra A E] [IsFractionRing A E] (C : SmoothCurve_1 E)
    {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of A)} {i : C.X ⟶ 𝒳} (h : IsPullback i C.hom f (spec (algebraMap A E)))
    (x : C.X) : (f.stalkMap (i x)).hom.FormallySmooth := by
  have p1 : IsPreimmersion (spec (algebraMap A E)) := IsPreimmersion.of_isLocalization (nonZeroDivisors A)
  have f1 : Flat (spec (algebraMap A E)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat E (nonZeroDivisors A))
  have p2 : IsPreimmersion i := MorphismProperty.of_isPullback (P := @IsPreimmersion) h.flip p1
  have f2 : Flat i := MorphismProperty.of_isPullback (P := @Flat) h.flip f1
  have s1 : (C.hom.stalkMap x).hom.FormallySmooth := by
    have : Smooth C.hom := SmoothOfRelativeDimension.smooth 1 C.hom
    rw [← Scheme.Hom.mem_smoothLocus, Scheme.Hom.smoothLocus_eq_top]
    trivial
  have s2 : ((i ≫ f).stalkMap x).hom.FormallySmooth := by
    rw [h.w, Scheme.Hom.stalkMap_comp]
    exact (RingHom.FormallySmooth.of_bijective (bijective_prod_of_basis_lifts _ _)).comp s1
  rw [Scheme.Hom.stalkMap_comp] at s2
  let e := RingEquiv.ofBijective (i.stalkMap x).hom (bijective_prod_of_basis_lifts i x)
  have mul_vec_eq_zero_of_det_ne_zero := s2.comp (RingHom.FormallySmooth.of_bijective (f := e.symm.toRingHom) e.symm.bijective)
  have determinant_product_equations_of_pos : (f.stalkMap (i x)).hom = e.symm.toRingHom.comp (f.stalkMap (i x) ≫ i.stalkMap x).hom :=
    RingHom.ext fun a => (e.symm_apply_apply _).symm
  exact determinant_product_equations_of_pos ▸ mul_vec_eq_zero_of_det_ne_zero

variable {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (t : 𝒳 ⟶ Spec (.of A)) (U : 𝒳.Opens)

def exists_scaled_comparison_maps : A →+* Γ(𝒳, U) := ((Scheme.ΓSpecIso (.of A)).inv ≫ t.appLE ⊤ U (by simp)).hom

theorem germ_scaled_map_eq_constant [IsIntegral 𝒳] (h : genericPoint 𝒳 ∈ U) (a : A) :
    (𝒳.presheaf.germ U _ h).hom (exists_scaled_comparison_maps t U a) = constants_1 t a := by
  simp only [exists_scaled_comparison_maps, constants_1, Scheme.Hom.appTop]
  exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

theorem mem_basic_open_iff_not_mem (a : A) (y : 𝒳) (hy : y ∈ U) : y ∈ 𝒳.basicOpen (exists_scaled_comparison_maps t U a) ↔ a ∉ (t y).asIdeal := by
  have e : U ≤ t ⁻¹ᵁ ⊤ := le_top
  change y ∈ 𝒳.basicOpen (t.appLE ⊤ U e ((Scheme.ΓSpecIso (.of A)).inv a)) ↔ _
  rw [Scheme.basicOpen_appLE, basicOpen_eq_of_affine]
  exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩

theorem spec_map_comparison_eq (hU : IsAffineOpen U) : Spec.map (CommRingCat.ofHom (exists_scaled_comparison_maps t U)) = hU.fromSpec ≫ t := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec t (isAffineOpen_top _) hU (by simp),
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec]
  simp [exists_scaled_comparison_maps]

theorem finite_type_of_affine_open [LocallyOfFiniteType t] (hU : IsAffineOpen U) : (exists_scaled_comparison_maps t U).FiniteType := by
  have h := HasRingHomProperty.appLE @LocallyOfFiniteType t ‹_›
    ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
  exact RingHom.FiniteType.comp h (RingHom.FiniteType.of_surjective _
    (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm.surjective)

theorem affine_open_base_change (h_loc_10644 : GeometricallyReduced t) (hU : IsAffineOpen U) (k : Type) [Field k] [Algebra A k] :
    letI : Algebra A Γ(𝒳, U) := (exists_scaled_comparison_maps t U).toAlgebra
    _root_.IsReduced (Γ(𝒳, U) ⊗[A] k) := by
  let : Algebra A Γ(𝒳, U) := (exists_scaled_comparison_maps t U).toAlgebra
  let y : Spec (.of k) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A k))
  have h1 : IsReduced (Limits.pullback t y) :=
    h_loc_10644.geometrically_isReduced y _ _ (IsPullback.of_hasPullback _ _)
  have h2 : IsReduced (Limits.pullback hU.fromSpec (Limits.pullback.fst t y)) :=
    isReduced_of_isOpenImmersion (Limits.pullback.snd _ _)
  have h3 : IsReduced (Limits.pullback (hU.fromSpec ≫ t) y) :=
    isReduced_of_isOpenImmersion (Limits.pullbackRightPullbackFstIso t y hU.fromSpec).inv
  have hs : Spec.map (CommRingCat.ofHom (algebraMap A Γ(𝒳, U))) = hU.fromSpec ≫ t :=
    spec_map_comparison_eq t U hU
  have h4 : IsReduced
      (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap A Γ(𝒳, U)))) y) :=
    isReduced_of_isOpenImmersion (Limits.pullback.congrHom hs rfl).hom
  have h5 : IsReduced (Spec (.of (Γ(𝒳, U) ⊗[A] k))) :=
    isReduced_of_isOpenImmersion (pullbackSpecIso A Γ(𝒳, U) k).inv
  exact (affine_isReduced_iff _).mp h5

theorem exists_valuation_adapted_coordinates {T : Scheme.{0}} [IsIntegral 𝒳] (π : 𝒳 ⟶ T) {V : T.Opens} (e : U ≤ π ⁻¹ᵁ V) (g : genericPoint 𝒳 ∈ U)
    (a : Γ(T, V)) : ∃ r : Base π, (𝒳.presheaf.germ U _ g (π.appLE V U e a) : 𝒳.functionField) =
      algebraMap (Base π) 𝒳.functionField r := by
  refine ⟨T.presheaf.germ V _ (e g) a, ?_⟩
  change (𝒳.presheaf.germ U _ g).hom ((π.appLE V U e).hom a) =
    (π.stalkMap _).hom ((T.presheaf.germ V _ (e g)).hom a)
  refine Eq.trans ?_ (Scheme.Hom.germ_stalkMap_apply π V (genericPoint 𝒳) (e g) a).symm
  exact 𝒳.presheaf.germ_res_apply (homOfLE e) _ g _

theorem exists_constants_div_eq_base [IsIntegral 𝒳] (r : Base t) :
    ∃ a s, algebraMap (Base t) 𝒳.functionField r = constants_1 t a / constants_1 t s := by
  have hA : IsAffineOpen (⊤ : (Spec (.of A)).Opens) := isAffineOpen_top _
  let x0 : (⊤ : (Spec (.of A)).Opens) := ⟨t (genericPoint 𝒳), trivial⟩
  let := (Spec (.of A)).presheaf.algebra_section_stalk x0
  have hL := hA.isLocalization_stalk x0
  let ψ : (Spec (.of A)).presheaf.stalk x0 →+* 𝒳.functionField := (t.stalkMap (genericPoint 𝒳)).hom
  have h1 : ∀ c : Γ(Spec (.of A), ⊤), ψ (algebraMap Γ(Spec (.of A), ⊤) ((Spec (.of A)).presheaf.stalk x0) c) =
      constants_1 t ((Scheme.ΓSpecIso (.of A)).hom c) := by
    intro c
    simp only [constants_1, CommRingCat.hom_comp, RingHom.comp_apply, Iso.hom_inv_id_apply]
    exact Scheme.Hom.germ_stalkMap_apply t ⊤ (genericPoint 𝒳) trivial c
  revert r
  intro (r : (Spec (.of A)).presheaf.stalk x0)
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (hA.primeIdealOf x0).asIdeal.primeCompl r
  have eva_108 : ψ (algebraMap Γ(Spec (.of A), ⊤) ((Spec (.of A)).presheaf.stalk x0) s) ≠ 0 :=
    ((IsLocalization.map_units ((Spec (.of A)).presheaf.stalk x0) s).map ψ).ne_zero
  refine ⟨(Scheme.ΓSpecIso (.of A)).hom a, (Scheme.ΓSpecIso (.of A)).hom s, ?_⟩
  rw [← h1, ← h1, eq_div_iff eva_108]
  exact (map_mul ψ r _).symm.trans (congrArg ψ hs)

theorem exists_local_differential_representative (hc : witt_homogeneous_certificate.linear_system_solution_quot_size_bound) {T : Scheme.{0}} [IsIntegral 𝒳] (π : 𝒳 ⟶ T) (g : genericPoint 𝒳 ∈ U) {δ}
    (h : AnalyticGroupCoordinatesAtOne π U δ) : ∃ θ, regular_differential_on π U θ ∧ ∀ a, D (Base π) 𝒳.functionField
      (𝒳.presheaf.germ U _ g a) = (𝒳.presheaf.germ U _ g (δ a) : 𝒳.functionField) • θ := by
  obtain ⟨V, e, hU, hV, d, hd, hD, hN⟩ := h
  let := (π.appLE V U e).hom.toAlgebra
  let exists_congruent_lift_of_small_coordinates : Γ(𝒳, U) →+* 𝒳.functionField := (𝒳.presheaf.germ U _ g).hom
  obtain ⟨θ, hθ⟩ := exists_s_integer_to_valuation_subring hc d hD hN exists_congruent_lift_of_small_coordinates (germ_injective_of_isIntegral 𝒳 _ g)
    (fun a => D (Base π) 𝒳.functionField (exists_congruent_lift_of_small_coordinates a)) (fun a b => by simp)
    (fun a b => by rw [map_mul, Derivation.leibniz]) (fun a => by
      obtain ⟨r, hr⟩ := exists_valuation_adapted_coordinates U π e g a
      exact (congrArg _ hr).trans ((D (Base π) 𝒳.functionField).map_algebraMap r))
  exact ⟨θ, ⟨V, e, g, hU, hV, d, hD, hN, hθ⟩, fun a => hd a ▸ hθ a⟩

end polynomial_property_of_valuation

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
