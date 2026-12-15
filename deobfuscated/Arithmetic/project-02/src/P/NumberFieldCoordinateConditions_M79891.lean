import P.Closed_M25736

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Scheme

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 SmoothCurve_1 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace prime_independence_condition_holds_2

open CategoryTheory IsLocalRing

lemma inv_mem_of_residue_ne_zero {K : Type} [Field K] (W : ValuationSubring K) {f : K} (hf : f ∈ W)
    (hn : f ∉ W.nonunits) : f⁻¹ ∈ W := by
  rw [ValuationSubring.mem_nonunits_iff, not_lt] at hn
  have h1 : W.valuation f = 1 := le_antisymm ((W.valuation_le_one_iff f).2 hf) hn
  rw [← W.valuation_le_one_iff, map_inv₀, h1, inv_one]

lemma valuation_eq_one_of_off_boundary {K : Type} [Field K] (W : ValuationSubring K) {f : K} (hf : f ∈ W)
    (hf' : f⁻¹ ∈ W) (h0 : f ≠ 0) : W.valuation f = 1 := by
  have hu : IsUnit (⟨f, hf⟩ : W) :=
    ⟨⟨⟨f, hf⟩, ⟨f⁻¹, hf'⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩,
      rfl⟩
  exact (W.valuation_eq_one_iff _).1 hu

variable {𝒳 : Scheme.{0}}

def ι {R : Type} [CommRing R] (t : 𝒳 ⟶ Spec (.of R)) (x : 𝒳) : R →+* 𝒳.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ 𝒳.presheaf.germ ⊤ x trivial).hom

lemma stalk_constant_eq [IsIntegral 𝒳] {R : Type} [CommRing R] (t : 𝒳 ⟶ Spec (.of R)) (x : 𝒳) (a : R) :
    algebraMap (𝒳.presheaf.stalk x) 𝒳.functionField (ι t x a) = constants_1 t a := by
  change ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ 𝒳.presheaf.germ ⊤ x trivial ≫
    𝒳.presheaf.stalkSpecializes ((genericPoint_spec 𝒳).specializes trivial)).hom a = _
  erw [TopCat.Presheaf.germ_stalkSpecializes]
  rfl


def Num_100 {F : Type} [Field F] {O : ValuationSubring F} (t : 𝒳 ⟶ Spec (.of O)) (x : 𝒳) : Prop :=
  ∀ a ∈ maximalIdeal O, ι t x a ∈ maximalIdeal (𝒳.presheaf.stalk x)

section
variable {F : Type} [Field F] {O : ValuationSubring F} (t : 𝒳 ⟶ Spec (.of O))

lemma is_local_hom_residue_comp (x : 𝒳) (hx : Num_100 t x) : IsLocalHom ((𝒳.residue x).hom.comp (ι t x)) := by
  constructor
  intro a ha
  by_contra h
  have hm : a ∈ maximalIdeal O := (mem_maximalIdeal a).2 h
  have h0 := (residue_eq_zero_iff _).2 (hx a hm)
  have : (𝒳.residue x).hom.comp (ι t x) a = 0 := h0
  rw [this] at ha
  exact not_isUnit_zero ha

def hypersurface_bound_of_jacobian (x : 𝒳) (hx : Num_100 t x) : ResidueField O →+* 𝒳.residueField x :=
  haveI := is_local_hom_residue_comp t x hx
  ResidueField.lift ((𝒳.residue x).hom.comp (ι t x))

lemma map_residue_eq_residue_image (x : 𝒳) (hx : Num_100 t x) (a : O) :
    hypersurface_bound_of_jacobian t x hx (residue O a) = 𝒳.residue x (ι t x a) := by
  have := is_local_hom_residue_comp t x hx
  exact ResidueField.lift_residue_apply _ a

lemma spec_residue_map_compatibility (x : 𝒳) (hx : Num_100 t x) (Ω : Type) [Field Ω] [Algebra (ResidueField O) Ω]
    (φ : 𝒳.residueField x →+* Ω) (hφ : ∀ c, φ (hypersurface_bound_of_jacobian t x hx c) = algebraMap _ Ω c) :
    (Spec.map (CommRingCat.ofHom φ) ≫ 𝒳.fromSpecResidueField x) ≫ t =
      spec ((algebraMap (ResidueField O) Ω).comp (residue O)) := by
  rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
  simp only [← Spec.map_comp]
  rw [Spec.map_inj]
  simp only [Category.assoc]
  erw [Scheme.Spec.algebraMap_residueFieldIso_inv_assoc]
  simp only [Scheme.residue_residueFieldMap_assoc]
  erw [Scheme.Hom.germ_stalkMap_assoc]
  ext a
  rw [CommRingCat.hom_ofHom, RingHom.comp_apply, ← hφ, map_residue_eq_residue_image]
  rfl
end

section
variable {F : Type} [Field F] {O : ValuationSubring F} (t : 𝒳 ⟶ Spec (.of O))

abbrev plane_polynomial_at_point : Type := {x : 𝒳 // Num_100 t x ∧ ¬(t.stalkMap x).hom.FormallySmooth}

@[reducible] def fiber_residue_algebra : ∀ y : plane_polynomial_at_point t, Algebra (ResidueField O) (𝒳.residueField y.1) :=
  fun y => (hypersurface_bound_of_jacobian t y.1 y.2.1).toAlgebra

lemma elliptic_relation_descent (ν : ℕ) (hν : ∀ (k : Type) [Field k] (s : Spec (.of k) ⟶ Spec (.of O)),
      {p : Spec (.of k) ⟶ 𝒳 | p ≫ t = s ∧
        ¬(t.stalkMap (p (IsLocalRing.closedPoint k))).hom.FormallySmooth}.encard ≤ ν)
    (Ω : Type) [Field Ω] [Algebra (ResidueField O) Ω] :
    letI := fiber_residue_algebra t
    ENat.card (Σ y : plane_polynomial_at_point t, 𝒳.residueField y.1 →ₐ[ResidueField O] Ω) ≤ ν := by
  let _ := fiber_residue_algebra t
  set s := spec ((algebraMap (ResidueField O) Ω).comp (residue O))
  let j : (Σ y : plane_polynomial_at_point t, 𝒳.residueField y.1 →ₐ[ResidueField O] Ω) →
      {p : Spec (.of Ω) ⟶ 𝒳 | p ≫ t = s ∧
        ¬(t.stalkMap (p (IsLocalRing.closedPoint Ω))).hom.FormallySmooth} := fun h_arg_5106 =>
    ⟨Spec.map (CommRingCat.ofHom h_arg_5106.2.toRingHom) ≫ 𝒳.fromSpecResidueField h_arg_5106.1.1, by
      refine ⟨spec_residue_map_compatibility t h_arg_5106.1.1 h_arg_5106.1.2.1 Ω _ (fun c => h_arg_5106.2.commutes c), ?_⟩
      show ¬RingHom.FormallySmooth (t.stalkMap (𝒳.fromSpecResidueField h_arg_5106.1.1
        (Spec.map (CommRingCat.ofHom h_arg_5106.2.toRingHom) (IsLocalRing.closedPoint Ω)))).hom
      rw [Scheme.fromSpecResidueField_apply]
      exact h_arg_5106.1.2.2⟩
  have hj : Function.Injective j := by
    rintro ⟨y, φ⟩ ⟨y', φ'⟩ h
    have h' : (Scheme.SpecToEquivOfField Ω 𝒳).symm ⟨y.1, CommRingCat.ofHom φ.toRingHom⟩ =
        (Scheme.SpecToEquivOfField Ω 𝒳).symm ⟨y'.1, CommRingCat.ofHom φ'.toRingHom⟩ :=
      congrArg Subtype.val h
    have h2 := (Scheme.SpecToEquivOfField Ω 𝒳).symm.injective h'
    rw [Scheme.SpecToEquivOfField_eq_iff] at h2
    obtain ⟨e1, e2⟩ := h2
    have : y = y' := Subtype.ext e1
    subst this
    simp only [Scheme.residueFieldCongr_refl, Iso.refl_hom] at e2
    have spe_100 := congrArg CommRingCat.Hom.hom e2
    have : φ = φ' := AlgHom.coe_ringHom_injective spe_100
    subst this
    rfl
  calc _ ≤ ENat.card {p : Spec (.of Ω) ⟶ 𝒳 | p ≫ t = s ∧
        ¬(t.stalkMap (p (IsLocalRing.closedPoint Ω))).hom.FormallySmooth} :=
        ENat.card_le_card_of_injective hj
    _ ≤ ν := hν Ω s
end

lemma frame_generator_lift_property [IsIntegral 𝒳] {T : Scheme.{0}} {π : 𝒳 ⟶ T} {U : 𝒳.Opens} {θ}
    (h : regular_differential_on π U θ) :
    genericPoint 𝒳 ∈ U := by
  obtain ⟨V, hUV, g, -⟩ := h
  exact g

open CategoryTheory IsLocalRing in
theorem prime_specialization_of_uniformizer : affine_ratio_cover_of_prime_independence := by
  intro hK hD hE hP F _ _ C O ν d hO hd hM
  obtain ⟨𝒳, _, t, i, h_loc_758, h_loc_24413, h_loc_24806, hch, hν⟩ := hM
  have := h_loc_758
  have : Finite (ResidueField O) := (hD F O hO).2
  obtain ⟨e, he, hPa⟩ := hP F C O 𝒳 t i hO h_loc_24413 h_loc_24806
  have hPa := hPa d hd
  have hS := hK.sections
  have hC := hK.centre
  choose U θ hxU h_arg_1383 using hch
  have : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace t
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => ((U x : 𝒳.Opens) : Set 𝒳))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.2 ⟨x, hxU x⟩)
  let n := s.card
  let pt : Fin n → 𝒳 := fun k => (s.equivFin.symm k).1
  choose B θ' hB using fun k => hPa (U (pt k)) (θ (pt k)) (h_arg_1383 (pt k))
  have hc : ∀ x : 𝒳, ∃ k, x ∈ U (pt k) := by
    intro x
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
    exact ⟨s.equivFin ⟨z, hz⟩, by simpa [pt] using hxz⟩
  choose c hc using hc
  let centre : ValuationSubring C.field → 𝒳 := fun W =>
    Classical.epsilon fun x =>
      Dominates_1 (W.comap e.toRingHom) (localRing_1 (X := 𝒳) x : Set 𝒳.functionField)
  have h_loc_20637 : ∀ W : ValuationSubring C.field, UniformSectionFrameBounds O W →
      Dominates_1 (W.comap e.toRingHom) (localRing_1 (centre W) : Set 𝒳.functionField) := by
    intro W hW
    refine Classical.epsilon_spec (p := fun x => Dominates_1 (W.comap e.toRingHom)
      (localRing_1 (X := 𝒳) x : Set 𝒳.functionField)) ?_
    refine (hC O 𝒳 t (W.comap e.toRingHom) fun a => ?_).exists
    rw [ValuationSubring.mem_comap]
    change e (constants_1 t a) ∈ W
    rw [he, hW]
    exact a.2
  have hloc : ∀ (x : 𝒳) (k : Fin n), x ∈ U (pt k) → ∀ f ∈ exists_polynomial_of_independent_ratios (U (pt k)), f ∈ localRing_1 x :=
    fun x k hx f hf => ((hS O 𝒳 t _ (frame_generator_lift_property (h_arg_1383 (pt k)))).2.1 f).1 hf x hx
  refine ⟨n, B, θ', fun W => c (centre W), fun k => (hB k).1, ?_, ?_⟩
  · intro W hW b hb
    have hb' : b ∈ e '' exists_polynomial_of_independent_ratios (U (pt (c (centre W)))) := by rw [← (hB _).2.1]; exact hb
    obtain ⟨f, hf, rfl⟩ := hb'
    exact (h_loc_20637 W hW).1 (hloc _ _ (hc _) f hf)
  · intro hh h_loc_16671
    have hmem : ∀ (k : Fin (ν + 1)) (y : plane_polynomial_at_point t), e.symm (hh k (c y.1)) ∈ localRing_1 y.1 := by
      intro k y
      have h1 : hh k (c y.1) ∈ e '' exists_polynomial_of_independent_ratios (U (pt (c y.1))) := by
        rw [← (hB _).2.1]; exact h_loc_16671 k _
      obtain ⟨f, hf, hfe⟩ := h1
      rw [← hfe, RingEquiv.symm_apply_apply]
      exact hloc _ _ (hc _) f hf
    choose σ hσ using fun k y => RingHom.mem_range.1 (hmem k y)
    let _ := fiber_residue_algebra t
    have hli := hE (ResidueField O) (plane_polynomial_at_point t) (fun y => 𝒳.residueField y.1) ν (elliptic_relation_descent t ν hν)
      (fun k y => 𝒳.residue y.1 (σ k y))
    rw [Fintype.not_linearIndependent_iff] at hli
    obtain ⟨g, hg, com_109, matrix_comparison_of_local_data⟩ := hli
    choose a ha using fun k => residue_surjective (g k)
    refine ⟨a, ⟨com_109, ?_⟩, ?_⟩
    · by_contra hu
      apply matrix_comparison_of_local_data
      rw [← ha, residue_eq_zero_iff, mem_maximalIdeal]
      exact hu
    intro W hW h_loc_13305
    have hdom := h_loc_20637 W hW
    have hlo_168 : Num_100 t (centre W) := by
      intro a' ha'
      by_contra hn
      rw [notMem_maximalIdeal] at hn
      obtain ⟨u, hu⟩ := hn
      have hinv : (constants_1 t a')⁻¹ ∈ localRing_1 (centre W) := by
        refine ⟨(↑u⁻¹ : 𝒳.presheaf.stalk (centre W)), ?_⟩
        rw [← stalk_constant_eq, ← hu]
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← map_mul, Units.inv_mul, map_one]
      have h2 : e ((constants_1 t a')⁻¹) ∈ W := hdom.1 hinv
      rw [map_inv₀, he, ← map_inv₀, hW] at h2
      have h0 : (a' : F) ≠ 0 := by
        intro h0
        have : a' = 0 := Subtype.ext h0
        rw [this, map_zero] at hu
        exact u.ne_zero hu
      apply (mem_maximalIdeal a').1 ha'
      exact ⟨⟨a', ⟨(a' : F)⁻¹, h2⟩, Subtype.ext (mul_inv_cancel₀ h0),
        Subtype.ext (inv_mul_cancel₀ h0)⟩, rfl⟩
    have eval2_smul_of_is_homogeneous : ¬(t.stalkMap (centre W)).hom.FormallySmooth := by
      intro eval2_smul_of_is_homogeneous
      obtain ⟨b, hb, eva_108, -, hinv⟩ := (hB (c (centre W))).2.2 (centre W) (hc _) eval2_smul_of_is_homogeneous
      have h1 := h_loc_13305 (e b) (by
        show e b ∈ (B (c (centre W)) : Set C.field)
        rw [(hB _).2.1]; exact ⟨b, hb, rfl⟩)
      have h2 : e ((e.symm (d (e b) / θ' (c (centre W))))⁻¹) ∈ W := hdom.1 hinv
      rw [map_inv₀, RingEquiv.apply_symm_apply] at h2
      rcases (ValuationSubring.mem_nonunits_iff_or _).1 h1 with h0 | h0
      · apply eva_108; rw [h0, map_zero]
      · exact h0 h2
    let y : plane_polynomial_at_point t := ⟨centre W, hlo_168, eval2_smul_of_is_homogeneous⟩
    have hz := congrFun hg y
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hz
    let z := ∑ k, ι t (centre W) (a k) * σ k y
    have hz' : z ∈ maximalIdeal _ := by
      rw [← residue_eq_zero_iff]
      have hk : ∀ k, g k • (𝒳.residue y.1 (σ k y) : 𝒳.residueField y.1) =
          𝒳.residue y.1 (ι t y.1 (a k) * σ k y) := by
        intro k
        rw [Algebra.smul_def, map_mul, ← ha k]
        change hypersurface_bound_of_jacobian t (centre W) hlo_168 (residue O (a k)) * _ = _
        rw [map_residue_eq_residue_image]
      simp only [hk] at hz
      change 𝒳.residue (centre W) z = 0
      rw [← hz, map_sum]
    have com_102 : (∑ k, a k • hh k) (c (centre W)) =
        e (algebraMap (𝒳.presheaf.stalk (centre W)) 𝒳.functionField z) := by
      rw [Finset.sum_apply, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_mul, stalk_constant_eq, he, hσ k y, RingEquiv.apply_symm_apply]
      rfl
    show (∑ k, a k • hh k) (c (centre W)) ∈ W.nonunits
    rw [com_102]
    by_contra hn
    have h_le_1280 : algebraMap _ 𝒳.functionField z ∈ localRing_1 (centre W) := ⟨z, rfl⟩
    have h_mem_2367 : e (algebraMap _ 𝒳.functionField z) ∈ W := hdom.1 h_le_1280
    have h_loc_8250 := inv_mem_of_residue_ne_zero W h_mem_2367 hn
    have eva_108 : algebraMap _ 𝒳.functionField z ≠ 0 := by
      intro h0
      apply hn
      rw [h0, map_zero]
      exact (ValuationSubring.mem_nonunits_iff_or _).2 (Or.inl rfl)
    have wed_100 : (W.comap e.toRingHom).valuation (algebraMap _ _ z) = 1 := by
      refine valuation_eq_one_of_off_boundary _ (hdom.1 h_le_1280) ?_ eva_108
      rw [ValuationSubring.mem_comap]
      change e _ ∈ W
      rw [map_inv₀]
      exact h_loc_8250
    obtain ⟨w, hw⟩ := hdom.2 _ h_le_1280 wed_100
    have hzw : z * w = 1 := IsFractionRing.injective (𝒳.presheaf.stalk (centre W)) 𝒳.functionField
      (by rw [map_mul, hw, mul_inv_cancel₀ eva_108, map_one])
    exact (mem_maximalIdeal z).1 hz' (isUnit_iff_exists_inv.2 ⟨w, hzw⟩)

end prime_independence_condition_holds_2


theorem prime_independence_condition_holds_2 : affine_ratio_cover_of_prime_independence := by
  exact prime_independence_condition_holds_2.prime_specialization_of_uniformizer

end w_arith.ValuedFieldExtensions_5.Scheme
