import P.ExistsSectionDerivativeMatrix_M83343
import P.NumberFieldCoordinateConditions_M79891
import P.AbsoluteValueProductConditionHolds_M90370

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Scheme

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 SmoothCurve_1 KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

open CategoryTheory prime_independence_condition_holds_2

theorem geometric_fiber_over_residue_field {𝒳 : Scheme.{0}} {F : Type} [Field F] {O : ValuationSubring F} (t : 𝒳 ⟶ Spec (.of O)) (Ω : Type)
    [Field Ω] [Algebra (ResidueField O) Ω] : letI := fiber_residue_algebra t
    Function.Injective fun p : Σ y : plane_polynomial_at_point t, 𝒳.residueField y.1 →ₐ[ResidueField O] Ω =>
      Spec.map (CommRingCat.ofHom p.2.toRingHom) ≫ 𝒳.fromSpecResidueField p.1.1 := by
    let _ := fiber_residue_algebra t
    rintro ⟨y, φ⟩ ⟨y', φ'⟩ h
    have h' : (Scheme.SpecToEquivOfField Ω 𝒳).symm ⟨y.1, CommRingCat.ofHom φ.toRingHom⟩ =
        (Scheme.SpecToEquivOfField Ω 𝒳).symm ⟨y'.1, CommRingCat.ofHom φ'.toRingHom⟩ :=
      h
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

theorem exists_ring_hom_lift_of_range_subset {A R K : Type} [CommRing A] [CommRing R] [CommRing K] (f : A →+* K) (g : R →+* K)
    (hg : Function.Injective g) (h : ∀ a, f a ∈ g.range) : ∃ ψ : A →+* R, ∀ a, g (ψ a) = f a := by
  choose ψ hψ using h
  exact ⟨⟨⟨⟨ψ, hg (by simp [hψ])⟩, fun a b => hg (by simp [hψ])⟩, hg (by simp [hψ]), fun a b => hg (by simp [hψ])⟩, hψ⟩

theorem span_scalar_tower {B K : Type} [CommRing B] [CommRing K] (R : Subring K) (f : B →+* K) (hf : ∀ b, f b ∈ R) {S : Set B}
    (T : Submodule R K) (h : ∀ g ∈ S, f g ∈ T) {g : B} (hg : g ∈ Ideal.span S) {u : K} (hu : u ∈ R) : u * f g ∈ T := by
  refine T.smul_mem ⟨u, hu⟩ (x := f g) ?_
  induction hg using Submodule.span_induction with
  | mem g hg => exact h g hg
  | zero => simp
  | add g g' _ _ h h' => simpa using add_mem h h'
  | smul r g _ h => simpa [Subring.smul_def] using T.smul_mem ⟨_, hf r⟩ h

set_option maxHeartbeats 800000 in
theorem valuation_condition_of_centered_curve : Ari_101 → CenteredValuation → local_differential_generator_condition → discrete_valuation_curve_bound := by
  intro hK hD hP F _ _ C O _ s₀ d hO hd hM
  obtain ⟨ν, 𝒳, _, t, i, m, ⟨h_loc_758, h_loc_24413, h_loc_24806, -, hν⟩, hm, hch, h_loc_18314⟩ := hM
  have := h_loc_758
  have : Finite (ResidueField O) := (hD F O hO).2
  obtain ⟨e, he, hPa⟩ := hP F C O 𝒳 t i hO h_loc_24413 h_loc_24806
  have hPa := hPa d hd
  have hS := hK.sections
  have hC := hK.centre
  choose U θ hxU h_arg_1383 h_loc_3150 using hch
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
  · have sec : ∀ k, ∀ b ∈ B k, e.symm b ∈ exists_polynomial_of_independent_ratios (U (pt k)) := fun k b hb => by
      obtain ⟨f, hf, rfl⟩ : b ∈ e '' exists_polynomial_of_independent_ratios (U (pt k)) := (hB k).2.1 ▸ hb
      rwa [RingEquiv.symm_apply_apply]
    have inj := fun x : 𝒳 => IsFractionRing.injective (𝒳.presheaf.stalk x) 𝒳.functionField
    choose ψ hψ using fun x : 𝒳 => exists_ring_hom_lift_of_range_subset (e.symm.toRingHom.comp ((B (c x)).val.toRingHom.comp
      (Pi.evalRingHom (fun k => B k) (c x)))) _ (inj x) fun a => hloc x _ (hc x) _ (sec _ _ (a (c x)).2)
    replace hψ : ∀ x a, algebraMap _ 𝒳.functionField (ψ x a) = e.symm (a (c x)) := hψ
    have h_loc_12414 : ∀ x a, ψ x (algebraMap O _ a) = ι t x a := fun x a => inj x (by
      rw [hψ, stalk_constant_eq, RingEquiv.symm_apply_eq, he]; rfl)
    have h_loc_20190 : ∀ x (a : O) f, ψ x (a • f) = ι t x a * ψ x f := fun x a f => by rw [Algebra.smul_def, map_mul, h_loc_12414]
    let _ := fiber_residue_algebra t
    have fin : ∀ (Ω : Type) [Field Ω] [Algebra (ResidueField O) Ω],
        Finite (Σ y : plane_polynomial_at_point t, 𝒳.residueField y.1 →ₐ[ResidueField O] Ω) := fun Ω _ _ =>
      ENat.card_lt_top.1 ((elliptic_relation_descent t ν hν Ω).trans_lt (ENat.coe_lt_top ν))
    have alg : ∀ y : plane_polynomial_at_point t, Algebra.IsAlgebraic (ResidueField O) (𝒳.residueField y.1) := fun y =>
      (absolute_value_product_condition_holds.finite_dimensional_of_finite_embeddings _ _ (@Finite.of_injective _ _ (fin (AlgebraicClosure (𝒳.residueField y.1)))
        (fun f => ⟨y, f⟩) fun _ _ h => by simpa using h)).1
    have := fin (AlgebraicClosure (ResidueField O))
    have sum_mul_vec_smul : ∀ (x : 𝒳) z, 𝒳.residue x z = 0 ↔ z ∈ maximalIdeal _ := fun x z => residue_eq_zero_iff z
    refine ⟨{p : Σ y : plane_polynomial_at_point t, 𝒳.residueField y.1 →ₐ[ResidueField O] AlgebraicClosure (ResidueField O) //
      ∀ f ∈ exists_section_derivative_matrix O d B θ', ψ p.1.1 f ∈ maximalIdeal _}, inferInstance,
      fun p => p.1.2.toRingHom.comp ((𝒳.residue p.1.1.1).hom.comp (ψ p.1.1.1)), fun p => m p.1.1.1,
      ⟨inferInstance, ?_, fun p σ => ⟨⟨⟨p.1.1, σ.toAlgHom.comp p.1.2⟩, p.2⟩, fun _ => rfl⟩, fun p => hm _,
        fun p f hf => (congrArg p.1.2 ((sum_mul_vec_smul _ _).2 (p.2 f hf))).trans (map_zero _),
        ?_, ?_⟩, ?_⟩
    · intro p a
      exact (congrArg p.1.2 ((congrArg (𝒳.residue p.1.1.1) (h_loc_12414 _ a)).trans (map_residue_eq_residue_image t _ p.1.1.2.1 a).symm)).trans
        (p.1.2.commutes _)
    · refine fun p => (h_loc_3150 _ _ (hc p.1.1.1)).imp_right fun h a f h0 blo_104 => h a ?_
      obtain ⟨u, hu⟩ := (notMem_maximalIdeal.1 fun h =>
        h0 ((congrArg p.1.2 ((sum_mul_vec_smul _ _).2 h)).trans (map_zero _))).exists_left_inv
      have e1 : constants_1 t a = algebraMap _ 𝒳.functionField u * e.symm ((a • f) (c p.1.1.1)) := by
        rw [← hψ, ← map_mul, h_loc_20190, mul_left_comm, hu, mul_one, stalk_constant_eq]
      refine e1 ▸ span_scalar_tower _ (e.symm.toRingHom.comp (B (c p.1.1.1)).val.toRingHom)
        (fun r => hloc _ _ (hc _) _ (sec _ _ r.2)) _ ?_ ((Ideal.mem_pi _ _).1 blo_104 _) ⟨u, rfl⟩
      rintro g ⟨b, evr_100, blm_100⟩
      refine Submodule.subset_span ⟨_, sec _ b evr_100, ((hB _).2.2.2 _ (sec _ b evr_100)).trans ?_⟩
      rw [RingEquiv.apply_symm_apply, ← blm_100]
      rfl
    · intro T
      have hj := (geometric_fiber_over_residue_field t (AlgebraicClosure (ResidueField O))).comp (Subtype.val_injective
        (p := fun p => ∀ f ∈ exists_section_derivative_matrix O d B θ', ψ p.1.1 f ∈ maximalIdeal _))
      have := h_loc_18314 _ _ (T.map ⟨_, hj⟩) fun q hq => by
        obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hq
        refine ⟨spec_residue_map_compatibility t p.1.1.1 p.1.1.2.1 _ _ fun c => p.1.2.commutes c, ?_⟩
        show ¬RingHom.FormallySmooth (t.stalkMap (𝒳.fromSpecResidueField p.1.1.1 _)).hom
        rw [Scheme.fromSpecResidueField_apply]
        exact p.1.1.2.2
      rw [Finset.sum_map] at this
      refine (Finset.sum_congr rfl fun p _ => ?_).trans_le this
      show _ = (1 / m (𝒳.fromSpecResidueField p.1.1.1 _) : ℝ)
      rw [Scheme.fromSpecResidueField_apply]
    intro hh h0 W hW h_loc_13305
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
      obtain ⟨b, hb, eva_108, -, hinv⟩ := (hB (c (centre W))).2.2.1 (centre W) (hc _) eval2_smul_of_is_homogeneous
      have h1 := h_loc_13305 (e b) (by
        show e b ∈ (B (c (centre W)) : Set C.field)
        rw [(hB _).2.1]; exact ⟨b, hb, rfl⟩)
      have h2 : e ((e.symm (d (e b) / θ' (c (centre W))))⁻¹) ∈ W := hdom.1 hinv
      rw [map_inv₀, RingEquiv.apply_symm_apply] at h2
      rcases (ValuationSubring.mem_nonunits_iff_or _).1 h1 with h0 | h0
      · apply eva_108; rw [h0, map_zero]
      · exact h0 h2
    have blo_104 : ∀ f ∈ exists_section_derivative_matrix O d B θ', ψ (centre W) f ∈ maximalIdeal _ := fun f hf => by
      have key : ∀ g ∈ Ideal.span {g : B (c (centre W)) | ∃ b ∈ B (c (centre W)), (g : C.field) = d b / θ' _},
          W.valuation g < 1 := fun g hg => by
        induction hg using Submodule.span_induction with
        | mem g hg =>
          obtain ⟨b, evr_100, blm_100⟩ := hg
          exact blm_100 ▸ W.mem_nonunits_iff.1 (h_loc_13305 b evr_100)
        | zero => simp
        | add g g' _ _ h h' => exact W.valuation.map_add_lt h h'
        | smul r g _ h =>
          have : e (e.symm r) ∈ W := hdom.1 (hloc _ _ (hc _) _ (sec _ _ r.2))
          exact (map_mul W.valuation (r : C.field) g).trans_lt
            ((mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (by simpa using this))).trans_lt h)
      by_contra h
      obtain ⟨u, hu⟩ := (notMem_maximalIdeal.1 h).exists_left_inv
      have h1 := congrArg (fun z => W.valuation (e (algebraMap _ 𝒳.functionField z))) hu
      simp only [map_mul, map_one, hψ, RingEquiv.apply_symm_apply] at h1
      exact ((mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (hdom.1 ⟨u, rfl⟩))).trans_lt
        (key _ ((Ideal.mem_pi _ _).1 hf _))).ne h1
    let y : plane_polynomial_at_point t := ⟨centre W, hlo_168, eval2_smul_of_is_homogeneous⟩
    have := alg y
    let φ : 𝒳.residueField y.1 →ₐ[ResidueField O] AlgebraicClosure (ResidueField O) := IsAlgClosed.lift
    obtain ⟨z, hz⟩ : ∃ z, z = ψ (centre W) hh := ⟨_, rfl⟩
    have hz' : z ∈ maximalIdeal _ := hz ▸ (sum_mul_vec_smul _ _).1 ((map_eq_zero φ).1 (h0 ⟨⟨y, φ⟩, blo_104⟩))
    show (hh (c (centre W)) : C.field) ∈ W.nonunits
    rw [← e.apply_symm_apply (hh _ : C.field), ← hψ, ← hz]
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

end w_arith.ValuedFieldExtensions_5.Scheme
