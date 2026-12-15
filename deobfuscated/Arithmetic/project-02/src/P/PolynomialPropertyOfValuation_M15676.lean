import P.ExistsValuationAdaptedCoordinates_M30914
import P.ExistsScaledComparisonMaps_M12067
import P.ArithmeticNormConditionHolds_M05806
import P.ArithmeticNormBoundOfCurveHypotheses_M60692
import P.ArithmeticNormComparisonOfCurveHypothe_M27347

noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential SmoothCurve_1 TopologicalSpace
open scoped TensorProduct

open polynomial_property_of_valuation in
theorem polynomial_property_of_valuation : integral_valuation_implication := by
  intro exists_map_of_projective_relations hI E A _ _ _ _ _ _ C _ _ 𝒳 t i hM d hd U δ' h hch
  obtain ⟨_, e, hg, hc, hr, hloc, hrange⟩ := hI E A C 𝒳 t i hM
  have := hM.proper
  have hη : genericPoint 𝒳 ∈ U := hg ▸ h
  obtain ⟨V, hUV, hU, hV, δ, prime_measure_eq_3, h_le_2837, h_loc_17525⟩ := hch
  let := (t.appLE V U hUV).hom.toAlgebra
  have hUne : Nonempty U := ⟨⟨_, hη⟩⟩
  let : Algebra A Γ(𝒳, U) := (exists_scaled_comparison_maps t U).toAlgebra
  let γ : Γ(𝒳, U) →+* C.field := exists_algebraically_closed_lift C i U h
  have hγ : ∀ a, e (𝒳.presheaf.germ U _ hη a) = γ a := hr U hη h
  have h_inj_112 : Function.Injective γ := fun a b hab =>
    germ_injective_of_isIntegral 𝒳 _ hη (e.injective (by rw [hγ, hγ, hab]))
  have h_loc_11036 : ∀ a : A, γ (exists_scaled_comparison_maps t U a) = algebraMap A C.field a := fun a => by
    rw [← hγ, ← hc]
    exact congrArg e (germ_scaled_map_eq_constant t U hη a)
  let ψ : Γ(𝒳, U) →ₐ[A] C.field := { γ with commutes' := h_loc_11036 }
  have h_mem_290 : ∀ a, γ a ∈ ψ.range := fun a => ⟨a, rfl⟩
  obtain ⟨hS1, hS2, h_le_7919⟩ := exists_map_of_projective_relations.sections A 𝒳 t U hη
  obtain ⟨root_relations, integral_polynomial_data_1⟩ := h_le_7919 hU
  obtain ⟨-, eL, hme_113⟩ := exists_map_of_projective_relations.dedekind_domain_data E C
  have h_loc_21316 := (exists_map_of_projective_relations.SchemeConstruction 𝒳).2.2 U hη
  have h_loc_15537 : ∀ a : A, e (constants_1 t a) = algebraMap E C.field (algebraMap A E a) := fun a => by
    rw [hc, IsScalarTower.algebraMap_apply A E C.field]
  have h_loc_1941 : ∀ a : A, a ≠ 0 → constants_1 t a ≠ 0 := fun a ha h0 => by
    have := h_loc_15537 a
    rw [h0, map_zero, eq_comm, map_eq_zero_iff _ (algebraMap E C.field).injective,
      map_eq_zero_iff _ (IsFractionRing.injective A E)] at this
    exact ha this
  have hmem : ∀ x f, f ∈ (eL x).1 ↔ e.symm f ∈ localRing_1 (i x) := fun x f => by
    rw [← hloc x, e.apply_symm_apply]
    show f ∈ (eL x).1.toSubring ↔ _
    rw [(hme_113 x).1]
  have h_loc_11024 : ∀ x, i x ∈ U → (ψ.range : Set C.field) ⊆ (eL x).1 := fun x hx b hb => by
    obtain ⟨s, rfl⟩ := hb
    refine (hmem x _).mpr ?_
    change e.symm (γ s) ∈ _
    rw [← hγ, e.symm_apply_apply]
    exact (h_loc_21316 s _ hx).1
  have h_loc_19293 : IsFractionRing ψ.range C.field := by
    have : FaithfulSMul ψ.range C.field :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
    have hfr := functionField_isFractionRing_of_isAffineOpen 𝒳 U hU
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨a, b, -, hab⟩ := IsFractionRing.div_surjective (A := Γ(𝒳, U)) (e.symm z)
    refine ⟨ψ.rangeRestrict a, ψ.rangeRestrict b, ?_⟩
    have : z = e (e.symm z) := (e.apply_symm_apply z).symm
    rw [this, ← hab, map_div₀]
    exact congrArg₂ (· / ·) (hγ a) (hγ b)
  obtain ⟨θ, hφ⟩ := exists_s_integer_to_valuation_subring exists_map_of_projective_relations.cramer δ h_le_2837 h_loc_17525 γ h_inj_112 (fun a => d (γ a)) (fun a b => by simp)
    (fun a b => by rw [map_mul, Derivation.leibniz]) (fun a => by
      obtain ⟨r, hr⟩ := exists_valuation_adapted_coordinates U t hUV hη a
      obtain ⟨x, y, hxy⟩ := exists_constants_div_eq_base t r
      have : γ (algebraMap _ _ a) = algebraMap E C.field (algebraMap A E x / algebraMap A E y) := by
        rw [← hγ, map_div₀, ← h_loc_15537, ← h_loc_15537, ← map_div₀, ← hxy]
        exact congrArg e hr
      rw [this, Derivation.map_algebraMap])
  simp only [smul_eq_mul] at hφ
  have h_loc_2167 : ¬ ∀ a, d (γ a) = 0 := by
    intro h
    apply hd
    ext z
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := ψ.range) z
    rw [Derivation.zero_apply]
    have hy0 : algebraMap ψ.range C.field y ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
    obtain ⟨a, ha⟩ := x.2
    obtain ⟨b, hb⟩ := y.2
    refine Scheme.arithmetic_norm_condition_holds.derivation_eq_zero_of_mul_eq d hy0 (div_mul_cancel₀ _ hy0) ?_ ?_
    · show d (x : C.field) = 0
      rw [← ha]; exact h a
    · show d (y : C.field) = 0
      rw [← hb]; exact h b
  have h_ne_zero_749 : θ ≠ 0 := fun h0 => h_loc_2167 fun a => by rw [hφ a, h0, mul_zero]
  have hex : ∃ b, γ (δ b) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h_loc_2167 fun a => by rw [hφ a, hc a, zero_mul]
  have h_loc_9197 : ∀ a ∈ ψ.range, d a / θ ∈ ψ.range := by
    rintro _ ⟨x, rfl⟩
    change d (γ x) / θ ∈ _
    rw [hφ x, mul_div_cancel_right₀ _ h_ne_zero_749]
    exact h_mem_290 _
  have hft : Algebra.FiniteType Γ(Spec (.of A), V) Γ(𝒳, U) := by
    obtain ⟨n, P, -⟩ := h_le_2837
    exact P.toGenerators.finiteType
  have h_loc_20637 : ∀ W : ValuationSubring C.field, SmoothCurve_1.Over E W → (ψ.range : Set C.field) ⊆ W →
      ∃ x, i x ∈ U ∧ ∀ z, z ∈ W ↔ e.symm z ∈ localRing_1 (i x) := by
    intro W hW h_mem_1894
    let W' : ValuationSubring 𝒳.functionField := W.comap e.toRingHom
    have h_subset_12 : exists_polynomial_of_independent_ratios U ⊆ W' := by
      rintro _ ⟨_, s, rfl⟩
      show e _ ∈ W
      rw [hγ]
      exact h_mem_1894 (h_mem_290 s)
    obtain ⟨y, hyU, h_arg_420, h_loc_3374⟩ := integral_polynomial_data_1 W' h_subset_12
    have hyr : y ∈ Set.range i := (hrange y).mpr ((Submodule.eq_bot_iff _).mpr fun a hay => by
      by_contra ha
      refine (mem_basic_open_iff_not_mem t U a y hyU).mp ((h_loc_21316 _ y hyU).2.mp ?_) hay
      erw [germ_scaled_map_eq_constant t U hη a]
      refine ⟨h_loc_1941 a ha, (hS2 _).mp (hS1 a) y hyU, ?_⟩
      apply h_loc_3374 _ ((hS2 _).mp (hS1 a) y hyU)
      rw [Scheme.number_field_abs_value_bound.valuation_of_nonzero_constant_coeff W' (h_loc_1941 a ha)]
      constructor
      · show e (constants_1 t a) ∈ W
        rw [h_loc_15537]; exact hW _
      · show e (constants_1 t a)⁻¹ ∈ W
        rw [map_inv₀, h_loc_15537, ← map_inv₀]; exact hW _)
    obtain ⟨x, rfl⟩ := hyr
    have hVW : ∀ f ∈ (eL x).1, f ∈ W := fun f hf => by
      have := h_arg_420 ((hmem x f).mp hf)
      simpa [W'] using this
    refine ⟨x, hyU, fun z => ⟨fun hz => (hmem x z).mp ?_, fun hz => hVW z ((hmem x z).mpr hz)⟩⟩
    rcases (eL x).1.mem_or_inv_mem z with h | h
    · exact h
    by_cases h_loc_8439 : z = 0
    · rw [h_loc_8439]; exact zero_mem _
    have wed_100 : W'.valuation (e.symm z⁻¹) = 1 := by
      rw [Scheme.number_field_abs_value_bound.valuation_of_nonzero_constant_coeff W' (by simpa using h_loc_8439)]
      constructor
      · show e (e.symm z⁻¹) ∈ W
        simpa using hVW _ h
      · show e (e.symm z⁻¹)⁻¹ ∈ W
        simpa using hz
    have := h_loc_3374 _ ((hmem x _).mp h) wed_100
    rw [hmem]; simpa using this
  refine ⟨ψ.range, θ, rfl, ⟨h_ne_zero_749, ?_, h_loc_19293, ?_, h_loc_9197, ?_, ?_, ?_, ?_⟩, fun a => prime_measure_eq_3 a ▸ hφ a⟩
  · have : Algebra.FiniteType A Γ(𝒳, U) := RingHom.finiteType_algebraMap.mp (finite_type_of_affine_open t U hU)
    exact Algebra.FiniteType.of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  · intro k _ _
    have abv_100 := affine_open_base_change t U hM.reduced hU k
    let E : k ⊗[A] ψ.range ≃ₐ[A] Γ(𝒳, U) ⊗[A] k :=
      (Algebra.TensorProduct.congr AlgEquiv.refl (AlgEquiv.ofInjective ψ h_inj_112).symm).trans
        (Algebra.TensorProduct.comm A k Γ(𝒳, U))
    exact isReduced_of_injective E.toAlgHom E.injective
  · intro W hW
    obtain ⟨u, hu1, hu2, hu3⟩ :=
      Scheme.arithmetic_norm_bound_of_curve_hypotheses exists_map_of_projective_relations.toAri_101 _ _ _ δ γ hft h_loc_17525 hex h_inj_112 W (fun b => hW (h_mem_290 b))
    refine ⟨γ u / γ (δ u), hu3, γ u, ?_⟩
    rw [hφ u]
    field_simp
  · intro z hz
    by_contra hn
    let I : Ideal Γ(𝒳, U) :=
      { carrier := {b | γ b * z ∈ ψ.range}
        add_mem' := fun {a b} ha hb => by
          show γ (a + b) * z ∈ ψ.range
          rw [map_add, add_mul]
          exact add_mem ha hb
        zero_mem' := by
          show γ 0 * z ∈ ψ.range
          rw [map_zero, zero_mul]
          exact zero_mem _
        smul_mem' := fun c a ha => by
          show γ (c * a) * z ∈ ψ.range
          rw [map_mul, mul_assoc]
          exact mul_mem (h_mem_290 c) ha }
    obtain ⟨p, hp, hIp, hpd⟩ := I.exists_le_prime_disjoint ((nonZeroDivisors A).map (exists_scaled_comparison_maps t U)) (by
      rw [Set.disjoint_left]
      rintro _ hb ⟨c, hc, rfl⟩
      refine hn ⟨c, nonZeroDivisors.ne_zero hc, ?_⟩
      rw [Algebra.smul_def, ← h_loc_11036]
      exact hb)
    let y : 𝒳 := hU.fromSpec (⟨p, hp⟩ : PrimeSpectrum Γ(𝒳, U))
    have hyU : y ∈ U := by
      have : y ∈ Set.range hU.fromSpec := ⟨_, rfl⟩
      rwa [hU.range_fromSpec] at this
    have hyb : ∀ s : Γ(𝒳, U), y ∈ 𝒳.basicOpen s ↔ s ∉ p := fun s => by
      change (⟨p, hp⟩ : PrimeSpectrum Γ(𝒳, U)) ∈ hU.fromSpec ⁻¹ᵁ 𝒳.basicOpen s ↔ _
      rw [hU.fromSpec_preimage_basicOpen]
      rfl
    obtain ⟨x, hx⟩ := (hrange y).mpr ((Submodule.eq_bot_iff _).mpr fun a hay => by
      by_contra ha
      refine (mem_basic_open_iff_not_mem t U a y hyU).mp ((hyb _).mpr fun hap => ?_) hay
      exact Set.disjoint_left.mp hpd hap ⟨a, mem_nonZeroDivisors_of_ne_zero ha, rfl⟩)
    have hzx := (hmem x z).mp (hz _ (eL x).2 (h_loc_11024 x (hx ▸ hyU)))
    rw [hx] at hzx
    obtain ⟨_, ⟨_, s, rfl⟩, hs0, h_mem_1493, _, b, hb⟩ := root_relations y hyU _ hzx
    refine (hyb s).mp ((h_loc_21316 s y hyU).2.mp ⟨hs0, (h_loc_21316 s y hyU).1, h_mem_1493⟩) (hIp ⟨b, ?_⟩)
    change γ b = γ s * z
    rw [← hγ, ← hγ, hb, map_mul, e.apply_symm_apply]
  · intro W h_iff_29 hW z hz
    obtain ⟨x, hx, hWx⟩ := h_loc_20637 W h_iff_29 hW
    obtain ⟨_, ⟨_, s, rfl⟩, hs0, h_mem_1493, _, b, hb⟩ := root_relations _ hx _ ((hWx z).mp hz)
    have hb' : γ b = γ s * z := by rw [← hγ, ← hγ, hb, map_mul, e.apply_symm_apply]
    have h_ne_zero_1215 : γ s ≠ 0 := by rw [← hγ]; simpa using hs0
    have hsi : (γ s)⁻¹ ∈ W := by rw [hWx, ← hγ]; simpa using h_mem_1493
    have h1 : d (γ s * z) / θ ∈ W := hW (h_loc_9197 _ (hb' ▸ h_mem_290 b))
    have h2 : d (γ s) / θ ∈ W := hW (h_loc_9197 _ (h_mem_290 s))
    have heq : d z / θ = (γ s)⁻¹ * (d (γ s * z) / θ - z * (d (γ s) / θ)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rw [heq]
    exact mul_mem hsi (sub_mem h1 (mul_mem hz h2))
  · intro W h_iff_29 hW
    obtain ⟨x, hx, hWx⟩ := h_loc_20637 W h_iff_29 hW
    have h_loc_12147 := (formallySmooth_stalkMap_iff V hV U hU hUV hx).mp (jacobian_common_zero C hM.fibre x)
    have : IsDomain Γ(𝒳, U) := IsIntegral.component_integral U
    have h_ne_zero_216 : δ ≠ 0 := by
      rintro rfl
      obtain ⟨b, hb⟩ := hex
      exact hb (by simp)
    obtain ⟨b, hb⟩ := Scheme.arithmetic_norm_comparison_of_curve_hypotheses exists_map_of_projective_relations.toAri_101 _ _ δ h_le_2837 h_ne_zero_216 (hU.primeIdealOf ⟨_, hx⟩).asIdeal h_loc_12147
    have hbo : i x ∈ 𝒳.basicOpen (δ b) := by
      rw [← PrimeSpectrum.mem_basicOpen, ← hU.fromSpec_preimage_basicOpen] at hb
      have hb' : hU.fromSpec (hU.primeIdealOf ⟨_, hx⟩) ∈ 𝒳.basicOpen (δ b) := hb
      rwa [hU.fromSpec_primeIdealOf] at hb'
    obtain ⟨h0, -, hinv⟩ := (h_loc_21316 _ _ hx).2.mpr hbo
    have h_loc_23187 : γ (δ b) ≠ 0 := by rw [← hγ]; simpa using h0
    refine ⟨γ b, h_mem_290 b, by rw [hφ]; exact mul_ne_zero h_loc_23187 h_ne_zero_749, ?_⟩
    have : θ / d (γ b) = (γ (δ b))⁻¹ := by rw [hφ]; field_simp
    rw [this, hWx, ← hγ]
    simpa using hinv

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
