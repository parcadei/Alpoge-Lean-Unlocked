module
public import P.AlgebraicMemRangeOfProperFlatModel_M08599
public import P.AlgebraicFieldMinpolyCriterion_M45955
public import P.IntermediateFieldIntegrality_M98355
public import P.MonicSpecializationBound_M31054
public import P.FiniteValuationNeOne_M32321
public import P.RightEqOneOfMulEqOne_M46523
public import P.SmoothLocalCoordinatesExist_M75612
public import P.ValuationReductionInTower_M39280

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual.dedekind_domain_ideal_condition
open NumberField IsDedekindDomain MvPolynomial
open w_arith.AbelianHeights_1.Neron_1.dedekind_domain_ideal_bound

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem exists_integral_multiple_of_is_algebraic {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} {u : Fin g → K}
    (hu : AlgebraicIndependent L u) {x : K} (hx : IsAlgebraic (IntermediateField.adjoin L (Set.range u)) x) :
    ∃ P : MvPolynomial (Fin g) L, P ≠ 0 ∧ IsIntegral (Algebra.adjoin L (Set.range u)) (aeval u P * x) := by
  have h : IsAlgebraic (Algebra.adjoin L (Set.range u)) x :=
    (IsFractionRing.isAlgebraic_iff (Algebra.adjoin L (Set.range u)) (IntermediateField.adjoin L (Set.range u))
      K).2 hx
  obtain ⟨y, hy, hint⟩ := h.exists_integral_multiple
  have hyr : (y : K) ∈ (MvPolynomial.aeval u : MvPolynomial (Fin g) L →ₐ[L] K).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact y.2
  obtain ⟨P, hP⟩ := hyr
  replace hP : aeval u P = (y : K) := hP
  refine ⟨P, fun h0 => hy (Subtype.ext ?_), ?_⟩
  · rw [← hP, h0, map_zero]
    rfl
  · rw [hP]
    exact hint

theorem valuation_extension_of_independent {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {w : HeightOneSpectrum (𝓞 L)} {u : Fin g → K} {O : ValuationSubring K} (hu : AlgebraicIndependent L u)
    (hG : valuation_extension_data_1 w u O) (h_mem_1949 : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1)
    (com_102 : ∀ x : K, ∃ c : L, O.valuation x = O.valuation (algebraMap L K c)) {P : MvPolynomial (Fin g) L}
    (hle : ∀ d, w.valuation L (P.coeff d) ≤ 1) {d₀ : Fin g →₀ ℕ} (hd₀ : w.valuation L (P.coeff d₀) = 1) :
    O.valuation (aeval u P) = 1 := by
  have h_le_3549 : O.valuation (aeval u P) ≤ 1 := (O.valuation_le_one_iff _).2 ((hG P).2 hle)
  refine le_antisymm h_le_3549 ?_
  by_contra hlt
  push_neg at hlt
  obtain ⟨c, hc⟩ := com_102 (aeval u P)
  have eva_108 : aeval u P ≠ 0 := by
    intro h0
    have hP0 : P = 0 := hu (by rw [h0, map_zero])
    rw [hP0] at hd₀
    simp at hd₀
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, Valuation.zero_iff] at hc
    exact eva_108 hc
  have h_ne_zero_944 : O.valuation (algebraMap L K c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact (map_ne_zero _).2 hc0
  have hQ : aeval u (C c⁻¹ * P) ∈ O := by
    rw [← O.valuation_le_one_iff, map_mul (aeval u), aeval_C, map_mul O.valuation, hc, map_inv₀ (algebraMap L K),
      map_inv₀ O.valuation, inv_mul_cancel₀ h_ne_zero_944]
  have h_loc_16179 := (hG _).1 hQ d₀
  rw [MvPolynomial.coeff_C_mul, map_mul, hd₀, mul_one] at h_loc_16179
  have hinv : algebraMap L K c⁻¹ ∈ O := (h_mem_1949 _).2 h_loc_16179
  rw [← O.valuation_le_one_iff, map_inv₀ (algebraMap L K), map_inv₀ O.valuation, ← hc] at hinv
  have h_loc_5653 : O.valuation (aeval u P) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact eva_108
  have h1 : (O.valuation (aeval u P))⁻¹ * O.valuation (aeval u P) ≤ 1 * O.valuation (aeval u P) :=
    mul_le_mul' hinv le_rfl
  rw [inv_mul_cancel₀ h_loc_5653, one_mul] at h1
  exact absurd (h1.trans_lt hlt) (lt_irrefl 1)

theorem monic_relation_of_field_generators {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} {v : Fin g → K} {θ : K}
    {f : Polynomial (MvPolynomial (Fin g) L)} (hadj : IntermediateField.adjoin L (Set.range v ∪ {θ}) = ⊤)
    (h_monic_17 : f.Monic) (scaled_root_bound : f.eval₂ (MvPolynomial.aeval v).toRingHom θ = 0) :
    FiniteDimensional (IntermediateField.adjoin L (Set.range v)) K := by
  set E := IntermediateField.adjoin L (Set.range v)
  let prime_power_residue_family : Fin g → E := fun j => ⟨v j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hcomp : (algebraMap E K).comp (MvPolynomial.aeval (R := L) prime_power_residue_family).toRingHom = (MvPolynomial.aeval (R := L) v).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
    · simp [prime_power_residue_family]
    · simp [prime_power_residue_family]
  have hθ : IsIntegral E θ := by
    refine ⟨f.map (MvPolynomial.aeval (R := L) prime_power_residue_family).toRingHom, h_monic_17.map _, ?_⟩
    rw [Polynomial.eval₂_map, hcomp]
    exact scaled_root_bound
  have htop : IntermediateField.adjoin E {θ} = ⊤ := by
    apply IntermediateField.restrictScalars_injective L
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top]
    exact hadj
  have hfin : FiniteDimensional E (IntermediateField.adjoin E {θ}) := IntermediateField.adjoin.finiteDimensional hθ
  haveI : FiniteDimensional E (⊤ : IntermediateField E K) := htop ▸ hfin
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem algebra_map_tower_compatibility {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K']
    [Algebra K K'] {b : L →+* L'} (hb : (algebraMap L' K').comp b = (algebraMap K K').comp (algebraMap L K)) {g : ℕ}
    (u : Fin g → K) (P : MvPolynomial (Fin g) L) :
    algebraMap K K' (aeval u P) = aeval (algebraMap K K' ∘ u) (P.map b) := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_map, hb]

theorem smooth_local_coordinate_extension {L' K' : Type} [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] {g : ℕ}
    (h_le_6850 : intermediate_valuation_restriction) {w' : HeightOneSpectrum (𝓞 L')} {O' : Subalgebra (𝓞 L') K'} {T : Fin g → K'} {φ : K'}
    (h_loc_84 : Neron_1.AnalyticGroupCoordinatesAtOne w' O' T) (h_le_170 : φ ≠ 0) (hφ' : φ⁻¹ ∈ O') {c : L'}
    (hc : c ∈ Neron_1.smoothMultipliers_1 L' (𝓞 L')
      (φ • exteriorPower.ιMulti K' g fun j => KaehlerDifferential.D L' K' (T j))) :
    w'.valuation L' c ≤ 1 := by
  have hreg := hc O' h_loc_84.smooth fun r => by
    first
    | exact O'.algebraMap_mem r
    | (rw [← IsScalarTower.algebraMap_apply]; exact O'.algebraMap_mem r)
  obtain ⟨G, hG, heq⟩ := dedekind_ideal_condition_13.regular_form_of_integral_differentials O'.toSubring T h_loc_84.span _ hreg
  have hι : exteriorPower.ιMulti K' g (fun j => KaehlerDifferential.D L' K' (T j)) ≠ 0 := by
    have := ((h_le_6850 L' K' g T).2.1).1 h_loc_84.indep
    simpa [gram_form_eq_quadratic_of_sum] using this
  rw [smul_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at heq
  have h_loc_9882 : algebraMap L' K' c * φ = G := sub_eq_zero.1 (heq.resolve_right hι)
  have h_mem_1318 : algebraMap L' K' c ∈ O' := by
    have : algebraMap L' K' c = G * φ⁻¹ := by rw [← h_loc_9882, mul_assoc, mul_inv_cancel₀ h_le_170, mul_one]
    rw [this]
    exact O'.mul_mem hG hφ'
  exact (h_loc_84.above c).1 h_mem_1318

theorem dedekind_ideal_of_valuation_restriction (hA : algebraic_mem_range_of_proper_flat_model) (hB : finite_dimensional_over_coordinate_adjoin) (h_le_6850 : intermediate_valuation_restriction) : dedekind_domain_ideal_condition := by
  intro L K F _ _ _ _ _ _ a ψ nonvanishing_on_closed_ball_of_frequently g m
  classical
  have halg := hA L K F a ψ nonvanishing_on_closed_ball_of_frequently
  set u : Fin g → K := fun j => (m.coord j : K) with hu
  have denominator_mul_height_le_prod : IsTranscendenceBasis L u := m.isTranscendenceBasis
  have hind : AlgebraicIndependent L u := denominator_mul_height_le_prod.1
  have hfin : FiniteDimensional (IntermediateField.adjoin L (Set.range u)) K := hB L K g m
  obtain ⟨θ, f, A, B, D, hadj, h_monic_17, scaled_root_bound, h_loc_9115, hD⟩ :=
    arithmetic_dedekind_extension_condition.intermediate_polynomial_property L K g u hind hfin
  set φ : K := (m.coeff : K) with h_loc_3056
  have hφ : φ ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  obtain ⟨P₁, hP₁, hs₁⟩ := exists_integral_multiple_of_is_algebraic hind (Algebra.IsAlgebraic.isAlgebraic φ)
  obtain ⟨P₂, hP₂, hs₂⟩ := exists_integral_multiple_of_is_algebraic hind (Algebra.IsAlgebraic.isAlgebraic φ⁻¹)
  obtain ⟨d₁, hd₁⟩ := MvPolynomial.ne_zero_iff.1 hP₁
  obtain ⟨d₂, hd₂⟩ := MvPolynomial.ne_zero_iff.1 hP₂
  let s : Fin 2 → K := ![aeval u P₁ * φ, aeval u P₂ * φ⁻¹]
  let e : (P₁.support ⊕ P₂.support) ⊕ Fin 2 → L :=
    Sum.elim (Sum.elim (fun d => P₁.coeff d) (fun d => P₂.coeff d)) ![(P₁.coeff d₁)⁻¹, (P₂.coeff d₂)⁻¹]
  have hint : ∀ i, IsIntegral (Algebra.adjoin L (Set.range u)) (s i) := by
    intro i
    fin_cases i
    · exact hs₁
    · exact hs₂
  obtain ⟨S, hS⟩ := arithmetic_dedekind_extension_condition.good_reduction_holds L K g u θ f A B D (Fin 2) _ s e denominator_mul_height_le_prod halg hadj scaled_root_bound hD hint
  refine ⟨S, L, inferInstance, inferInstance, RingHom.id L, ?_⟩
  intro L' K' _ _ _ _ _ b hb j hj w' c hc hw'
  have hbj : b = j := by
    ext x
    apply (algebraMap L' K').injective
    exact (RingHom.congr_fun hb.1 x).symm.trans (RingHom.congr_fun hj x).symm
  subst hbj
  have hcomp : IsCompositum_1 b (algebraMap L K) (algebraMap L' K') (algebraMap K K') := by
    rwa [RingHom.comp_id] at hb
  obtain ⟨h_inj_21, h_loc_8137, h_loc_21052, hf, hB', h_le_3096, h_arg_1365, he, hs⟩ := hS L' K' b (algebraMap K K') hcomp w' hw'
  have h_finite_24 : FiniteDimensional (IntermediateField.adjoin L' (Set.range (algebraMap K K' ∘ u))) K' :=
    monic_relation_of_field_generators h_loc_8137 (h_monic_17.map _) h_loc_21052
  obtain ⟨O, h_loc_18737, h_mem_1949, hrank⟩ := w_arith.AbelianHeights_1.number_field_integrality_condition_holds_3 L' K' g (algebraMap K K' ∘ u) w' h_inj_21
    (Algebra.IsAlgebraic.of_finite _ _)
  have h_loc_16164 : A.map (MvPolynomial.map b) * f.map (MvPolynomial.map b) +
      B.map (MvPolynomial.map b) * Polynomial.derivative (f.map (MvPolynomial.map b)) =
      Polynomial.C (MvPolynomial.map b D) := by
    have h := congrArg (Polynomial.map (MvPolynomial.map b)) h_loc_9115
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map] using h
  obtain ⟨com_102, hres⟩ := arithmetic_dedekind_extension_condition.ideal_class_estimate L' K' g (algebraMap K K' ∘ u) (algebraMap K K' θ) w'
    (f.map (MvPolynomial.map b)) (A.map (MvPolynomial.map b)) (B.map (MvPolynomial.map b))
    (MvPolynomial.map b D) O h_loc_8137 (h_monic_17.map _) h_loc_21052 h_loc_16164
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hf i d)
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hB' i d)
    (fun d => by simpa [MvPolynomial.coeff_map] using h_le_3096 d)
    (by obtain ⟨d, hd⟩ := h_arg_1365; exact ⟨d, by simpa [MvPolynomial.coeff_map] using hd⟩)
    h_loc_18737 h_mem_1949 hrank
  obtain ⟨O', h_subset_106, h_loc_84⟩ := Neron_1.smooth_local_coordinates_exist L' K' g w' O (algebraMap K K' ∘ u) h_inj_21 h_finite_24 h_loc_18737 com_102 hres
  have h_loc_16179 : ∀ (P : MvPolynomial (Fin g) L), (∀ d ∈ P.support, w'.valuation L' (b (P.coeff d)) ≤ 1) →
      ∀ d, w'.valuation L' ((P.map b).coeff d) ≤ 1 := by
    intro P hP d
    rw [MvPolynomial.coeff_map]
    by_cases hd : d ∈ P.support
    · exact hP d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero, map_zero]
      exact zero_le'
  have hunit : ∀ (x : L), x ≠ 0 → w'.valuation L' (b x) ≤ 1 → w'.valuation L' (b x⁻¹) ≤ 1 →
      w'.valuation L' (b x) = 1 := by
    intro x hx h1 h2
    have height_bound_prod : w'.valuation L' (b x) * w'.valuation L' (b x⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hx, map_one, map_one]
    refine le_antisymm h1 ?_
    calc (1 : _) = w'.valuation L' (b x) * w'.valuation L' (b x⁻¹) := height_bound_prod.symm
      _ ≤ w'.valuation L' (b x) * 1 := mul_le_mul' le_rfl h2
      _ = w'.valuation L' (b x) := mul_one _
  have hv₁ : O.valuation (aeval (algebraMap K K' ∘ u) (P₁.map b)) = 1 :=
    valuation_extension_of_independent h_inj_21 h_loc_18737 h_mem_1949 com_102 (h_loc_16179 P₁ fun d hd => he (Sum.inl (Sum.inl ⟨d, hd⟩)))
      (d₀ := d₁) (by rw [MvPolynomial.coeff_map]; exact hunit _ hd₁ (he (Sum.inl (Sum.inl ⟨d₁, MvPolynomial.mem_support_iff.2 hd₁⟩))) (he (Sum.inr 0)))
  have hv₂ : O.valuation (aeval (algebraMap K K' ∘ u) (P₂.map b)) = 1 :=
    valuation_extension_of_independent h_inj_21 h_loc_18737 h_mem_1949 com_102 (h_loc_16179 P₂ fun d hd => he (Sum.inl (Sum.inr ⟨d, hd⟩)))
      (d₀ := d₂) (by rw [MvPolynomial.coeff_map]; exact hunit _ hd₂ (he (Sum.inl (Sum.inr ⟨d₂, MvPolynomial.mem_support_iff.2 hd₂⟩))) (he (Sum.inr 1)))
  have hb' : (algebraMap L' K').comp b = (algebraMap K K').comp (algebraMap L K) := hcomp.1.symm
  have hmem : ∀ (P : MvPolynomial (Fin g) L) (x : K), O.valuation (aeval (algebraMap K K' ∘ u) (P.map b)) = 1 →
      algebraMap K K' (aeval u P * x) ∈ O → algebraMap K K' x ∈ O := by
    intro P x wed_100 hx
    rw [map_mul, algebra_map_tower_compatibility hb'] at hx
    rw [← O.valuation_le_one_iff] at hx ⊢
    rwa [map_mul, wed_100, one_mul] at hx
  have h_mem_1838 : algebraMap K K' φ ∈ O := hmem P₁ φ hv₁ (hs O h_loc_18737 0)
  have h_mem_1494 : (algebraMap K K' φ)⁻¹ ∈ O := by
    rw [← map_inv₀]
    exact hmem P₂ φ⁻¹ hv₂ (hs O h_loc_18737 1)
  refine smooth_local_coordinate_extension h_le_6850 h_loc_84 ((map_ne_zero _).2 hφ)
    (by rw [← SetLike.mem_coe, h_subset_106]; exact h_mem_1494) ?_
  exact hc

end w_arith.AbelianHeights_1.Dual.dedekind_domain_ideal_condition

namespace w_arith.AbelianHeights_1.Dual

public theorem local_coordinate_criterion : local_arithmetic_condition_5 :=
  dedekind_domain_ideal_condition.dedekind_ideal_of_valuation_restriction dedekind_domain_ideal_condition.algebraic_field_minpoly_criterion dedekind_domain_ideal_condition.intermediate_field_integrality_15

end w_arith.AbelianHeights_1.Dual
