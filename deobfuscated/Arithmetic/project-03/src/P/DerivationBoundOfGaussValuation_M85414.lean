module
public import P.LiftOfValuationAndNonresonance_M38405
public import P.DedekindLogBound_M35866
public import P.ExistsCommonNumberFieldExtension_M01003
public import P.StableUnderBaseChangedEndomorphism_M99292
public import P.ProdEmbeddingNormEqAbsNorm_M13918

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open Module NumberField IsDedekindDomain Neron_1
open scoped NNReal ENNReal nonZeroDivisors

namespace operator_matrix_transport_and_adjoint

theorem exists_common_field_of_definition {K L₁ : Type} [Field K] [NumberField K] [Field L₁] [NumberField L₁] (a : K →+* base_field)
    (e : L₁ →+* base_field) (c : base_field) : ∃ (L₂ : Type) (_ : Field L₂) (_ : NumberField L₂) (a₂ : L₂ →+* base_field)
      (i : K →+* L₂) (i₁ : L₁ →+* L₂) (c₀ : L₂), a₂.comp i = a ∧ a₂.comp i₁ = e ∧ a₂ c₀ = c := by
  let aQ := a.toRatAlgHom
  let complex_auxiliary_function_1 := e.toRatAlgHom
  haveI : FiniteDimensional ℚ aQ.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField aQ).toLinearEquiv
  haveI : FiniteDimensional ℚ complex_auxiliary_function_1.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField complex_auxiliary_function_1).toLinearEquiv
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {c}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral c)
  let F := aQ.fieldRange ⊔ complex_auxiliary_function_1.fieldRange ⊔ IntermediateField.adjoin ℚ {c}
  haveI : NumberField F := { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ F).injective }
  refine ⟨F, inferInstance, inferInstance, algebraMap F base_field,
    a.codRestrict F.toSubfield fun x => (le_sup_left.trans le_sup_left : aQ.fieldRange ≤ F) ⟨x, rfl⟩,
    e.codRestrict F.toSubfield fun x => (le_sup_right.trans le_sup_left : complex_auxiliary_function_1.fieldRange ≤ F) ⟨x, rfl⟩,
    ⟨c, (le_sup_right : IntermediateField.adjoin ℚ {c} ≤ F) (IntermediateField.mem_adjoin_simple_self ℚ c)⟩,
    ?_, ?_, rfl⟩
  · ext x; rfl
  · ext x; rfl

theorem affine_model_height_bound_mono {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {m : AffineFunctionFieldModel L K g} {H₁ H₂ : ℝ} (h : affine_model_height_bound m H₁) (hH : H₁ ≤ H₂) : affine_model_height_bound m H₂ := by
  obtain ⟨L₁, _, _, a, h⟩ := h
  refine ⟨L₁, inferInstance, inferInstance, a, fun L' K' _ _ _ _ _ b hb => ?_⟩
  obtain ⟨I, hI, hIs, hle⟩ := h L' K' b hb
  exact ⟨I, hI, hIs, hle.trans hH⟩

theorem derivation_bound_of_gauss_valuation {x : ℝ≥0} {A A' : ℝ≥0∞} {r : ℕ} (hx : 0 < x) (hA : 0 < A) (hA' : A < ⊤) (hB : 0 < A')
    (hB' : A' < ⊤) (h : (x : ℝ≥0∞) ^ 2 * A' ≤ A ^ r) :
    2 * Real.log x + Real.log A'.toReal ≤ r * Real.log A.toReal := by
  have h' := ENNReal.toReal_mono (ENNReal.pow_ne_top hA'.ne) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.coe_toReal] at h'
  have h_ne_zero_1198 : 0 < A.toReal := ENNReal.toReal_pos hA.ne' hA'.ne
  have h_lt_849 : 0 < A'.toReal := ENNReal.toReal_pos hB.ne' hB'.ne
  have hxpos : (0 : ℝ) < x := hx
  have exh_100 := Real.log_le_log (by positivity) h'
  rw [Real.log_mul (by positivity) h_lt_849.ne', Real.log_pow, Real.log_pow] at exh_100
  push_cast at exh_100
  linarith

theorem period_correspondence_map {x y : ℝ≥0} {N N' : ℝ≥0∞} {r : ℕ} (hx : x ≠ 0) (h1 : 1 ≤ (y : ℝ≥0∞) * N')
    (h : (x : ℝ≥0∞) * N' ≤ N ^ r) : 1 ≤ ((x⁻¹ * y : ℝ≥0) : ℝ≥0∞) * N ^ r := by
  have hxy : x⁻¹ * y * x = y := by rw [mul_comm x⁻¹ y, mul_assoc, inv_mul_cancel₀ hx, mul_one]
  calc (1 : ℝ≥0∞) ≤ (y : ℝ≥0∞) * N' := h1
    _ = ((x⁻¹ * y : ℝ≥0) : ℝ≥0∞) * ((x : ℝ≥0∞) * N') := by
      rw [← mul_assoc, ← ENNReal.coe_mul, hxy]
    _ ≤ ((x⁻¹ * y : ℝ≥0) : ℝ≥0∞) * N ^ r := by gcongr

end operator_matrix_transport_and_adjoint

public theorem core_hypothesis_holds_5 : admissibility_hypothesis := by
  intro h_arg_7840 h_loc_21587 h_loc_2448 h_exists_155 h_loc_23042 h_loc_12608 K E F _ _ _ _ _ _ a ψ nonvanishing_on_closed_ball_of_frequently L E' F' _ _ _ _ _ _ b ψ' h_loc_19099
    g g' r m m' c H hr hc hreg h_loc_13664 h_loc_2456 hloc h_loc_1904 hbelow
  classical
  obtain ⟨L₁, _, _, a₁, hm'⟩ := hbelow
  obtain ⟨e₁, he₁⟩ := (h_arg_7840 L b).2.2.2 L₁ a₁
  obtain ⟨L₂, _, _, a₂, iK, i₁, c₀, h_loc_21171, hi₁, hc₀⟩ := operator_matrix_transport_and_adjoint.exists_common_field_of_definition a e₁ c
  obtain ⟨⟨K₂, _, _, _, hK₂⟩, hψ₂⟩ := (h_loc_21587 K E F a ψ nonvanishing_on_closed_ball_of_frequently).2 L₂ iK a₂ h_loc_21171
  obtain ⟨ψ₂, h_loc_2450, h_arg_6598, -⟩ := hψ₂ K₂ hK₂
  letI : Algebra K L₂ := iK.toAlgebra
  obtain ⟨m₂, hx₂, hf₂, ha₂⟩ := number_field_base_change_1 g K L₂ E K₂ (algebraMap E K₂) hK₂ m
  obtain ⟨h_le_788, h_loc_3218⟩ := dedekind_log_bound_1 g K L₂ E K₂ (algebraMap E K₂) m m₂ hK₂ hx₂ hf₂ ha₂
  have hj : a₂.comp (i₁.comp a₁) = b := by rw [← RingHom.comp_assoc, hi₁, he₁]
  obtain ⟨⟨h_arg_13968, _, _, _, h_arg_14385⟩, h_arg_4382⟩ := (h_loc_21587 L E' F' b ψ' h_loc_19099).2 L₂ (i₁.comp a₁) a₂ hj
  obtain ⟨h_arg_441, h_arg_7221, h_arg_9393, -⟩ := h_arg_4382 h_arg_13968 h_arg_14385
  obtain ⟨I, hI0, h_loc_9656, h_mem_563⟩ := hm' L₂ h_arg_13968 i₁ h_arg_14385
  have h_loc_14615 : ∀ e, h_arg_441 (algebraMap E' h_arg_13968 e) = ψ' e := fun e => congrArg (· e) h_arg_9393
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ e, ψ₂ (algebraMap E K₂ e) = ψ e := fun e => congrArg (· e) h_arg_6598
  have h_le_5846 : c₀ ≠ 0 := by rintro rfl; exact hc (by rw [← hc₀, map_zero])
  have h_loc_5075 : Dua_100 L₂ (algebraMap E' h_arg_13968 ∘ fun j => (m'.coord j : E')) := by
    rw [(h_exists_155 L₂ h_arg_13968 F' a₂ h_arg_441 h_arg_7221 g' 0 _).1]
    have h := (h_exists_155 L E' F' b ψ' h_loc_19099 g' 0 (fun j => (m'.coord j : E'))).1.mp ((h_loc_2448 L E' g').1 m').1
    convert h using 1
    funext j
    simp [h_loc_14615]
  have hN := h_loc_23042 L₂ h_arg_13968 F' a₂ h_arg_441 h_arg_7221 g' (algebraMap E' h_arg_13968 m'.coeff)
    (algebraMap E' h_arg_13968 ∘ fun j => (m'.coord j : E')) I h_loc_5075 hI0 (by rw [h_loc_9656]; rfl)
  set J : FractionalIdeal (𝓞 L₂)⁰ L₂ := FractionalIdeal.spanSingleton (𝓞 L₂)⁰ c₀⁻¹ * I with h_loc_2352
  have h_loc_16021 : J ≠ 0 :=
    mul_ne_zero ((FractionalIdeal.spanSingleton_ne_zero_iff).mpr (inv_ne_zero h_le_5846)) hI0
  have h_loc_7300 : ∀ s : AbsoluteValueExtensionPoint, ∃ d ∈ J, 1 ≤ s.v (a₂ d) *
      weighted_local_height s (ψ₂ m₂.coeff) (fun j => ψ₂ (m₂.coord j)) ^ r := by
    intro s
    obtain ⟨c', h_loc_21971, h1⟩ := hN s
    refine ⟨c₀⁻¹ * c', FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) h_loc_21971, ?_⟩
    have hx : s.v c ≠ 0 := (Valuation.ne_zero_iff s.v).mpr hc
    have hl := hloc s
    simp only [Function.comp_def, h_loc_14615] at h1
    simp only [hf₂, hx₂, exists_ad_nilpotent_eigenvector_of_row_pairings]
    rw [map_mul, map_inv₀, hc₀, map_mul, map_inv₀]
    exact operator_matrix_transport_and_adjoint.period_correspondence_map hx h1 hl
  have hD := h_loc_12608 L₂ K₂ F a₂ ψ₂ h_loc_2450 g m₂ J r h_loc_16021 hr (h_le_788.mpr h_loc_2456) h_loc_7300
  refine operator_matrix_transport_and_adjoint.affine_model_height_bound_mono (h_loc_3218 _ hD) ?_
  have hσ : ∀ σ : L₂ →+* ℂ, 2 * Real.log ‖σ c₀‖ +
      Real.log (m'.archimedean_contribution (σ.comp (i₁.comp a₁))).toReal ≤ r * Real.log (m.archimedean_contribution (σ.comp iK)).toReal := by
    intro σ
    obtain ⟨τ, hτ⟩ := (h_arg_7840 L₂ a₂).2.2.1 σ
    have h := h_loc_1904 τ
    have hb : τ.comp b = σ.comp (i₁.comp a₁) := by rw [← hj, ← RingHom.comp_assoc, hτ]
    have ha : τ.comp a = σ.comp iK := by rw [← h_loc_21171, ← RingHom.comp_assoc, hτ]
    have hcc : τ c = σ c₀ := by rw [← hc₀, ← hτ]; rfl
    rw [hb, ha, hcc] at h
    have hx : 0 < ‖σ c₀‖₊ := nnnorm_pos.mpr ((map_ne_zero σ).mpr h_le_5846)
    have h' := operator_matrix_transport_and_adjoint.derivation_bound_of_gauss_valuation hx (hreg _).1 (hreg _).2 (h_loc_13664 _).1 (h_loc_13664 _).2 h
    rwa [coe_nnnorm] at h'
  have hsum : 2 * (∑ σ : L₂ →+* ℂ, Real.log ‖σ c₀‖) +
      ∑ σ : L₂ →+* ℂ, Real.log (m'.archimedean_contribution (σ.comp (i₁.comp a₁))).toReal ≤
      r * ∑ σ : L₂ →+* ℂ, Real.log (m.archimedean_contribution (σ.comp iK)).toReal := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ => hσ σ
  rw [sum_log_embedding_norm_eq_log_abs_norm L₂ c₀ h_le_5846] at hsum
  have h_loc_3284 : (∑ σ : L₂ →+* ℂ, Real.log (m'.archimedean_contribution (σ.comp (i₁.comp a₁))).toReal) / finrank ℚ L₂ =
      (∑ t : L →+* ℂ, Real.log (m'.archimedean_contribution t).toReal) / finrank ℚ L := by
    letI : Algebra L L₂ := (i₁.comp a₁).toAlgebra
    haveI : IsScalarTower ℚ L L₂ := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    haveI : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
    exact equivariant_family_dedekind_ideal_bound.embedding_average_eq (K := L) (L := L₂) fun t => Real.log (m'.archimedean_contribution t).toReal
  have h_le_2560 : (Algebra.norm ℚ c₀ : ℝ) ≠ 0 := by exact_mod_cast Algebra.norm_ne_zero_iff.mpr h_le_5846
  have h_le_2447 : (FractionalIdeal.absNorm I : ℝ) ≠ 0 := by
    exact_mod_cast FractionalIdeal.absNorm_eq_zero_iff.not.mpr hI0
  have h_le_8402 : Real.log (FractionalIdeal.absNorm J) =
      -Real.log |(Algebra.norm ℚ c₀ : ℝ)| + Real.log (FractionalIdeal.absNorm I) := by
    have hinv : Algebra.norm ℚ c₀⁻¹ = (Algebra.norm ℚ c₀)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel₀ h_le_5846, map_one])
    rw [h_loc_2352, map_mul, FractionalIdeal.absNorm_span_singleton, hinv, abs_inv, Rat.cast_mul, Rat.cast_inv,
      Rat.cast_abs, Real.log_mul (inv_ne_zero (abs_ne_zero.mpr h_le_2560)) h_le_2447, Real.log_inv]
  have h_loc_17706 : ∀ σ : L₂ →+* ℂ, m₂.archimedean_contribution σ = m.archimedean_contribution (σ.comp iK) := fun σ => ha₂ σ
  beta_reduce at h_mem_563
  rw [← Finset.sum_div] at h_mem_563
  simp only [h_loc_17706]
  rw [h_le_8402, ← Finset.sum_div]
  have hn₂ : (0 : ℝ) < finrank ℚ L₂ := by exact_mod_cast Module.finrank_pos
  have four_mul_sq_le_size : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_loc_5812 : (0 : ℝ) < r := by exact_mod_cast hr
  generalize (∑ σ : L₂ →+* ℂ, Real.log (m.archimedean_contribution (σ.comp iK)).toReal) = S at hsum ⊢
  generalize (∑ σ : L₂ →+* ℂ, Real.log (m'.archimedean_contribution (σ.comp (i₁.comp a₁))).toReal) = T₂ at hsum h_loc_3284
  generalize (∑ t : L →+* ℂ, Real.log (m'.archimedean_contribution t).toReal) = T at h_loc_3284 h_mem_563
  generalize Real.log |(Algebra.norm ℚ c₀ : ℝ)| = N₂ at hsum ⊢
  generalize Real.log (FractionalIdeal.absNorm I : ℝ) = parameter_polynomial_1 at h_mem_563 ⊢
  generalize (finrank ℚ L₂ : ℝ) = n₂ at hn₂ h_loc_3284 h_mem_563 ⊢
  generalize (finrank ℚ L : ℝ) = padic_prime_ideal at four_mul_sq_le_size h_loc_3284 h_mem_563
  generalize (r : ℝ) = rr at h_loc_5812 hsum ⊢
  have hT : T₂ = n₂ * (T / padic_prime_ideal) := by rw [← h_loc_3284]; field_simp
  have key : -((-N₂ + parameter_polynomial_1) / rr + S / 2) / n₂ ≤ -(parameter_polynomial_1 / n₂ + T / 2 / padic_prime_ideal) / rr := by
    rw [div_le_div_iff₀ hn₂ h_loc_5812]
    have e1 : ((-N₂ + parameter_polynomial_1) / rr + S / 2) * rr = -N₂ + parameter_polynomial_1 + rr * S / 2 := by
      rw [add_mul, div_mul_cancel₀ _ h_loc_5812.ne']; ring
    have e2 : (parameter_polynomial_1 / n₂ + T / 2 / padic_prime_ideal) * n₂ = parameter_polynomial_1 + T₂ / 2 := by
      rw [add_mul, div_mul_cancel₀ _ hn₂.ne', hT]; ring
    rw [neg_mul, neg_mul, e1, e2]
    linarith
  have h2 := div_le_div_of_nonneg_right h_mem_563 h_loc_5812.le
  linarith

end w_arith.AbelianHeights_1.Dual
