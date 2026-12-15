import P.IsSubadditiveDegree_M76460
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical

namespace intermediate_field_valuation_extension_condition_1

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω}

theorem valuation_algebra_map_le {b : Valuation Ω ℝ≥0} {V : ValuationSubring K} (hb : PolynomialTraceRealization b V) {a a' : Ω}
    (ha' : a' ≠ 0) (h : b a ≤ b a') :
    V.valuation (algebraMap Ω K a) ≤ V.valuation (algebraMap Ω K a') := by
  rw [valuation_aeval_le_pow V (by simpa using ha'), ← map_div₀]
  exact hb _ (by rw [map_div₀]; exact div_le_one_of_le₀ h (by simp))

theorem vanishing_bound_eq_valuation [IsAlgClosed K] {b : Valuation Ω ℝ≥0} {V : ValuationSubring K} (hb : PolynomialTraceRealization b V) :
    ∃ τ : Ω, τ ≠ 0 ∧ b τ = max 1 (b t) ∧ SaturatedSiegelFamilyData.hom_100 (exi_113 K t) V = V.valuation (algebraMap Ω K τ) := by
  have hs : (![1, algebraMap Ω K t] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have e : SaturatedSiegelFamilyData.hom_100 (exi_113 K t) V = max (V.valuation 1) (V.valuation (algebraMap Ω K t)) := by
    rw [exi_113, SaturatedSiegelFamilyData.valuation_bound_eq_sup hs]
    simp [Fin.univ_succ]
  by_cases ht : b t ≤ 1
  · refine ⟨1, one_ne_zero, by simp [ht], ?_⟩
    rw [e, max_eq_left]
    · simp
    · have h1 := valuation_algebra_map_le (K := K) hb one_ne_zero (a := t) (by simpa using ht)
      rwa [map_one] at h1
  · have exc_101 : t ≠ 0 := by rintro rfl; simp at ht
    refine ⟨t, exc_101, (max_eq_right (not_le.1 ht).le).symm, ?_⟩
    rw [e, max_eq_right]
    have h1 := valuation_algebra_map_le          (K := K) hb exc_101 (a := 1) (by simpa using (not_le.1 ht).le)
    rwa [map_one] at h1

theorem power_product_growth_bound {A C T : ℝ≥0} (hA : 0 < A) (hC : 0 < C) (hT : 1 ≤ T) (n p₁ p₂ : ℕ) (q : ℝ)
    (hq : (n : ℝ) * q = p₁ - p₂) (h : 0 ≤ -eta_100 C + q * eta_100 T + eta_100 A) : A ^ n * T ^ p₁ ≤ C ^ n * T ^ p₂ := by
  have adj_101 : 0 < T := zero_lt_one.trans_le hT
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  simp only [eta_100] at h
  have e : (n : ℝ) * (q * Real.log T) = (p₁ - p₂) * Real.log T := by rw [← mul_assoc, hq]
  have hn : (0 : ℝ) ≤ n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h hn]

theorem effective_form_of_algebraically_closed (transcendence_basis_specialization_step : DiscriminantErrorHypotheses) (hL : TrivialPolynomialReduction L t) [IsAlgClosed K] : EffectiveForm_1 L Ω (exi_113 K t) := by
  refine SaturatedSiegelFamilyData.vanishing_iff_exists_bounded_section.2 ⟨1, one_ne_zero, fun V hV => ?_⟩
  obtain ⟨b, hb⟩ := ((transcendence_basis_specialization_step.under L Ω t hL K V).1).1 hV
  obtain ⟨τ, h_le_4907, hτ, hf⟩ := vanishing_bound_eq_valuation (t := t) hb
  have h1 := valuation_algebra_map_le (K := K) hb h_le_4907 (a := 1) (by rw [hτ, map_one]; exact le_max_left _ _)
  rwa [map_one, ← hf] at h1

theorem exists_general_position_trace_data (k : NormalLevelSubgroup) (transcendence_basis_specialization_step : DiscriminantErrorHypotheses) (hL : TrivialPolynomialReduction L t) [IsAlgClosed K] (N : is_metric_interpolant K) (c : AbsoluteValueExtensionPoint L t → Ω)
    (hc : ∀ b, c b ≠ 0) (hs : Isn_100 fun b => -eta_100 (b.1 (c b)))
    (hN : ∀ b V, PolynomialTraceRealization b.1 V → ∀ u, GeneralPosition_1 N V u → algebraMap Ω K (c b) / u ∈ V) (q : ℚ)
    (hq : (q : ℝ) < mul_volume_ball_le_lintegral_of_circle_average fun b : AbsoluteValueExtensionPoint L t => -eta_100 (b.1 (c b))) : EffectiveForm_1 L Ω (N - q • exi_113 K t) := by
  obtain ⟨hT, hTm, -⟩ := transcendence_basis_specialization_step.discriminant_error_condition L Ω t hL
  have exi_136 := k.valuation_matrix_of_block_normal_form hL
  have h_loc_2425 : Isn_100 fun b : AbsoluteValueExtensionPoint L t => (q : ℝ) * eta_100 (max 1 (b.1 t)) :=
    Isn_100.map₂ exi_136.both (fun y _ => (q : ℝ) * y) (by simp) hT hT
  have hψ : Isn_100 fun b : AbsoluteValueExtensionPoint L t => -eta_100 (b.1 (c b)) + (q : ℝ) * eta_100 (max 1 (b.1 t)) :=
    Isn_100.map₂ exi_136.both (· + ·) (by simp) hs h_loc_2425
  have hm : mul_volume_ball_le_lintegral_of_circle_average (fun b : AbsoluteValueExtensionPoint L t => -eta_100 (b.1 (c b)) + (q : ℝ) * eta_100 (max 1 (b.1 t))) =
      (mul_volume_ball_le_lintegral_of_circle_average fun b : AbsoluteValueExtensionPoint L t => -eta_100 (b.1 (c b))) - q := by
    have h1 : mul_volume_ball_le_lintegral_of_circle_average (fun b : AbsoluteValueExtensionPoint L t => -eta_100 (b.1 (c b)) + (q : ℝ) * eta_100 (max 1 (b.1 t))) =
        (mul_volume_ball_le_lintegral_of_circle_average fun b : AbsoluteValueExtensionPoint L t => -eta_100 (b.1 (c b))) + mul_volume_ball_le_lintegral_of_circle_average fun b : AbsoluteValueExtensionPoint L t => (q : ℝ) * eta_100 (max 1 (b.1 t)) :=
      exi_136.valuation_extension_condition_77.add _ _ hs h_loc_2425
    have h2 : (mul_volume_ball_le_lintegral_of_circle_average fun b : AbsoluteValueExtensionPoint L t => (q : ℝ) * eta_100 (max 1 (b.1 t))) =
        (q : ℝ) * mul_volume_ball_le_lintegral_of_circle_average fun b : AbsoluteValueExtensionPoint L t => eta_100 (max 1 (b.1 t)) :=
      exi_136.valuation_extension_condition_77.smul (q : ℝ) _ hT
    rw [h1, h2, hTm]
    ring
  obtain ⟨a, ha0, ha⟩ := transcendence_basis_specialization_step.exists_etale_factorization_1 L Ω t hL _ hψ (by rw [hm]; linarith)
  refine SaturatedSiegelFamilyData.vanishing_iff_exists_bounded_section.2 ⟨algebraMap Ω K a, by simpa using ha0, fun V hV => ?_⟩
  obtain ⟨b, hb⟩ := ((transcendence_basis_specialization_step.under L Ω t hL K V).1).1 hV
  have hnq : (q.den : ℚ) * q = (q.num.toNat : ℚ) - ((-q.num).toNat : ℚ) := by
    rw [mul_comm, Rat.mul_den_eq_num]
    exact_mod_cast (Int.toNat_sub_toNat_neg q.num).symm
  have hD : (q.den : ℚ) • (N - q • exi_113 K t) + (q.num.toNat : ℚ) • exi_113 K t =
      (q.den : ℚ) • N + ((-q.num).toNat : ℚ) • exi_113 K t := by
    rw [smul_sub, smul_smul, hnq, sub_smul]
    abel
  have log_height_le_of_size_bound := congrArg (fun D => SaturatedSiegelFamilyData.hom_100 D V) hD
  simp only [SaturatedSiegelFamilyData.vanishing_bound_add, SaturatedSiegelFamilyData.vanishing_bound_nsmul] at log_height_le_of_size_bound
  obtain ⟨τ, h_le_4907, hτ, hf⟩ := vanishing_bound_eq_valuation (t := t) hb
  obtain ⟨u, hu0, hu⟩ := SaturatedSiegelFamilyData.exists_valuation_realizer N V
  have hcu : V.valuation (algebraMap Ω K (c b)) ≤ SaturatedSiegelFamilyData.hom_100 N V := by
    rw [← hu, valuation_aeval_le_pow V hu0]
    exact hN b V hb u (SaturatedSiegelFamilyData.general_position_iff.2 hu)
  have h_loc_17422 : b.1 a ^ q.den * max 1 (b.1 t) ^ q.num.toNat ≤ b.1 (c b) ^ q.den * max 1 (b.1 t) ^ (-q.num).toNat :=
    power_product_growth_bound (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha0)) (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hc b)))
      (le_max_left _ _) _ _ _ (q : ℝ) (by exact_mod_cast hnq) (by have := ha b; linarith)
  have wed_100 := valuation_algebra_map_le (K := K) hb (a := a ^ q.den * τ ^ q.num.toNat) (a' := c b ^ q.den * τ ^ (-q.num).toNat)
    (by simp [hc b, h_le_4907]) (by simpa only [map_mul, map_pow, hτ] using h_loc_17422)
  simp only [map_mul, map_pow, ← hf] at wed_100
  have hle : V.valuation (algebraMap Ω K a) ^ q.den * SaturatedSiegelFamilyData.hom_100 (exi_113 K t) V ^ q.num.toNat ≤
      SaturatedSiegelFamilyData.hom_100 (N - q • exi_113 K t) V ^ q.den * SaturatedSiegelFamilyData.hom_100 (exi_113 K t) V ^ q.num.toNat := by
    rw [log_height_le_of_size_bound]
    exact wed_100.trans (mul_le_mul_left (pow_le_pow_left' hcu _) _)
  rw [← SaturatedSiegelFamilyData.pow_le_pow_iff q.den_nz]
  have hX := pow_ne_zero q.num.toNat (SaturatedSiegelFamilyData.vanishing_bound_ne_zero (exi_113 K t) V)
  simpa [mul_assoc, mul_inv_cancel₀ hX] using mul_le_mul_left hle (SaturatedSiegelFamilyData.hom_100 (exi_113 K t) V ^ q.num.toNat)⁻¹

end intermediate_field_valuation_extension_condition_1

theorem valuation_extension_condition_holds_21 : valuation_extension_condition_182 := by
  intro k transcendence_basis_specialization_step _ L Ω K _ _ _ _ _ t x hL hK B H N c hH hc hs hN
  have := hK.closed
  have hf : 0 ≤ B H (exi_113 K t) := hH _ (intermediate_field_valuation_extension_condition_1.effective_form_of_algebraically_closed transcendence_basis_specialization_step hL)
  have key : ∀ q : ℚ, (q : ℝ) < (mul_volume_ball_le_lintegral_of_circle_average fun b : AbsoluteValueExtensionPoint L t => -eta_100 (b.1 (c b))) → (q : ℝ) * B H (exi_113 K t) ≤ B H N := by
    intro q hq
    have := hH _ (intermediate_field_valuation_extension_condition_1.exists_general_position_trace_data k transcendence_basis_specialization_step hL N c hc hs hN q hq)
    rwa [map_sub, map_smul, Rat.smul_def, sub_nonneg] at this
  by_contra hlt'
  have hlt := lt_of_not_ge hlt'
  rcases hf.eq_or_lt with h0 | hpos
  · obtain ⟨q, hq⟩ := exists_rat_lt (mul_volume_ball_le_lintegral_of_circle_average fun b : AbsoluteValueExtensionPoint L t => -eta_100 (b.1 (c b)))
    have := key q hq
    rw [← h0] at this hlt
    simp only [mul_zero] at this hlt
    linarith
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn ((div_lt_iff₀ hpos).2 hlt)
    have := key q h2
    rw [div_lt_iff₀ hpos] at h1
    linarith

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
