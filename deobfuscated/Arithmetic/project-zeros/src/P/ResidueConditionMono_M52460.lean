module

public import P.CubicSplittingHeightData_M17872
public import P.SeparatedScaleBounds_M23067
public import P.RationalMatrixAlgebraConditions_M91135
public import P.SiegelUniformizationFstOfProd_M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

theorem RationalMatrixAlgebraConditions.mono {c c' : ℕ} {Θ : ℝ} {sc : RationalUltrascale} {h η : ℝ} {M : ℕ} (hc : c ≤ c') (hE : RationalMatrixAlgebraConditions c' Θ sc h η M) :
    RationalMatrixAlgebraConditions c Θ sc h η M := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hE.exists_small_power_specialization.1
  have hlo_156 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have h_ne_zero_1243 : (10 : ℝ) ≤ sc.T := hlo_156.trans hT
  have pol_110 : 1 ≤ sc.T := le_trans (by norm_num) h_ne_zero_1243
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by norm_num) h_ne_zero_1243
  have combined_bound_eq : Real.exp 1 ≤ sc.T := (Real.exp_one_lt_d9.trans (by norm_num)).le.trans h_ne_zero_1243
  have hΘ : 1 ≤ Θ := by
    have h1 : Real.log (Real.exp 1) ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) combined_bound_eq
    rw [Real.log_exp] at h1
    exact h1.trans hE.scaled_log_sq_le
  have hh : 1 ≤ h := (one_le_pow₀ pol_110).trans hE.cubic_splitting_bound
  have h_loc_16353 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh pol_110
  have hG : 1 ≤ sc.G := (one_le_pow₀ h_loc_16353).trans hE.bound_eq_trans
  have hinv : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (pow_pos adj_101 c) (pow_le_pow_right₀ pol_110 hc)
  refine ⟨hE.exists_small_power_specialization, ?_, hE.prime_estimate_identity, ?_, ?_, hE.valuation_identity, ?_, hE.scale_bounds_1, ?_, ?_, ?_, hE.step_bound, hE.inv_sq_pos, ?_, hE.scaled_log_sq_le,
    hE.log_scale_bound_1, hE.log_scale_1, hE.log_bound_6, ?_⟩
  · exact hE.linear_count_le_log_cube.trans hinv
  · exact (pow_le_pow_right₀ h_loc_16353 hc).trans hE.lower_scale_ge
  · exact (pow_le_pow_right₀ h_loc_16353 hc).trans hE.bound_trans_eq
  · intro P hP
    obtain ⟨h1, h2⟩ := hE.thin P hP
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (by linarith only [hinv]) (Nat.cast_nonneg _))⟩
  · exact (pow_le_pow_right₀ h_loc_16353 hc).trans hE.bound_eq_trans
  · exact (pow_le_pow_right₀ hΘ hc).trans hE.power_le_tensor_height
  · exact (pow_le_pow_right₀ pol_110 hc).trans hE.cubic_splitting_bound
  · exact hE.scale_eq_4.trans (Real.rpow_le_rpow_of_exponent_le hΘ (neg_le_neg (Nat.cast_le.2 hc)))
  · exact (pow_le_pow_right₀ hG hc).trans hE.power_bound

theorem RationalBoxApproximation.exists_box_approximation_of_eq {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {P P' : σ → RootEnumerationCertificate} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ} (hP : P = P')
    (s : RationalBoxApproximation w sc h η P q D R o ε) : ∃ s' : RationalBoxApproximation w sc h η P' q D R o ε, s'.y = s.y := by
  subst hP
  exact ⟨s, rfl⟩

theorem finite_ball_condition.mono {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U U' zc : ℝ} (hU : U ≤ U')
    (hS : finite_ball_condition w sc h η m k₀ k₁ lo U' zc) : finite_ball_condition w sc h η m k₀ k₁ lo U zc := by
  intro P hP
  obtain ⟨h1, h2⟩ := hS P hP
  exact ⟨fun Q _ hlo hU' => h1 Q hlo (hU'.trans hU), fun q _ hz hU' => h2 q hz (hU'.trans hU)⟩

theorem scale_bounds_lower_upper_limit {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ]
    {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {y : Inv_100 w (Box q)} {lo U U' δ : ℝ}
    (hU : U' ≤ U) (h : prime_power_residue_family_condition.siegel_scale_bounds sc p y lo U δ) : prime_power_residue_family_condition.siegel_scale_bounds sc p y lo U' δ := by
  intro Q _ hQ exh_100 J
  exact h Q hQ (fun α => ⟨(exh_100 α).1, (exh_100 α).2.trans hU⟩) J

theorem exists_dyadic_divisor {N : ℕ} {Y : ℝ} (hN : ∃ j : ℕ, N = 2 ^ j) (hY : 1 ≤ Y) (h_loc_9699 : Y ≤ N) :
    ∃ d : ℕ, d ∣ N ∧ (∃ i : ℕ, d = 2 ^ i) ∧ Y * d ≤ N ∧ (N : ℝ) ≤ 2 * Y * d := by
  obtain ⟨j, rfl⟩ := hN
  classical
  have h_loc_24937 : Y ≤ (2 : ℝ) ^ j := by exact_mod_cast h_loc_9699
  have hex : ∃ k : ℕ, Y ≤ (2 : ℝ) ^ k := ⟨j, h_loc_24937⟩
  set k := Nat.find hex with hk
  have h_loc_6230 : Y ≤ (2 : ℝ) ^ k := Nat.find_spec hex
  have hkj : k ≤ j := Nat.find_min' hex h_loc_24937
  have valuation_condition_of_analytic_hypotheses : (2 : ℝ) ^ k ≤ 2 * Y := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, pow_zero]
      linarith
    · obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hlt : ¬ Y ≤ (2 : ℝ) ^ k' := Nat.find_min hex (by omega)
      push_neg at hlt
      rw [hk', pow_succ]
      linarith
  have hsplit : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ k * ((2 ^ (j - k) : ℕ) : ℝ) := by
    push_cast
    rw [← pow_add, Nat.add_sub_cancel' hkj]
  refine ⟨2 ^ (j - k), pow_dvd_pow 2 (Nat.sub_le j k), ⟨j - k, rfl⟩, ?_, ?_⟩
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right h_loc_6230 (by positivity)
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right valuation_condition_of_analytic_hypotheses (by positivity)

theorem affine_relations_scale {σ : Type} {P : σ → RootEnumerationCertificate} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0) (hP : ∀ α, (P α).AffineRelationSystem m k₀ k₁) (α : σ) :
    (scale_root_certificates θ P α).AffineRelationSystem m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP α
  refine ⟨fun k a b hab => tsub_le_tsub_right (h1 k hab) θ, fun j k => tsub_le_self.trans (h2 j k),
    fun j k hj => by simp [scale_root_certificates, h3 j k hj], fun j k eva_108 => h4 j k ?_⟩
  intro h0
  apply eva_108
  simp [scale_root_certificates, h0]

theorem RationalBoxApproximation.mono {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → RootEnumerationCertificate}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε D' R' o' ε' : ℝ} (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o')
    (hε : ε ≤ ε') (s : RationalBoxApproximation w sc h η P q D R o ε) : ∃ s' : RationalBoxApproximation w sc h η P q D' R' o' ε', s'.y = s.y := by
  exact ⟨⟨s.ζ, s.good, s.y, cartier_image_condition_mono s.rat hR hD ho, fun X hX =>
    (s.mab_100 X hX).trans (mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _))⟩, rfl⟩

theorem residue_condition_mono {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ]
    {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {y : Inv_100 w (Box q)} {lo U U' δ δ' : ℝ}
    (hU : U' ≤ U) (hδ : δ ≤ δ') (h : prime_power_residue_family_condition.siegel_scale_bounds sc p y lo U δ) : prime_power_residue_family_condition.siegel_scale_bounds sc p y lo U' δ' := by
  intro Q _ hQ exh_100 J
  exact ExtendedRiemannHypothesis_1.FiniteIndexData.family_le_mono (h Q hQ (fun α => ⟨(exh_100 α).1, (exh_100 α).2.trans hU⟩) J)
    (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))

theorem weighted_estimate_mono {σ Pl h_arg_11590 : Type} [Fintype σ] [Fintype Pl] {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ}
    {e : endpoint_order_condition Pl h_arg_11590 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {a k c c' : ℕ} {Θ lam ε ϖ : ℝ} {t : ℝ≥0} (hc : c ≤ c')
    (hΘ : 1 ≤ Θ) (homogeneous_pred : 0 ≤ lam) (hε : 0 ≤ ε) (hϖ : 0 ≤ ϖ) (hh : 0 ≤ h) :
    endpoint_scale_bound sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t ≤ endpoint_scale_bound sc h η m k₀ k₁ e f A a k c' Θ lam ε ϖ t := by
  unfold endpoint_scale_bound
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have ho : 0 ≤ o₁ sc := by
    unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_nonneg adj_101.le _
  have h_loc_23530 : 0 ≤ η ^ (1 / 4 : ℝ) := by
    rcases le_or_gt 0 η with h0 | h0
    · exact Real.rpow_nonneg h0 _
    · rw [Real.rpow_def_of_neg h0]
      refine mul_nonneg (Real.exp_pos _).le (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).le <;> linarith [Real.pi_pos]
  have hs1 := Real.sqrt_nonneg ϖ
  have det_eq_weight_two_minor := Real.sqrt_nonneg (o₁ sc)
  have h_le_7763 := Real.sqrt_nonneg (k * lam * h * ϖ)
  have ht : (0 : ℝ) ≤ t := t.2
  have hr : 0 ≤ sc.T ^ (-(1 / 300 : ℝ)) := Real.rpow_nonneg adj_101.le _
  have hm1 := mul_nonneg homogeneous_pred (show 0 ≤ ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc) by linarith)
  have par_101 := mul_nonneg (add_nonneg homogeneous_pred hh) hr
  have hB : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
      (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) := by linarith
  have h_loc_18456 : Θ ^ c ≤ Θ ^ c' := pow_le_pow_right₀ hΘ hc
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_loc_18456 (Nat.cast_nonneg (Fintype.card σ))) hB
  linarith

theorem small_error_le_tolerance {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {hle_112 : ℝ} (h : hle_112 ≤ (sc.T)⁻¹) : 300 * hle_112 ≤ o₁ sc := by
  have pol_110 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have hlo_156 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have h_ne_zero_1243 : (10 : ℝ) ≤ sc.T := hlo_156.trans pol_110
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by norm_num) h_ne_zero_1243
  have h_loc_9212 : 1 ≤ sc.T := le_trans (by norm_num) h_ne_zero_1243
  have h_loc_14537 : (90000 : ℝ) ≤ sc.T :=
    (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 5 ≤ 5000))).trans pol_110
  have hsq : (300 : ℝ) ≤ Real.sqrt sc.T := by nlinarith only [Real.sq_sqrt adj_101.le, Real.sqrt_nonneg sc.T, h_loc_14537]
  have h1 : (300 : ℝ) ≤ sc.T ^ ((242 : ℝ) / 243) := by
    rw [Real.sqrt_eq_rpow] at hsq
    exact hsq.trans (Real.rpow_le_rpow_of_exponent_le h_loc_9212 (by norm_num))
  have h2 : o₁ sc = sc.T ^ ((242 : ℝ) / 243) * sc.T⁻¹ := by
    unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound
    rw [← Real.rpow_neg_one, ← Real.rpow_add adj_101]
    norm_num
  calc 300 * hle_112 ≤ 300 * sc.T⁻¹ := by linarith only [h]
    _ ≤ sc.T ^ ((242 : ℝ) / 243) * sc.T⁻¹  := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 adj_101.le)
    _ = o₁ sc := h2.symm
end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility
