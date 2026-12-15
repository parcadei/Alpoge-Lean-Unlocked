module

public import P.CubicSplittingHeightData_M17872
public import P.LocalExponentSumSubCorrection_M52190
public import P.SeparatedScaleBounds_M23067
public import P.RationalMatrixAlgebraConditions_M91135
public import P.ExistsEndpointProfileExponent_M06229
public import P.UpInjective_M45275
public import P.ResidueConditionMono_M52460
public import P.ExistsUniformPairApproximationBound_M60352
public import P.SiegelUniformizationFstOfProd_M67785
public import P.FiniteIndexBoundsMono_M22007

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FiniteMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

private theorem scale_error_le {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {M t : ℝ} (h_arg_11077 : 0 ≤ M)
    (hM : M ≤ sc.T ^ (1 / 1000 : ℝ) + 3) (ht : sc.T ≤ t) :
    prime_power_residue_family_condition.neg_mul_error_bound sc 1 + 100 * (M / sc.T) + 100 / t ≤ o₁ sc := by
  have adj_101 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_loc_18580 : 0 < sc.T := lt_of_lt_of_le (by positivity) adj_101
  have pol_110 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) adj_101
  set s := sc.T ^ ((1 / 3 : ℝ) ^ 5) with hs
  have h_lt_710 : 0 < s := Real.rpow_pos_of_pos h_loc_18580 _
  have h_loc_13340 : sc.T = s ^ (243 : ℕ) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul h_loc_18580.le]; norm_num
  have h_le_335 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 = s⁻¹ ^ (81 : ℕ) := by
    rw [inv_pow, hs, ← Real.rpow_natCast, ← Real.rpow_mul h_loc_18580.le, ← Real.rpow_neg h_loc_18580.le, prime_power_residue_family_condition.neg_mul_error_bound]; norm_num
  have ho : o₁ sc = s⁻¹ := by
    rw [o₁, prime_power_residue_family_condition.neg_mul_error_bound, Real.rpow_neg h_loc_18580.le]
  have h_le_5896 : 10 ≤ s := by
    by_contra hlt
    push Not at hlt
    have h1 : s ^ 243 < (10 : ℝ) ^ 243 := pow_lt_pow_left₀ hlt h_lt_710.le (by norm_num)
    have h2 : (10 : ℝ) ^ 243 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h3 : sc.T < 10 ^ 5000 := by rw [h_loc_13340]; exact h1.trans_le h2
    exact absurd adj_101 (not_le.mpr h3)
  have hMs : M ≤ 2 * s := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ s := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    linarith
  set u := s⁻¹ with hu
  have hu0 : 0 < u := inv_pos.mpr h_lt_710
  have hu1 : u ≤ 1 / 10 := by
    rw [hu, one_div]; exact inv_anti₀ (by norm_num) h_le_5896
  have finite_family_of_valuation_bound : s * u = 1 := mul_inv_cancel₀ h_lt_710.ne'
  have h_loc_23 : sc.T⁻¹ = u ^ 243 := by rw [h_loc_13340, hu, inv_pow]
  have h_loc_11725 : M / sc.T ≤ 2 * u ^ 242 := by
    rw [div_eq_mul_inv, h_loc_23]
    calc M * u ^ 243 ≤ (2 * s) * u ^ 243 := by gcongr
      _ = 2 * ((s * u) * u ^ 242) := by ring
      _ = 2 * u ^ 242 := by rw [finite_family_of_valuation_bound, one_mul]
  have htT : 100 / t ≤ 100 * u ^ 243 := by
    rw [← h_loc_23, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) h_loc_18580 ht
  have hu2 : u ^ 2 ≤ 1 / 100 := by nlinarith
  have hu3 : u ^ 3 ≤ 1 / 1000 := by nlinarith
  have a1 : u ^ 80 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have a2 : u ^ 241 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have a3 : u ^ 242 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have e1 : u ^ 81 = u * u ^ 80 := by ring
  have e2 : u ^ 242 = u * u ^ 241 := by ring
  have spe_100 : u ^ 243 = u * u ^ 242 := by ring
  have evr_100 : u * u ^ 80 ≤ u * (1 / 100) := mul_le_mul_of_nonneg_left (a1.trans hu2) hu0.le
  have blm_100 : u * u ^ 241 ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (a2.trans hu3) hu0.le
  have def_100 : u * u ^ 242 ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (a3.trans hu3) hu0.le
  rw [h_le_335, ho]
  nlinarith

theorem exists_endpoint_scale_exponent_2 (hS : com_125.galois_field_measure_condition) : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : endpoint_order_condition Pl h_arg_11590 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ} {R'' : ℕ}
    (hH : CubicSplittingHeightData sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    RationalMatrixAlgebraConditions c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) → (m : ℝ) ≤ Θ →
    finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → ParametricSpecializationBounds a ν Hn wi →
    (t : ℝ) * sc.G ^ 5 + 2 ≤ R'' → (R'' : ℝ) ≤ sc.G ^ 7 →
    (∀ α, zc + c * Real.log sc.T ≤ Real.log (q α) ∧ zc + c * Real.log sc.T ≤ Real.log (e.skew_adjoint_of_hermitian_contraction a q α) ∧
      Real.log (q α) ≤ z ∧ Real.log (e.skew_adjoint_of_hermitian_contraction a q α) ≤ z) →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.skew_adjoint_of_hermitian_contraction a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (ζ : ∀ α, ResidueCellEstimate w sc (q α) (root_window_weight h η (root_certificate_family A f) α)), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
      prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (endpoint_root_certificate e h η lam A f))
        (e.inv_100 hH.inj wi t R'' hH.val_111 (Inv_100.wei_100 fun α => (ζ α).toInv_100)) lo
        (U - Real.log Hn - 20 * Real.log sc.T) (Θ * Real.sqrt η + 3 * o₁ sc) := by
  obtain ⟨c₀, hei_109⟩ := exists_endpoint_profile_exponent
  refine ⟨c₀ + 1, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_arg_11590 _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R'' hH hE h_loc_10696 h_loc_10017 hSup
    h_loc_11712 hR1 h_le_389 hq h_loc_5860 hlo h_mem_2319 h_loc_441 h_arg_11681 h_loc_2028 hUT ζ hζ
  have h_loc_1940 : RationalMatrixAlgebraConditions c₀ Θ sc h η (Fintype.card σ) := RationalMatrixAlgebraConditions.mono (Nat.le_succ c₀) hE
  have h_loc_22471 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc := hE.exists_small_power_specialization
  have adj_101 : (10 : ℝ) ^ 5000 ≤ sc.T := h_loc_22471.1
  have h_loc_18580 : 0 < sc.T := lt_of_lt_of_le (by positivity) adj_101
  have pol_110 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) adj_101
  have h_ne_zero_1243 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) adj_101
  clear adj_101
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have exc_101 : sc.T ^ c₀ ≤ (t : ℝ) := (pow_le_pow_right₀ pol_110 (Nat.le_succ c₀)).trans h_loc_10696
  have htT : sc.T ≤ (t : ℝ) := by
    have := pow_le_pow_right₀ pol_110 (Nat.succ_le_succ (Nat.zero_le c₀))
    rw [pow_one] at this
    exact this.trans h_loc_10696
  have h_lt_269 : (0 : ℝ) < t := lt_of_lt_of_le h_loc_18580 htT
  have hz : ∀ α, Real.log (q α) ≤ z := fun α => (hq α).2.2.1
  have hM : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hE.step_bound
  have hG : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have hrange : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ (R'' : ℝ) / t := by
    have h_loc_11725 : (Fintype.card σ : ℝ) ≤ sc.G := by
      refine hM.trans (le_trans ?_ hG)
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
        _ = sc.T := Real.rpow_one _
    have h_le_7418 : 10 ≤ sc.G := le_trans h_ne_zero_1243 hG
    have lift_compatibility_1 : (10 : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by norm_num) h_le_7418 3
    have h5 : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ sc.G ^ 5 := by
      have hne_106 : (0 : ℝ) ≤ sc.G := le_trans (by norm_num) h_le_7418
      have h_loc_3028 : sc.G * Fintype.card σ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left h_loc_11725 hne_106
      have h_le_5658 : (10 : ℝ) * 10 ≤ sc.G * sc.G := mul_le_mul h_le_7418 h_le_7418 (by norm_num) hne_106
      have h_le_2035 : Real.sqrt (Fintype.card σ) ≤ sc.G :=
        Real.sqrt_le_iff.mpr ⟨hne_106, by nlinarith⟩
      have h_le_7296 : Real.log sc.T ≤ sc.G := by
        have := Real.log_le_sub_one_of_pos h_loc_18580
        linarith
      have h_le_2297 : 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T ≤ 60 * (sc.G * sc.G) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul h_le_2035 h_le_7296 h_loc_3903 hne_106) (by norm_num)
      have real_log_identity : (sc.G * sc.G) * 10 ^ 3 ≤ (sc.G * sc.G) * sc.G ^ 3 :=
        mul_le_mul_of_nonneg_left lift_compatibility_1 (mul_nonneg hne_106 hne_106)
      have : sc.G ^ 5 = (sc.G * sc.G) * sc.G ^ 3 := by ring
      linarith only [h_loc_3028, h_le_5658, h_le_2297, real_log_identity, this]
    refine h5.trans ?_
    rw [le_div_iff₀ h_lt_269]
    nlinarith
  have outside_exceptional_primes : ∀ v, wit_102 (e.int_100 (ν v) (Inv_100.wei_100 fun α => (ζ α).toInv_100)) ((R'' : ℝ) / t)
      (((Fintype.card σ : ℝ) + 3) / sc.T) := fun v =>
    ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteTypeMeasure_2.finite_index_bounds_mono (residue_cell_family_bound_1 e ζ hζ (ν v) h_loc_22471 hM) hrange
  have h_loc_18341 : prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (root_certificate_family A f)) (Inv_100.wei_100 fun α => (ζ α).toInv_100) lo U (prime_power_residue_family_condition.neg_mul_error_bound sc 1) := by
    intro Q _ hQq h_loc_8283 lift_period_matrix
    have key : ∀ α, Le (prime_power_residue_family_condition.residue_shift_2 (Q α) (q α)) (lift_period_matrix α).toEquivariantApproximation.toInv_100 (ζ α).toInv_100 (prime_power_residue_family_condition.neg_mul_error_bound sc 1) := by
      intro α
      have hc0 : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr h_loc_18580
      have h_ne_zero_368 : Q α ≠ 0 := NeZero.ne _
      have : NeZero (Q α * ⌈sc.T⌉₊ ^ 10) := ⟨Nat.mul_ne_zero h_ne_zero_368 (pow_ne_zero _ hc0.ne')⟩
      have h_loc_23566 : (1 : ℝ) ≤ ⌈sc.T⌉₊ := by exact_mod_cast hc0
      have h_loc_13422 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by
        have := Nat.ceil_lt_add_one h_loc_18580.le
        linarith
      have h_lt_421 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero h_ne_zero_368
      have h_loc_20140 : Real.log ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) = Real.log (Q α) + 10 * Real.log ⌈sc.T⌉₊ := by
        push_cast
        rw [Real.log_mul h_lt_421.ne' (by positivity), Real.log_pow]
        norm_num
      have h_le_8756 : 0 ≤ Real.log (⌈sc.T⌉₊ : ℝ) := Real.log_nonneg h_loc_23566
      have h_loc_21374 : Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log 2 + Real.log sc.T := by
        rw [← Real.log_mul (by norm_num) h_loc_18580.ne']
        exact Real.log_le_log (by linarith) h_loc_13422
      have h_loc_5194 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
      have h_loc_10397 := h_loc_8283 α
      have h_loc_6345 : Real.log ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ U + 30 * Real.log sc.T := by
        rw [h_loc_20140]; nlinarith
      have h_loc_19705 : lo ≤ Real.log ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
        rw [h_loc_20140]; nlinarith
      have h_le_2898 := ((hSup (root_certificate_family A f α) (hH.ok α)).1 (Q α * ⌈sc.T⌉₊ ^ 10) h_loc_19705 h_loc_6345).some
      have h_loc_5239 : (Q α : ℝ) * sc.T ^ 10 ≤ ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
        push_cast
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_loc_18580.le (Nat.le_ceil _) 10) h_lt_421.le
      exact prime_power_residue_family_condition.invariant_pair_scale_comparison (fun _ _ => le_rfl) (lift_period_matrix α) (lift_period_matrix α) h_loc_5239 (h_loc_6345.trans hUT) h_le_2898 (hζ α) (hQq α)
        (by linarith [h_loc_10397.2]) h_loc_22471
    have hpi := ExtendedRiemannHypothesis_1.FiniteIndexData.weighted_product_estimate_1 key
    have hsq : Real.sqrt (∑ _α : σ, prime_power_residue_family_condition.neg_mul_error_bound sc 1 ^ 2) = prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card σ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (show (0 : ℝ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 from Real.rpow_nonneg h_loc_18580.le _), mul_comm]
    rw [hsq] at hpi
    exact hpi
  have h_mem_2460 := hei_109 (R' := R'') (o' := ((Fintype.card σ : ℝ) + 3) / sc.T) (δ := prime_power_residue_family_condition.neg_mul_error_bound sc 1) hH h_loc_1940 exc_101 h_loc_10017 hSup h_loc_11712 hz
    h_loc_5860 hlo hUT h_mem_2319 (Inv_100.wei_100 fun α => (ζ α).toInv_100) outside_exceptional_primes h_loc_18341
  refine residue_condition_mono le_rfl ?_ h_mem_2460
  have := scale_error_le h_loc_22471 (M := (Fintype.card σ : ℝ) + 3) (by positivity) (by linarith [hM]) htT
  linarith

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FiniteMeasure_1
