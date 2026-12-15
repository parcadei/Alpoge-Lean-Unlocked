module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.FiniteBallConditionOfLe_M17259
public import P.GeometricGrowthLeDyadicPow_M72963
public import P.BallIndicatorEqIntervalIndicator_M06170
public import P.IndicatorPairDecomposition_M53532

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter.FiniteLogSums_1

theorem exists_common_modulus_approximation_2 (hH : galois_field_measure_condition) (c' : ℕ) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset),
    RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ valuation_range : ℝ, 1 ≤ valuation_range → Real.log valuation_range ≤ Θ ^ 2 →
    ∃ (sc' : RationalUltrascale) (g' : FiniteSetWithZeroAndFinset) (k : Fin (m + 1) → ℕ),
      RationalMatrixAlgebraConditions c' sc' g' ∧ sc'.ω = sc.ω ∧ sc'.T = sc.T ∧ sc'.G = sc.G ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧
      4 * valuation_range * sc.T ^ 20 ≤ (2 : ℝ) ^ sc'.n ∧ g'.β = 10 * ϖ ∧
      2 * (1 - 3 / sc.T) ≤ Real.exp (g'.K * g'.η) ∧ Real.exp (g'.K * g'.η) ≤ 2 * (1 - 1 / sc.T) ∧
      (∀ i, sc'.n ≤ k i) ∧ denominator_growth_condition ((g'.β * sc'.T) ^ c') (fun i => 2 ^ k i) ∧
      (∀ i, valuation_range * (g'.β * sc'.T) ^ c' ≤ (2 : ℝ) ^ k i) ∧
      (∀ i, sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (c' * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i) ∧
      (∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) ∧
      ((fun μ => ∑ j ∈ Finset.range g'.K, (g'.tendsto_centered_value_log j).indicator 1 μ) =
        (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0)) ∧
      Nonempty (∀ i, w.InvariantPairApproximation sc' (2 ^ k i) (com_125.Cone.pri_103 sc'.n ((Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0)))) := by
  obtain ⟨cF, hF⟩ := com_125.exists_measure_approximation_exponent hH
  refine ⟨0, 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)), ?_⟩
  have hX1 : (c' + 22) * cF ≤ (c' + 22) * (cF + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hX2 : c' + 22 ≤ (c' + 22) * (cF + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h_loc_13642 : 1000 * (2 * (3 + cF + 5 * c') + 3) ≤
      1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) := Nat.le_add_right _ _
  have hcF : (c' + 21 + 1) * cF ≤ 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) := by
    have : (c' + 21 + 1) * cF = (c' + 22) * cF := rfl
    omega
  have h_le_3262 : 40 * (c' + 22) ≤ 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) := by
    omega
  generalize 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) = c at h_loc_13642 hcF h_le_3262 ⊢
  have h_lt_940 : (c' + 20 + 1) * 20 ≤ c := by linarith only [h_le_3262]
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter hS valuation_range hR1 h_le_6475
  obtain ⟨⟨⟨he, h_mem_1684⟩, -, h_loc_12435, h_loc_22088, hlo, hΛ, h_loc_9612, h_loc_5707, h_le_5311⟩, h_loc_15676, h_arg_13836, h_loc_7180⟩ := hE
  have h_loc_22210 : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by norm_num) h_loc_22210
  have pol_110 : 1 ≤ sc.T := le_trans (by norm_num) h_loc_22210
  have h_loc_7234 : 100 ≤ Θ := hS.hundred_le_theta
  have h_le_3767 : 0 ≤ Θ := by linarith only [h_loc_7234]
  have h_ne_zero_1056 : 0 < g.β := g.beta_condition
  have h_le_1196 : 100 ≤ g.β :=
    calc (100 : ℝ) ≤ sc.T := h_loc_22210
      _ ≤ sc.T ^ c := le_self_pow₀ pol_110 (by omega)
      _ ≤ g.β := h_loc_22088
  have hP1 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left adj_101.le (by linarith only [h_le_1196])
  have hP0 : 0 < g.β * sc.T := mul_pos h_ne_zero_1056 adj_101
  obtain ⟨p, hp⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
  have h_le_6472 : sc.lo ≤ sc.Y := (sc.exists_computable_growth_exponent p hp).1.trans (sc.exists_computable_growth_exponent p hp).2
  have h_le_1780 : 1 ≤ sc.lo := (one_le_pow₀ (pol_110.trans hP1)).trans hlo
  have h_le_6454 : 1 ≤ sc.Y := h_le_1780.trans h_le_6472
  have h_le_6189 : 0 ≤ Real.log sc.Y := Real.log_nonneg h_le_6454
  have h_loc_3706 : Real.log sc.Y ≤ Θ := hS.log_scale_bound_1
  have h_le_5078 : 0 ≤ Real.log (g.β * sc.T) := Real.log_nonneg (pol_110.trans hP1)
  have extension_size_le : (c : ℝ) * Real.log (g.β * sc.T) ≤ Θ := by
    rw [← Real.log_pow]
    exact (Real.log_le_log (pow_pos hP0 c) (hlo.trans h_le_6472)).trans h_loc_3706
  have hcR : (40 : ℝ) * ((c' : ℝ) + 22) ≤ c := by exact_mod_cast h_le_3262
  have h_le_6758 : ((c' : ℝ) + 22) * Real.log (g.β * sc.T) ≤ Θ :=
    (mul_le_mul_of_nonneg_right (by linarith only [hcR, (Nat.cast_nonneg c' : (0 : ℝ) ≤ c')]) h_le_5078).trans extension_size_le
  have h_loc_3903 : Real.log sc.T ≤ Real.log (g.β * sc.T) := Real.log_le_log adj_101 hP1
  have h_le_8332 : 20 * Real.log sc.T ≤ Θ := by
    have : 20 * Real.log (g.β * sc.T) ≤ ((c' : ℝ) + 22) * Real.log (g.β * sc.T) :=
      mul_le_mul_of_nonneg_right (by linarith only [(Nat.cast_nonneg c' : (0 : ℝ) ≤ c')]) h_le_5078
    linarith only [this, h_loc_3903, h_le_6758]
  have hi₀ : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right i₀ linear_approximation_filter).trans hS.index_add_offset_le
  have hlt_103 := g.inv_sq_pos
  have h_le_5400 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have h_le_7712 : Real.exp (i₀ * g.η) ≤ sc.T :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi₀ hlt_103.le)).trans h_loc_12435
  set β' : ℝ := 10 * (ϖ : ℝ) with hβ'
  have h_loc_22208 : β' = 4 * (g.β * Real.exp (i₀ * g.η)) := by rw [hβ', hS.radius_eq_scaled_exp]; ring
  have h_le_4799 : 4 * g.β ≤ β' := by rw [h_loc_22208]; nlinarith only [h_le_5400, h_ne_zero_1056]
  have h_le_3089 : β' ≤ 4 * g.β * sc.T := by rw [h_loc_22208]; nlinarith only [h_le_7712, h_ne_zero_1056]
  have h_le_4557 : 0 < β' := by linarith only [h_le_4799, h_ne_zero_1056]
  have h_le_3557 : β'⁻¹ ≤ sc.τ := (inv_anti₀ h_ne_zero_1056 (by linarith only [h_le_4799, h_ne_zero_1056])).trans h_mem_1684
  let g' : FiniteSetWithZeroAndFinset := finite_ball_data_1 β' sc.T h_le_4557 h_loc_22210
  have h_loc_8770 : Real.exp (g'.K * g'.η) = 2 * (1 - 2 / sc.T) := exp_mesh_length_eq β' sc.T h_le_4557 h_loc_22210
  have h_loc_6958 : (g'.K : ℝ) ≤ sc.T := Nat.floor_le adj_101.le
  have h_loc_20011 : 0 < 2 / sc.T := div_pos two_pos adj_101
  have h_le_7240 : Real.exp (g'.K * g'.η) ≤ sc.T := by rw [h_loc_8770]; linarith only [h_loc_20011, h_loc_22210]
  have hlo_118 : 0 < valuation_range := by linarith only [hR1]
  have hX : 1 ≤ 4 * valuation_range * sc.T ^ 20 := by
    have : 1 ≤ sc.T ^ 20 := one_le_pow₀ pol_110
    nlinarith only [this, hR1]
  set n' := inp_100 (4 * valuation_range * sc.T ^ 20) with h_arg_14002
  have h_loc_24530 : 1 ≤ n' := dyadic_exponent_pos _
  have hsq : 100 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right h_loc_7234 h_le_3767; linarith only [this]
  have form_nonneg_of_mem : (0 : ℝ) ≤ n' := Nat.cast_nonneg _
  have hn' : (n' : ℝ) ≤ 2 * Θ ^ 2 := by
    have h := Real.log_le_log (by positivity) (dyadic_cover_le_four_mul hX)
    rw [Real.log_pow, show 4 * (4 * valuation_range * sc.T ^ 20) = 2 ^ 4 * valuation_range * sc.T ^ 20 by ring,
      Real.log_mul (mul_pos (by norm_num) hlo_118).ne' (pow_pos adj_101 20).ne',
      Real.log_mul (by norm_num) hlo_118.ne', Real.log_pow, Real.log_pow] at h
    push_cast at h
    have exc_100 := Real.log_two_gt_d9
    have h_loc_11107 := Real.log_two_lt_d9
    have h1 : (n' : ℝ) * 0.69 ≤ n' * Real.log 2 := mul_le_mul_of_nonneg_left (by linarith only [exc_100]) form_nonneg_of_mem
    linarith only [h, h1, h_loc_11107, h_le_6475, h_le_8332, hsq, h_loc_7234]
  have hB := ultrascale_sqrt_bound (M := 3 + cF + 5 * c') (by linarith only [h_loc_7234] : (2 : ℝ) ≤ Θ) h_loc_13642 hS.theta_pow_le_scale
  push_cast at hB
  have h_loc_22852 : (0 : ℝ) ≤ cF := Nat.cast_nonneg _
  have h_ne_zero_1184 : (0 : ℝ) ≤ c' := Nat.cast_nonneg _
  have h_le_7599 : 0 ≤ Θ ^ 3 := pow_nonneg h_le_3767 3
  have h_le_476 : 2 * Θ ^ 3 ≤ 2 * ((3 : ℝ) + cF + 5 * c') * Θ ^ 3 := by
    linarith only [mul_nonneg h_loc_22852 h_le_7599, mul_nonneg h_ne_zero_1184 h_le_7599, h_le_7599]
  have h_loc_10516 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_loc_19524 : (n' : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (n' : ℝ) * Real.log sc.Y ≤ 2 * Θ ^ 2 * Θ := mul_le_mul hn' h_loc_3706 h_le_6189 (by positivity)
    linarith only [this, h_le_476, hB]
  have h_lt_684 : 0 < sc.T ^ (c' + 20) := pow_pos adj_101 _
  have h_le_8161 : sc.T ^ (c' + 20) ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 (by omega)
  have h_le_1166 : (sc.T ^ (c' + 20))⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ adj_101 (le_self_pow₀ pol_110 (by omega))
  have hτ_le : sc.τ ≤ ((sc.T ^ (c' + 20))⁻¹ / sc.T) ^ 4 :=
    sc.tau_eq_1.trans (pow_le_pow_left₀ (div_nonneg sc.ramification_index_pos.le adj_101.le)
      (div_le_div_of_nonneg_right (he.trans (inv_anti₀ h_lt_684 h_le_8161)) adj_101.le) 4)
  have continuous_matrix_eq : 1 ≤ sc.G := pol_110.trans sc.cubic_splitting_bound
  have hne_106 : 0 < sc.G := by linarith only [continuous_matrix_eq]
  have h_le_8546 : (sc.G / (sc.T ^ (c' + 20))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc (sc.G * sc.T ^ (c' + 20)) ^ 20 ≤ (sc.G * sc.G ^ (c' + 20)) ^ 20 :=
          pow_le_pow_left₀ (mul_nonneg hne_106.le h_lt_684.le)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ adj_101.le sc.cubic_splitting_bound _) hne_106.le) 20
      _ = sc.G ^ ((c' + 20 + 1) * 20) := by rw [← pow_succ', ← pow_mul]
      _ ≤ sc.G ^ c := pow_le_pow_right₀ continuous_matrix_eq h_lt_940
      _ ≤ sc.ω.Λ := h_arg_13836
  let sc' : RationalUltrascale :=
    { ω := sc.ω, n := n', T := sc.T, e := (sc.T ^ (c' + 20))⁻¹, τ := sc.τ, G := sc.G, lo := sc.lo,
      Y := sc.Y, exists_computable_growth_exponent := sc.exists_computable_growth_exponent, one_le_parameter := h_loc_24530, log_bound_eq := h_loc_19524.trans h_loc_10516, hundred_le_thirtieth_power := sc.hundred_le_thirtieth_power,
      cubic_splitting_bound := sc.cubic_splitting_bound, ramification_index_pos := inv_pos.2 h_lt_684, linear_count_le_log_cube := h_le_1166, tau_pos := sc.tau_pos, tau_eq_1 := hτ_le,
      bound_trans_eq := h_le_8546 }
  have symplectic_polynomial_condition_holds : ∀ (d : ℕ) (T₁ : ℝ), sc.T ≤ T₁ → T₁ ^ d ≤ sc.T ^ c → (β' * T₁) ^ d ≤ (g.β * sc.T) ^ c →
      AdmissibleScale d sc' g' T₁ := by
    intro d T₁ h_le_2019 h_loc_10579 h_loc_17078
    have h_lt_1038 : 0 < T₁ := by linarith only [h_le_2019, adj_101]
    refine ⟨h_loc_6958.trans h_le_2019, h_le_7240.trans h_le_2019, h_loc_10579.trans (h_loc_22088.trans (show g.β ≤ β' by linarith only [h_le_4799, h_ne_zero_1056])),
      h_loc_17078.trans hlo, h_loc_17078.trans hΛ, h_loc_9612, fun q hq => ⟨(h_loc_5707 q hq).1, (h_loc_5707 q hq).2.trans ?_⟩, h_le_5311⟩
    exact mul_le_mul_of_nonneg_left (by linarith only [inv_anti₀ (pow_pos h_lt_1038 d) h_loc_10579]) (Nat.cast_nonneg _)
  have h_le_3417 : β' * sc.T ≤ (g.β * sc.T) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right h_le_3089 adj_101.le
    have h4 : 4 * (g.β * sc.T ^ 2) ≤ g.β * (g.β * sc.T ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [h_le_1196]) (mul_nonneg h_ne_zero_1056.le (sq_nonneg _))
    linarith only [h1, h4]
  have h_le_4743 : (β' * sc.T) ^ c' ≤ (g.β * sc.T) ^ c := by
    calc (β' * sc.T) ^ c' ≤ ((g.β * sc.T) ^ 2) ^ c' :=
          pow_le_pow_left₀ (mul_pos h_le_4557 adj_101).le h_le_3417 c'
      _ = (g.β * sc.T) ^ (2 * c') := by rw [← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ (pol_110.trans hP1) (by omega)
  have h_loc_9387 : (sc.T ^ (c' + 20))⁻¹ ≤ sc.T ^ (-20 : ℝ) := by
    rw [Real.rpow_neg adj_101.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos adj_101 _) (pow_le_pow_right₀ pol_110 (by omega))
  have h_le_4956 : RationalMatrixAlgebraConditions c' sc' g' :=
    ⟨⟨⟨inv_anti₀ (pow_pos adj_101 _) (pow_le_pow_right₀ pol_110 (by omega)), h_le_3557⟩,
      symplectic_polynomial_condition_holds c' sc.T le_rfl (pow_le_pow_right₀ pol_110 (by omega)) h_le_4743⟩,
      h_le_4743.trans h_loc_15676, (pow_le_pow_right₀ continuous_matrix_eq (by omega)).trans h_arg_13836, ⟨h_loc_7180.1, h_loc_19524, h_loc_9387⟩⟩
  have h_le_4502 : 1 ≤ β' * sc.T := one_le_mul_of_one_le_of_one_le (by linarith only [h_le_4799, h_le_1196]) pol_110
  have hTT' : sc.T ≤ sc.T ^ (c' + 20) := le_self_pow₀ pol_110 (by omega)
  set Q : ℝ := (g.β * sc.T) ^ (c' + 21 + 1) with h_loc_22225
  have h_loc_3705 : 1 ≤ Q := one_le_pow₀ (pol_110.trans hP1)
  have h_le_6057 : β' * sc.T ^ (c' + 20) ≤ Q := by
    have e2 : 4 * sc.T ^ (c' + 21) ≤ sc.T ^ (c' + 21 + 1) := by
      rw [pow_succ sc.T (c' + 21)]; nlinarith only [pow_pos adj_101 (c' + 21), h_loc_22210]
    have h_lt_1081 : g.β ≤ g.β ^ (c' + 21 + 1) := le_self_pow₀ (by linarith only [h_le_1196]) (by omega)
    calc β' * sc.T ^ (c' + 20) ≤ (4 * g.β * sc.T) * sc.T ^ (c' + 20) :=
          mul_le_mul_of_nonneg_right h_le_3089 h_lt_684.le
      _ = g.β * (4 * sc.T ^ (c' + 21)) := by ring
      _ ≤ g.β ^ (c' + 21 + 1) * sc.T ^ (c' + 21 + 1) :=
          mul_le_mul h_lt_1081 e2 (mul_nonneg (by norm_num) (pow_pos adj_101 _).le) (pow_pos h_ne_zero_1056 _).le
      _ = Q := by rw [h_loc_22225, mul_pow]
  have h_le_6731 : β' * sc.T ≤ Q := (mul_le_mul_of_nonneg_left hTT' h_le_4557.le).trans h_le_6057
  have h_loc_6026 : (sc.T ^ (c' + 20)) ^ cF ≤ sc.T ^ c := by
    rw [← pow_mul]; exact pow_le_pow_right₀ pol_110 (le_trans (Nat.mul_le_mul_right cF (by omega)) hcF)
  have h_le_3847 : (β' * sc.T ^ (c' + 20)) ^ cF ≤ (g.β * sc.T) ^ c := by
    calc (β' * sc.T ^ (c' + 20)) ^ cF ≤ Q ^ cF := pow_le_pow_left₀ (mul_pos h_le_4557 h_lt_684).le h_le_6057 cF
      _ = (g.β * sc.T) ^ ((c' + 21 + 1) * cF) := by rw [h_loc_22225, ← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ (pol_110.trans hP1) hcF
  set K0 : ℝ := (β' * sc.T) ^ c' with h_arg_14166
  have h_le_4379 : 1 ≤ K0 := one_le_pow₀ h_le_4502
  set E : ℕ := cF + c' * (n' + 2) with h_loc_18443
  have h_loc_13118 : 1 ≤ sc.Y ^ n' := one_le_pow₀ h_le_6454
  have h_mem_1162 : 1 ≤ Q ^ E := one_le_pow₀ h_loc_3705
  set A : ℝ := valuation_range * sc.Y ^ n' * Q ^ E with h_arg_14139
  have hA1 : 1 ≤ A :=
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ A := mul_le_mul (mul_le_mul hR1 h_loc_13118 zero_le_one hlo_118.le) h_mem_1162 zero_le_one
          (mul_nonneg hlo_118.le (by linarith only [h_loc_13118]))
  have h_ne_zero_861 : 0 < A := by linarith only [hA1]
  have h_loc_379 : ∀ x : ℝ, ∀ e : ℕ, 0 ≤ x → x ≤ Q → e ≤ E → x ^ e ≤ Q ^ E := fun x e hx hxQ he =>
    (pow_le_pow_left₀ hx hxQ e).trans (pow_le_pow_right₀ h_loc_3705 he)
  have h_loc_13687 : ∀ y : ℝ, y ≤ Q ^ E → sc.Y ^ n' * y ≤ A := fun y hy => by
    calc sc.Y ^ n' * y ≤ sc.Y ^ n' * Q ^ E := mul_le_mul_of_nonneg_left hy (by linarith only [h_loc_13118])
      _ ≤ valuation_range * (sc.Y ^ n' * Q ^ E) := le_mul_of_one_le_left (mul_nonneg (by linarith only [h_loc_13118]) (by linarith only [h_mem_1162])) hR1
      _ = A := by rw [h_arg_14139, mul_assoc]
  set b : ℕ := n' + ⌈Real.logb 2 A⌉₊ with h_arg_12842
  have h_le_4276 : A ≤ 2 ^ b := by
    have h := geometric_growth_le_dyadic_pow h_ne_zero_861 0
    simp only [pow_zero, one_mul, scale_cutoff, mul_zero, zero_add] at h
    exact h.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
  let k : Fin (m + 1) → ℕ := fun i => b + (m - (i : ℕ)) * scale_cutoff K0 m
  have h_loc_1268 : ∀ i, (2 : ℝ) ^ b ≤ 2 ^ k i := fun i => pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
  have h_loc_102 : ∀ i, valuation_range * (β' * sc.T) ^ c' ≤ (2 : ℝ) ^ k i := fun i => by
    have h1 : (β' * sc.T) ^ c' ≤ sc.Y ^ n' * Q ^ E :=
      (h_loc_379 _ _ (mul_pos h_le_4557 adj_101).le h_le_6731 ((Nat.le_mul_of_pos_right c' (by omega)).trans (Nat.le_add_left _ _))).trans
        (le_mul_of_one_le_left (by linarith only [h_mem_1162]) h_loc_13118)
    calc valuation_range * (β' * sc.T) ^ c' ≤ valuation_range * (sc.Y ^ n' * Q ^ E) := mul_le_mul_of_nonneg_left h1 hlo_118.le
      _ = A := by rw [h_arg_14139, mul_assoc]
      _ ≤ _ := h_le_4276.trans (h_loc_1268 i)
  have hlo_156 : ∀ i, sc.Y ^ n' * (β' * sc.T) ^ (c' * (n' + 1)) ≤ (2 : ℝ) ^ k i := fun i =>
    (h_loc_13687 _ (h_loc_379 _ _ (mul_pos h_le_4557 adj_101).le h_le_6731
      ((Nat.mul_le_mul_left c' (by omega : n' + 1 ≤ n' + 2)).trans (Nat.le_add_left _ _)))).trans (h_le_4276.trans (h_loc_1268 i))
  have h_le_2849 : ∀ i, sc.Y ^ n' * (β' * sc.T ^ (c' + 20)) ^ cF ≤ (2 : ℝ) ^ k i := fun i =>
    (h_loc_13687 _ (h_loc_379 _ _ (mul_pos h_le_4557 h_lt_684).le h_le_6057 (Nat.le_add_right _ _))).trans (h_le_4276.trans (h_loc_1268 i))
  have h_loc_2990 : Real.log Q ≤ Θ := by
    have : Real.log Q = ((c' : ℝ) + 22) * Real.log (g.β * sc.T) := by
      rw [h_loc_22225, Real.log_pow]; push_cast; ring
    rw [this]; exact h_le_6758
  have h_le_7367 : Real.log A ≤ Θ ^ 2 + n' * Θ + E * Θ := by
    have e : Real.log A = Real.log valuation_range + n' * Real.log sc.Y + E * Real.log Q := by
      rw [h_arg_14139, Real.log_mul (mul_pos hlo_118 (pow_pos (by linarith only [h_le_6454]) n')).ne' (pow_pos (by linarith only [h_loc_3705]) E).ne',
        Real.log_mul hlo_118.ne' (pow_pos (by linarith only [h_le_6454]) n').ne', Real.log_pow, Real.log_pow]
    rw [e]
    have h1 : (n' : ℝ) * Real.log sc.Y ≤ n' * Θ := mul_le_mul_of_nonneg_left h_loc_3706 form_nonneg_of_mem
    have h2 : (E : ℝ) * Real.log Q ≤ E * Θ := mul_le_mul_of_nonneg_left h_loc_2990 (Nat.cast_nonneg _)
    linarith only [h_le_6475, h1, h2]
  have h_loc_23058 : Real.log K0 ≤ c' * Θ := by
    rw [h_arg_14166, Real.log_pow]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_log (mul_pos h_le_4557 adj_101) h_le_6731).trans h_loc_2990) h_ne_zero_1184
  have hm : (m : ℝ) ≤ Θ := by
    have : (m : ℝ) ≤ r := by exact_mod_cast hS.index_le_radius
    linarith only [this, hS.r_le]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hlo_107 : (E : ℝ) = cF + c' * (n' + 2) := by rw [h_loc_18443]; push_cast; ring
  have h_loc_3391 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
    have := mul_le_mul_of_nonneg_right h_loc_7234 (sq_nonneg Θ); linarith only [this]
  have h_le_7948 : Θ ≤ Θ ^ 3 := by linarith only [hsq, h_loc_3391, h_loc_7234]
  have h_le_4796 : Θ ^ 2 ≤ Θ ^ 3 := by linarith only [hsq, h_loc_3391, h_loc_7234]
  have h_le_7928 : ∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2 := by
    intro i
    have exc_100 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h_lt_410 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
    have hceil : ∀ x : ℝ, 1 ≤ x → (⌈Real.logb 2 x⌉₊ : ℝ) * Real.log 2 ≤ Real.log x + Real.log 2 := by
      intro x hx
      have h := (Nat.ceil_lt_add_one (Real.logb_nonneg (b := 2) (by norm_num) hx)).le
      calc (⌈Real.logb 2 x⌉₊ : ℝ) * Real.log 2 ≤ (Real.logb 2 x + 1) * Real.log 2 :=
            mul_le_mul_of_nonneg_right h exc_100.le
        _ = Real.log x + Real.log 2 := by rw [Real.logb, add_mul, div_mul_cancel₀ _ exc_100.ne', one_mul]
    rw [Real.log_pow]
    have hki : (k i : ℝ) ≤ b + m * scale_cutoff K0 m := by
      have : k i ≤ b + m * scale_cutoff K0 m := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
      exact_mod_cast this
    have hb : (b : ℝ) * Real.log 2 ≤ n' + Real.log A + 1 := by
      have h1 := hceil A hA1
      have h2 : (n' : ℝ) * Real.log 2 ≤ n' := mul_le_of_le_one_right form_nonneg_of_mem h_lt_410.le
      rw [h_arg_12842]; push_cast; linarith only [h1, h2, h_lt_410]
    have hd : (scale_cutoff K0 m : ℝ) * Real.log 2 ≤ 4 * m + c' * Θ + 1 := by
      have h1 := hceil K0 h_le_4379
      have h2 : (4 * m : ℝ) * Real.log 2 ≤ 4 * m := mul_le_of_le_one_right (by positivity) h_lt_410.le
      simp only [scale_cutoff]; push_cast; linarith only [h1, h2, h_lt_410, h_loc_23058]
    have entry_bound_and_exists_pullback : (k i : ℝ) * Real.log 2 ≤ (b : ℝ) * Real.log 2 + m * ((scale_cutoff K0 m : ℝ) * Real.log 2) := by
      linarith only [mul_le_mul_of_nonneg_right hki exc_100.le]
    have h_le_3771 : (m : ℝ) * ((scale_cutoff K0 m : ℝ) * Real.log 2) ≤ m * (4 * m + c' * Θ + 1) :=
      mul_le_mul_of_nonneg_left hd hm0
    have p1 : (n' : ℝ) * Θ ≤ 2 * Θ ^ 3 := by linarith only [mul_le_mul_of_nonneg_right hn' h_le_3767]
    have p2 : (c' : ℝ) * ((n' : ℝ) * Θ) ≤ c' * (2 * Θ ^ 3) := mul_le_mul_of_nonneg_left p1 h_ne_zero_1184
    have projection_eq_of_bracket_eq_zero : (m : ℝ) * (4 * m + c' * Θ + 1) ≤ Θ * (4 * Θ + c' * Θ + 1) :=
      mul_le_mul hm (by linarith only [hm]) (by linarith only [mul_nonneg h_ne_zero_1184 h_le_3767, hm0]) h_le_3767
    have transpose_mul_form_eq_form_mul : (cF : ℝ) * Θ ≤ cF * Θ ^ 3 := mul_le_mul_of_nonneg_left h_le_7948 h_loc_22852
    have closed_pair_orbit_bound : (c' : ℝ) * Θ ≤ c' * Θ ^ 3 := mul_le_mul_of_nonneg_left h_le_7948 h_ne_zero_1184
    have mul_vec_mem : (c' : ℝ) * Θ ^ 2 ≤ c' * Θ ^ 3 := mul_le_mul_of_nonneg_left h_le_4796 h_ne_zero_1184
    rw [hlo_107] at h_le_7367
    have h_loc_3471 : (k i : ℝ) * Real.log 2 ≤ (3 + cF + 5 * c') * Θ ^ 3 := by
      linarith only [entry_bound_and_exists_pullback, hb, h_le_3771, h_le_7367, hn', p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound, mul_vec_mem, h_loc_3391, hsq, h_loc_7234]
    linarith only [h_loc_3471, hB]
  have h_mem_715 : sc.τ ≤ ((sc.T ^ (c' + 20)) ^ cF)⁻¹ := by
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.ramification_index_pos.le adj_101.le
    have h1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one adj_101]; linarith only [sc.linear_count_le_log_cube, (div_le_one adj_101).mpr pol_110, pol_110]
    have h_loc_487 : sc.τ ≤ sc.e :=
      sc.tau_eq_1.trans ((pow_le_of_le_one h0 h1 (by norm_num)).trans (div_le_self sc.ramification_index_pos.le pol_110))
    exact h_loc_487.trans (he.trans (inv_anti₀ (pow_pos h_lt_684 _) h_loc_6026))
  have h_loc_17165 : ∀ i, (2 : ℝ) ^ k i ≤ Real.exp sc.T := fun i => by
    rw [← Real.exp_log (pow_pos two_pos (k i))]
    exact Real.exp_le_exp.mpr ((h_le_7928 i).trans (by linarith only [h_loc_10516, Real.rpow_nonneg adj_101.le (1 / 1000 : ℝ)]))
  have h_le_1248 : AdmissibleScale cF sc' g' (sc.T ^ (c' + 20)) := symplectic_polynomial_condition_holds cF _ hTT' h_loc_6026 h_le_3847
  have h23 : 2 / sc.T ≤ 3 / sc.T := div_le_div_of_nonneg_right (by norm_num) adj_101.le
  have h12 : 1 / sc.T ≤ 2 / sc.T := div_le_div_of_nonneg_right (by norm_num) adj_101.le
  refine ⟨sc', g', k, h_le_4956, rfl, rfl, rfl, rfl, rfl, self_le_dyadic_cover _, rfl, ?_, ?_,
    fun i => (Nat.le_add_right n' _).trans (Nat.le_add_right b _), exists_dyadic_scale_family h_le_4379 m b, h_loc_102, hlo_156, h_le_7928,
    sum_cell_indicators_eq_indicator g', ?_⟩
  · rw [h_loc_8770]; linarith only [h23]
  · rw [h_loc_8770]; linarith only [h12]
  · exact ⟨fun i => (hF w sc' g' (sc.T ^ (c' + 20)) hTT' le_rfl h_le_1248 (h_le_3847.trans h_loc_15676) h_mem_715 h_le_3557 _ (2 ^ k i)
      (interval_projection_family_bound sc'.n g'.β (g'.β * Real.exp (g'.K * g'.η))) (interval_projection_ball_bound g' _)
      (interval_projection_le_one _ _ _) (by push_cast; exact h_le_2849 i) (by push_cast; exact h_loc_17165 i)).some⟩

end ExtendedRiemannHypothesis_1.Filter
