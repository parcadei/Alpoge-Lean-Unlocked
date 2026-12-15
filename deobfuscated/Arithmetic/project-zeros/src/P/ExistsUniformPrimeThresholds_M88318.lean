module
public import P.RationalBoxApproximation_M51188
public import P.UltrascalePowerBounds_M06661
public import P.LocalExponentSumSubCorrection_M52190
public import P.UltrascaleProfileEstimate_M07908
public import P.FiniteBallEstimate_M71805
public import P.ExistsUniformPrimeGrowthBound_M32319

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

private theorem exp_scale_bounds_1 {ce c : ℕ} {B x : ℝ} {sc : RationalUltrascale} {h η : ℝ} (hS : ExtendedRiemannHypothesis_1.FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h)
    (hh : 0 < h) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 50) {k₀ k₁ : ℤ} (hk : k₀ ≤ k₁)
    (matrix_comparison_of_local_data : Real.exp (-(k₀ * η)) ≤ sc.T) (val_151 : Real.exp (k₁ * η) ≤ sc.T) (hK : ((k₁ - k₀ : ℤ) : ℝ) ≤ sc.T)
    (h_loc_12435 : Real.exp ((k₁ - k₀) * η) ≤ sc.T) {c' : ℕ} (hc : 2 * c' + 2 ≤ c) :
    AdmissibleScale c' sc (FinitePartition_3.interval_ball_data hh hη complex_coordinates k₀ k₁) sc.T ∧
      ((FinitePartition_3.interval_ball_data hh hη complex_coordinates k₀ k₁).β * sc.T) ^ c' ≤ sc.G := by
  have pol_110 : 1 ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : 0 < sc.T := by linarith
  have hKc : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by
    have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hk)
    exact_mod_cast h1
  have hβ : (FinitePartition_3.interval_ball_data hh hη complex_coordinates k₀ k₁).β = h * Real.exp (k₀ * η) := rfl
  have h_loc_16353 : 1 ≤ h := le_trans (one_le_pow₀ pol_110) hS.scale_pow_le_2
  have h_loc_7722 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_loc_16353 pol_110
  have hp := Real.exp_pos (k₀ * η)
  have h_le_5908 : h * Real.exp (k₀ * η) * sc.T ≤ (h * sc.T) ^ 2 := by
    have e1 : Real.exp (k₀ * η) ≤ Real.exp (k₁ * η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hη.le)
    have e2 : h * Real.exp (k₀ * η) ≤ h * sc.T := mul_le_mul_of_nonneg_left (e1.trans val_151) hh.le
    calc h * Real.exp (k₀ * η) * sc.T ≤ h * sc.T * sc.T := mul_le_mul_of_nonneg_right e2 adj_101.le
      _ ≤ h * sc.T * (h * sc.T) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left adj_101.le h_loc_16353) (by positivity)
      _ = (h * sc.T) ^ 2 := by ring
  have h_le_6179 : h ≤ h * Real.exp (k₀ * η) * sc.T := by
    have e1 : 1 ≤ Real.exp (k₀ * η) * sc.T := by
      rw [Real.exp_neg] at matrix_comparison_of_local_data
      have := mul_le_mul_of_nonneg_left matrix_comparison_of_local_data hp.le
      rwa [mul_inv_cancel₀ hp.ne'] at this
    nlinarith
  have h_ne_zero_1056 : 0 ≤ h * Real.exp (k₀ * η) * sc.T := by positivity
  have ten_101 : (h * Real.exp (k₀ * η) * sc.T) ^ c' ≤ (h * sc.T) ^ c := by
    calc (h * Real.exp (k₀ * η) * sc.T) ^ c' ≤ ((h * sc.T) ^ 2) ^ c' := pow_le_pow_left₀ h_ne_zero_1056 h_le_5908 c'
      _ = (h * sc.T) ^ (2 * c') := by rw [← pow_mul]
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_loc_7722 (by omega)
  have hcc : c' ≤ c := by omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hS.valuation_identity, ?_, hS.scale_bounds_1⟩, ?_⟩
  · show (((k₁ - k₀).toNat : ℕ) : ℝ) ≤ sc.T
    rw [hKc]
    exact_mod_cast hK
  · show Real.exp ((((k₁ - k₀).toNat : ℕ) : ℝ) * η) ≤ sc.T
    rw [hKc]
    exact h_loc_12435
  · rw [hβ]
    have e1 : sc.T ^ c' * sc.T ≤ h * Real.exp (k₀ * η) * sc.T := by
      calc sc.T ^ c' * sc.T = sc.T ^ (c' + 1) := by ring
        _ ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 (by omega)
        _ ≤ h := hS.scale_pow_le_2
        _ ≤ _ := h_le_6179
    exact le_of_mul_le_mul_right e1 adj_101
  · rw [hβ]
    exact ten_101.trans hS.lower_scale_ge
  · rw [hβ]
    exact ten_101.trans hS.bound_trans_eq
  · intro P hP
    obtain ⟨hl, hr⟩ := hS.thin P hP
    refine ⟨hl, hr.trans ?_⟩
    have : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 hcc)
    gcongr
  · rw [hβ]
    exact ten_101.trans hS.bound_eq_trans

theorem exists_uniform_prime_thresholds (hH : galois_field_measure_condition) : ∃ h_arg_12463 : ℕ, ∀ ce : ℕ, h_arg_12463 ≤ ce → ∃ cS : ℕ, ∀ c : ℕ, cS ≤ c →
    ∀ (B x : ℝ) (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (q₀ : ℕ) (lo U : ℝ),
    ExtendedRiemannHypothesis_1.FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → 0 < η → η ≤ 1 / 50 → k₀ ≤ k₁ →
    q₀.Prime → (q₀ : ℝ) ≤ sc.T → Real.exp ((k₁ - k₀) * η) ≤ q₀ * (1 - 1 / sc.T) →
    Real.exp (-(k₀ * η)) ≤ sc.T → (h * Real.exp (k₀ * η))⁻¹ ≤ sc.τ → Real.exp (k₁ * η) ≤ sc.T → ((k₁ - k₀ : ℤ) : ℝ) ≤ sc.T → m ≤ sc.n →
    ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ lo → U ≤ sc.T / 4 →
    finite_ball_condition w sc h η m k₀ k₁ lo U (m * Real.log q₀ + cS * Real.log sc.T) := by
  obtain ⟨tot_100, hC⟩ := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.exists_uniform_prime_growth_bound hH
  refine ⟨tot_100, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := FinitePartition_3.ultrascale_profile_estimate hH ce
  refine ⟨2 * (cF + tot_100) + 2, fun c hc => ?_⟩
  intro B x w sc h η m k₀ k₁ q₀ lo U hS h_loc_22471 hη complex_coordinates hk hq₀ h_loc_12004 parabolic_lie_automorphism_exp_of_nilpotent_ad matrix_comparison_of_local_data hτ val_151 hK hm hlo hU
  have pol_110 : 1 ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : 0 < sc.T := by linarith
  have hh : 0 < h := lt_of_lt_of_le (pow_pos adj_101 c) hS.scale_pow_le_2
  have h_le_4740 : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀.one_lt.le
  have h_loc_12435 : Real.exp ((k₁ - k₀) * η) ≤ sc.T := by
    have e1 : (q₀ : ℝ) * (1 - 1 / sc.T) ≤ q₀ := by
      have : 0 ≤ 1 / sc.T := by positivity
      nlinarith
    linarith
  have hKc : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by
    have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hk)
    exact_mod_cast h1
  obtain ⟨h_le_1248, h_loc_23403⟩ := exp_scale_bounds_1 hS hh hη complex_coordinates hk matrix_comparison_of_local_data val_151 hK h_loc_12435 (c' := cF) (by omega)
  obtain ⟨h_le_4505, analytic_polynomial_condition_13⟩ := exp_scale_bounds_1 hS hh hη complex_coordinates hk matrix_comparison_of_local_data val_151 hK h_loc_12435 (c' := tot_100) (by omega)
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_loc_16353 : 1 ≤ h := le_trans (one_le_pow₀ pol_110) hS.scale_pow_le_2
  have h_loc_7722 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_loc_16353 pol_110
  obtain ⟨IntegralFieldRealization, h_le_7967⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
  have h_le_6472 : sc.lo ≤ sc.Y := ((sc.exists_computable_growth_exponent IntegralFieldRealization h_le_7967).1).trans (sc.exists_computable_growth_exponent IntegralFieldRealization h_le_7967).2
  have h_le_1780 : (h * sc.T) ^ c ≤ sc.lo := hS.lower_scale_ge
  have h_le_6454 : 1 ≤ sc.Y := ((one_le_pow₀ h_loc_7722).trans h_le_1780).trans h_le_6472
  have h_mem_1528 : 0 < sc.Y := by linarith
  intro P hP
  obtain ⟨hst, h_le_3549, h_mem_1067, h_mem_156⟩ := FinitePartition_3.finite_ball_estimate P hP hh hη complex_coordinates
  have h_loc_7690 : nonnegative_function_family_bound sc.n (P.concatenate_intervals h η) :=
    ⟨hst.1, hst.2.1, hst.2.2.1, fun j hj => hst.2.2.2 j (hm.trans hj)⟩
  refine ⟨fun Q _ h_loc_8283 h_loc_3196 => ?_, fun q _ hqz h_mem_2319 => ?_⟩
  · have h_ne_zero_368 : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
    have h_loc_13687 : sc.Y ^ (sc.n + 2) ≤ Q := by
      rw [← Real.exp_log (pow_pos h_mem_1528 _), ← Real.exp_log h_ne_zero_368]
      refine Real.exp_le_exp.2 ?_
      rw [Real.log_pow]
      push_cast at hlo ⊢
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (cF + tot_100) + 2) h_loc_3903]
    have h_mem_2083 : ((FinitePartition_3.interval_ball_data hh hη complex_coordinates k₀ k₁).β * sc.T) ^ cF ≤ sc.Y ^ 2 := by
      obtain ⟨-, -, -, h_arg_9598, -⟩ := h_le_1248
      have e1 : ((FinitePartition_3.interval_ball_data hh hη complex_coordinates k₀ k₁).β * sc.T) ^ cF ≤ sc.lo := h_arg_9598
      nlinarith
    refine hF w sc _ h_le_1248 h_loc_23403 hS.eval_fderiv_eq_sum hτ (P.concatenate_intervals h η) Q h_loc_7690 h_mem_1067 h_le_3549 ?_ (by linarith)
    calc sc.Y ^ sc.n * ((FinitePartition_3.interval_ball_data hh hη complex_coordinates k₀ k₁).β * sc.T) ^ cF
        ≤ sc.Y ^ sc.n * sc.Y ^ 2 := mul_le_mul_of_nonneg_left h_mem_2083 (by positivity)
      _ = sc.Y ^ (sc.n + 2) := by ring
      _ ≤ Q := h_loc_13687
  · have tan_101 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
    refine hC w sc _ ⟨⟨?_, hτ⟩, h_le_4505⟩ analytic_polynomial_condition_13 q₀ hq₀ h_loc_12004 0 (FinitePartition_3.interval_ball_data hh hη complex_coordinates k₀ k₁).K
      (by simp) ?_ (P.concatenate_intervals h η) m hm hst h_le_3549 h_mem_1067 h_mem_156 q ?_ (by linarith)
    · rw [hS.eval_fderiv_eq_sum]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 hce)
    · show Real.exp ((((k₁ - k₀).toNat : ℕ) : ℝ) * η) ≤ _
      rw [hKc]
      exact parabolic_lie_automorphism_exp_of_nilpotent_ad
    · have h_ne_157 : (0 : ℝ) < q₀ := by linarith
      rw [← Real.exp_log (by positivity  : (0 : ℝ) < (q₀ : ℝ) ^ m * sc.T ^ tot_100), ← Real.exp_log tan_101]
      refine Real.exp_le_exp.2 ?_
      rw [Real.log_mul (by positivity)   (by positivity), Real.log_pow, Real.log_pow]
      push_cast at hqz ⊢
      have : (tot_100 : ℝ) ≤ 2 * (cF + tot_100) + 2 := by
        have : (0 : ℝ) ≤ cF := Nat.cast_nonneg _
        linarith
      nlinarith

theorem ultrascale_power_bounds_imp_estimate (hH : galois_field_measure_condition) : ∃ h_arg_12463 : ℕ, ∀ ce : ℕ, h_arg_12463 ≤ ce → ∃ cS : ℕ, ∀ c : ℕ, cS ≤ c →
    ∀ (B x : ℝ) (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (lo U : ℝ),
    ExtendedRiemannHypothesis_1.FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → 0 < η → η ≤ 1 / 50 → k₀ ≤ k₁ →
    Real.exp ((k₁ - k₀) * η) ≤ 4 →
    Real.exp (-(k₀ * η)) ≤ sc.T → (h * Real.exp (k₀ * η))⁻¹ ≤ sc.τ → Real.exp (k₁ * η) ≤ sc.T → ((k₁ - k₀ : ℤ) : ℝ) ≤ sc.T → m ≤ sc.n →
    ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ lo → U ≤ sc.T / 4 →
    finite_ball_condition w sc h η m k₀ k₁ lo U (m * Real.log 5 + cS * Real.log sc.T) := by
  obtain ⟨h_arg_12463, h1⟩ := exists_uniform_prime_thresholds hH
  refine ⟨h_arg_12463, fun ce hce => ?_⟩
  obtain ⟨cS, h2⟩ := h1 ce hce
  refine ⟨cS, fun c hc => ?_⟩
  intro B x w sc h η m k₀ k₁ lo U hS h_loc_22471 hη complex_coordinates hk parabolic_lie_automorphism_exp_of_nilpotent_ad matrix_comparison_of_local_data hτ val_151 hK hm hlo hU
  have hT := sc.hundred_le_thirtieth_power
  have h5 : Real.exp ((k₁ - k₀) * η) ≤ ((5 : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    have e1 : 1 / sc.T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    push_cast
    nlinarith
  have := h2 c hc B x w sc h η m k₀ k₁ 5 lo U hS h_loc_22471 hη complex_coordinates hk (by norm_num)
    (by push_cast; linarith) h5 matrix_comparison_of_local_data hτ val_151 hK hm hlo hU
  simpa using this

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility
