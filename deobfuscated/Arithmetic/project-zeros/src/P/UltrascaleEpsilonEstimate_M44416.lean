module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.ResidueMeasureOfGalois_M86618

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.NonnegativeLogBounds_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.SignedPairingIdentities

open Classical

theorem ultrascale_epsilon_estimate (c₀ c : ℕ) : ∃ c' : ℕ, ∀ c'' : ℕ, c' ≤ c'' → ∀ ce : ℕ, c₀ ≤ ce → 20 ≤ ce →
    ∀ (B x Θ : ℝ) (sc : RationalUltrascale) (h η ε₁ : ℝ) (M : ℕ), FiniteEntropy_1.UltrascalePowerBounds ce c'' B x sc h → UltrascaleParameterBounds c'' Θ sc h η M →
    0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ →
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc ∧ ∃ g : FiniteSetWithZeroAndFinset, g.η = η ∧ g.K = ⌈Real.log ε₁⁻¹ / η⌉₊ + ⌈Real.log 2 / η⌉₊ ∧
      g.β * Real.exp ((⌈Real.log ε₁⁻¹ / η⌉₊ : ℝ) * η) = h ∧ FiniteMeasureScaleBounds c₀ sc g ∧ AdmissibleScale c sc g sc.T ∧
      (g.β * sc.T) ^ c ≤ sc.G ∧ sc.G ^ c ≤ sc.ω.Λ := by
  refine ⟨max (max c₀ c + 1) 2500, ?_⟩
  intro c'' combined_constant_le ce h_ne_zero_336 h_le_1902 B x Θ sc h η ε₁ M hS hSt hε0 congruent_one_pow h_le_7869
  have hc1 : max c₀ c + 1 ≤ c'' := le_trans (le_max_left _ _) combined_constant_le
  have nor_101 : 2500 ≤ c'' := le_trans (le_max_right _ _) combined_constant_le
  have hc0 : c₀ + 1 ≤ c'' := le_trans (Nat.add_le_add_right (le_max_left c₀ c) 1) hc1
  have hcc : c + 1 ≤ c'' := le_trans (Nat.add_le_add_right (le_max_right c₀ c) 1) hc1
  have hΘ : (100 : ℝ) ≤ Θ := hSt.ge
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_3767 : (0 : ℝ) ≤ Θ := by linarith
  have h_loc_8039 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_18580 : (0 : ℝ) < sc.T := by linarith
  have h_le_419 : ∀ k, k ≤ c'' → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ h_le_5806 hk).trans hSt.pow_le
  have h_le_1350 : 8 * Θ ≤ sc.T := by
    have := h_le_419 2 (by omega)
    nlinarith
  have h_loc_3391 : Θ ^ 2 + Θ + 2 ≤ sc.T := by
    have := h_le_419 3 (by omega)
    nlinarith [sq_nonneg Θ, mul_le_mul_of_nonneg_left hΘ (sq_nonneg Θ)]
  have h_le_6305 : (1 : ℝ) ≤ sc.T ^ c'' := one_le_pow₀ pol_110
  have hh : sc.T ^ c'' ≤ h := hS.scale_pow_le_2
  have h_le_3732 : (1 : ℝ) ≤ h := h_le_6305.trans hh
  have h_le_1161 : (0 : ℝ) < h := by linarith
  have hη := hSt.coeff_gap_sub_one
  have h_le_1717 := hSt.eta
  have h_loc_3591 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have h_lt_232 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_le_4661 : η ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    have := hSt.error_le_inv_two_pow
    norm_num at *
    linarith
  have h_le_4759 : Real.exp η ≤ 2 := by
    calc Real.exp η ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h_le_4661
      _ = 2 := Real.exp_log (by norm_num)
  have exists_small_power_specialization : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc := by
    unfold prime_power_residue_family_condition.modular_divisibility_data_condition_1
    refine ⟨?_, ?_, ?_⟩
    · have e0 : (10 : ℝ) ^ 5000 = (10 ^ 2) ^ 2500 := pow_mul 10 2 2500
      have e1 : (10 : ℝ) ^ 2 = 100 := by norm_num
      rw [e0, e1]
      exact (pow_le_pow_left₀ (by norm_num) hΘ 2500).trans (h_le_419 _ nor_101)
    · have h1 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hSt.log_growth_bound_1
      have h2 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
        have h3 : Θ ^ (1000 : ℕ) ≤ sc.T := h_le_419 1000 (by omega)
        calc Θ = (Θ ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_3767]
              norm_num
          _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h3 (by norm_num)
      linarith
    · have e1 : sc.T ^ (-20 : ℝ) = (sc.T ^ (20 : ℕ))⁻¹ := by
        rw [Real.rpow_neg h_loc_18580.le]
        norm_cast
      rw [e1, hS.eval_fderiv_eq_sum]
      exact inv_anti₀ (pow_pos h_loc_18580 _) (pow_le_pow_right₀ pol_110 h_le_1902)
  have hlo_156 : (10 : ℝ) ≤ ε₁⁻¹ := by
    rw [← one_div, le_div_iff₀ hε0]
    linarith
  have h_lt_1201 : 0 < ε₁⁻¹ := inv_pos.mpr hε0
  have h_le_3421 : 0 ≤ Real.log ε₁⁻¹ := Real.log_nonneg (by linarith)
  have h_le_6330 : Real.log ε₁⁻¹ ≤ Θ := by
    have := Real.log_le_sub_one_of_pos h_lt_1201
    linarith
  set kl := ⌈Real.log ε₁⁻¹ / η⌉₊ with exists_compatible_local_transform
  set linear_approximation_filter := ⌈Real.log 2 / η⌉₊ with h_loc_10353
  have h_loc_11931 : (kl : ℝ) < Real.log ε₁⁻¹ / η + 1 := Nat.ceil_lt_add_one (div_nonneg h_le_3421 hη.le)
  have h_loc_1449 : (linear_approximation_filter : ℝ) < Real.log 2 / η + 1 := Nat.ceil_lt_add_one (div_nonneg h_lt_232.le hη.le)
  have h_le_6826 : 0 ≤ (kl : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le
  have h_loc_8209 : (kl : ℝ) * η ≤ Real.log ε₁⁻¹ + η := by
    have := mul_lt_mul_of_pos_right h_loc_11931 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at this
    linarith
  have h_loc_22944 : (linear_approximation_filter : ℝ) * η ≤ Real.log 2 + η := by
    have := mul_lt_mul_of_pos_right h_loc_1449 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at this
    linarith
  have h_loc_16504 : Real.exp ((kl : ℝ) * η) ≤ 2 * Θ := by
    calc Real.exp ((kl : ℝ) * η) ≤ Real.exp (Real.log ε₁⁻¹ + η) := Real.exp_le_exp.mpr h_loc_8209
      _ = ε₁⁻¹ * Real.exp η := by rw [Real.exp_add, Real.exp_log h_lt_1201]
      _ ≤ Θ * 2 := mul_le_mul h_le_7869 h_le_4759 (Real.exp_pos _).le h_le_3767
      _ = 2 * Θ := mul_comm _ _
  have h_loc_7853 : Real.exp ((linear_approximation_filter : ℝ) * η) ≤ 4 := by
    calc Real.exp ((linear_approximation_filter : ℝ) * η) ≤ Real.exp (Real.log 2 + η) := Real.exp_le_exp.mpr h_loc_22944
      _ = 2 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 4 := by linarith
  have h_le_363 : ((kl + linear_approximation_filter : ℕ) : ℝ) ≤ sc.T := by
    push_cast
    have a1 : Real.log ε₁⁻¹ / η ≤ Θ * Θ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul h_le_6330 h_le_1717 (inv_nonneg.mpr hη.le) h_le_3767
    have a2 : Real.log 2 / η ≤ Θ := by
      rw [div_eq_mul_inv]
      calc Real.log 2 * η⁻¹ ≤ 1 * Θ := mul_le_mul h_loc_3591.le h_le_1717 (inv_nonneg.mpr hη.le) zero_le_one
        _ = Θ := one_mul _
    nlinarith
  have h_loc_12435 : Real.exp (((kl + linear_approximation_filter : ℕ) : ℝ) * η) ≤ sc.T := by
    push_cast
    rw [add_mul, Real.exp_add]
    calc Real.exp ((kl : ℝ) * η) * Real.exp ((linear_approximation_filter : ℝ) * η) ≤ (2 * Θ) * 4 :=
          mul_le_mul h_loc_16504 h_loc_7853 (Real.exp_pos _).le (by linarith)
      _ ≤ sc.T := by linarith
  have h_le_2881 : h * Real.exp (-((kl : ℝ) * η)) * Real.exp ((kl : ℝ) * η) = h := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h_le_8096 : h * Real.exp (-((kl : ℝ) * η)) ≤ h :=
    mul_le_of_le_one_right h_le_1161.le (Real.exp_le_one_iff.mpr (by linarith))
  have h_ne_zero_1056 : 0 < h * Real.exp (-((kl : ℝ) * η)) := mul_pos h_le_1161 (Real.exp_pos _)
  have h_loc_16353 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
  obtain ⟨g, h_lt_389, h_mem_1242, h_loc_8429⟩ : ∃ g : FiniteSetWithZeroAndFinset, g.β = h * Real.exp (-((kl : ℝ) * η)) ∧ g.η = η ∧ g.K = kl + linear_approximation_filter :=
    ⟨⟨h * Real.exp (-((kl : ℝ) * η)), η, kl + linear_approximation_filter, h_ne_zero_1056, hη, by linarith [hSt.error_le_inv_two_pow]⟩, rfl, rfl, rfl⟩
  have h_mem_2083 : g.β * sc.T ≤ h * sc.T := by
    rw [h_lt_389]
    exact mul_le_mul_of_nonneg_right h_le_8096 h_loc_18580.le
  have h_loc_7584 : 0 ≤ g.β * sc.T := by
    rw [h_lt_389]
    exact mul_nonneg h_ne_zero_1056.le h_loc_18580.le
  have h_loc_6651 : ∀ a : ℕ, a + 1 ≤ c'' → AdmissibleScale a sc g sc.T := by
    intro a ha
    unfold AdmissibleScale
    refine ⟨?_, ?_, ?_, ?_, ?_, hS.valuation_identity, ?_, hS.scale_bounds_1⟩
    · rw [h_loc_8429]
      exact h_le_363
    · rw [h_loc_8429, h_mem_1242]
      exact h_loc_12435
    · have e1 : sc.T ^ a * sc.T ≤ h := by
        rw [← pow_succ]
        exact (pow_le_pow_right₀ pol_110 ha).trans hh
      have e2 : sc.T ^ a * Real.exp ((kl : ℝ) * η) ≤ g.β * Real.exp ((kl : ℝ) * η) := by
        rw [h_lt_389, h_le_2881]
        calc sc.T ^ a * Real.exp ((kl : ℝ) * η) ≤ sc.T ^ a * sc.T :=
              mul_le_mul_of_nonneg_left (h_loc_16504.trans (by linarith)) (pow_pos h_loc_18580 a).le
          _ ≤ h := e1
      exact le_of_mul_le_mul_right e2 (Real.exp_pos _)
    · exact (pow_le_pow_left₀ h_loc_7584 h_mem_2083 a).trans ((pow_le_pow_right₀ h_loc_16353 (by omega)).trans hS.lower_scale_ge)
    · exact (pow_le_pow_left₀ h_loc_7584 h_mem_2083 a).trans ((pow_le_pow_right₀ h_loc_16353 (by omega)).trans hS.bound_trans_eq)
    · intro P hP
      obtain ⟨p1, p2⟩ := hS.thin P hP
      refine ⟨p1, p2.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
      have : (sc.T ^ c'')⁻¹ ≤ (sc.T ^ a)⁻¹ :=
        inv_anti₀ (pow_pos h_loc_18580 _) (pow_le_pow_right₀ pol_110 (by omega))
      linarith
  refine ⟨exists_small_power_specialization, g, h_mem_1242, h_loc_8429, ?_, ?_, h_loc_6651 c hcc, ?_, ?_⟩
  · rw [h_lt_389]
    exact h_le_2881
  · unfold FiniteMeasureScaleBounds
    refine ⟨⟨?_, ?_⟩, h_loc_6651 c₀ hc0⟩
    · rw [hS.eval_fderiv_eq_sum]
      exact inv_anti₀ (pow_pos h_loc_18580 _) (pow_le_pow_right₀ pol_110 h_ne_zero_336)
    · rw [h_lt_389, mul_inv, Real.exp_neg, inv_inv]
      calc h⁻¹ * Real.exp ((kl : ℝ) * η) ≤ h⁻¹ * sc.T :=
            mul_le_mul_of_nonneg_left (h_loc_16504.trans (by linarith)) (inv_nonneg.mpr h_le_1161.le)
        _ = sc.T * h⁻¹ := mul_comm _ _
        _ ≤ sc.τ := hS.scale_mul_inv_le_tau
  · exact (pow_le_pow_left₀ h_loc_7584 h_mem_2083 c).trans ((pow_le_pow_right₀ h_loc_16353 (by omega)).trans hS.bound_eq_trans)
  · have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := pol_110.trans sc.cubic_splitting_bound
    exact (pow_le_pow_right₀ continuous_matrix_eq (by omega)).trans hS.growth_pow_le_lambda

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.NonnegativeLogBounds_1
