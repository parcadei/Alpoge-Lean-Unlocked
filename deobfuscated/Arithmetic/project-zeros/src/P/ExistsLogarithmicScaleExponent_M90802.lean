module

public import P.FiniteBallParameters_M52628
public import P.UltrascalePowerBounds_M06661
public import P.NegMulErrorBound_M48366

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem exp_le_pow_of_le_log {c : ℕ} {Θ y : ℝ} (hΘ : 100 ≤ Θ) (hy : y ≤ c * Real.log Θ + 2) :
    Real.exp y ≤ Θ ^ (c + 1) := by
  have h_le_3767 : 0 < Θ := by linarith
  have intertwine_transformed_operator : Real.exp 2 ≤ Θ := by
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]
    nlinarith
  calc Real.exp y ≤ Real.exp (c * Real.log Θ + 2) := Real.exp_le_exp.mpr hy
    _ = Θ ^ c * Real.exp 2 := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log h_le_3767]
    _ ≤ Θ ^ c * Θ := by gcongr
    _ = Θ ^ (c + 1) := (pow_succ Θ c).symm

theorem nat_cast_le_pow {Θ : ℝ} (hΘ : 2 ≤ Θ) (n : ℕ) : (n : ℝ) ≤ Θ ^ n := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) n
  rw [add_sub_cancel] at h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem exists_logarithmic_scale_exponent : ∀ c₀ c : ℕ, ∃ c' : ℕ, ∀ (ce : ℕ) (B x : ℝ) (sc : RationalUltrascale) (h η Θ : ℝ) (hh : 0 < h) (hη : 0 < η)
    (complex_coordinates : η ≤ 1 / 50) (i₀ linear_approximation_filter : ℕ), FiniteEntropy_1.UltrascalePowerBounds ce c' B x sc h → c₀ ≤ ce → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → 100 ≤ Θ →
    Θ ^ c' ≤ sc.T → η⁻¹ ≤ Θ → (i₀ : ℝ) * η ≤ c * Real.log Θ + 1 → linear_approximation_filter = ⌈Real.log 2 / η⌉₊ →
    FiniteMeasureScaleBounds c₀ sc (Base.finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter) ∧ AdmissibleScale c sc (Base.finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter) sc.T ∧
      ((Base.finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter).β * sc.T) ^ c ≤ sc.G := by
  intro c₀ c
  refine ⟨c₀ + c + 6, ?_⟩
  intro ce B x sc h η Θ hh hη complex_coordinates i₀ linear_approximation_filter hS hce _ hΘ theta_pow_le_scale_1 h_le_2539 hi₀ h_loc_10353
  obtain ⟨g, hg⟩ : ∃ g, g = Base.finite_ball_parameters h η hh hη complex_coordinates i₀ linear_approximation_filter := ⟨_, rfl⟩
  rw [← hg]
  have hβ : g.β = h * Real.exp (-((i₀ : ℝ) * η)) := by rw [hg]; rfl
  have h_loc_8429 : g.K = i₀ + linear_approximation_filter := by rw [hg]; rfl
  have h_mem_1242 : g.η = η := by rw [hg]; rfl
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_3767 : (0 : ℝ) < Θ := by linarith
  have h_le_419 : ∀ n, n ≤ c₀ + c + 6 → Θ ^ n ≤ sc.T := fun n hn =>
    (pow_le_pow_right₀ h_le_5806 hn).trans theta_pow_le_scale_1
  have exh_100 : 0 ≤ Real.log Θ := Real.log_nonneg h_le_5806
  have h_le_6259 : Real.log Θ ≤ Θ := (Real.log_le_sub_one_of_pos h_le_3767).trans (by linarith)
  have h_le_1717 : 0 < η⁻¹ := inv_pos.mpr hη
  have exc_100 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
  have h_le_6659 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hE : Real.exp (i₀ * η) ≤ sc.T :=
    (exp_le_pow_of_le_log hΘ (by linarith)).trans (h_le_419 (c + 1) (by omega))
  have h_loc_13188 : (linear_approximation_filter : ℝ) < Real.log 2 / η + 1 := by
    rw [h_loc_10353]; exact Nat.ceil_lt_add_one (div_nonneg h_le_6659 hη.le)
  have h_loc_22944 : (linear_approximation_filter : ℝ) * η ≤ 1 := by
    have h1 : (linear_approximation_filter : ℝ) * η < (Real.log 2 / η + 1) * η := mul_lt_mul_of_pos_right h_loc_13188 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at h1
    linarith
  have h_loc_17605 : (linear_approximation_filter : ℝ) ≤ Θ + 1 := by
    have h1 : Real.log 2 / η ≤ Θ := by
      rw [div_eq_mul_inv]
      calc Real.log 2 * η⁻¹ ≤ 1 * η⁻¹ := mul_le_mul_of_nonneg_right (by linarith) h_le_1717.le
        _ ≤ Θ := by linarith
    linarith
  have hi : (i₀ : ℝ) ≤ (c * Θ + 1) * Θ := by
    have h1 : (i₀ : ℝ) = (i₀ * η) * η⁻¹ := by field_simp
    have h2 : (c : ℝ) * Real.log Θ + 1 ≤ c * Θ + 1 := by
      have := Nat.cast_nonneg (α := ℝ) c
      nlinarith
    rw [h1]
    exact mul_le_mul (hi₀.trans h2) h_le_2539 h_le_1717.le (by positivity)
  have hK : (g.K : ℝ) ≤ sc.T := by
    rw [h_loc_8429]
    push_cast
    have hc := nat_cast_le_pow (by linarith : (2 : ℝ) ≤ Θ) (c + 3)
    push_cast at hc
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have h3 : (i₀ : ℝ) + linear_approximation_filter ≤ (c + 3) * Θ ^ 2 := by nlinarith
    calc (i₀ : ℝ) + linear_approximation_filter ≤ (c + 3) * Θ ^ 2 := h3
      _ ≤ Θ ^ (c + 3) * Θ ^ 2 := by gcongr
      _ = Θ ^ (c + 5) := by rw [← pow_add]
      _ ≤ sc.T := h_le_419 (c + 5) (by omega)
  have h_loc_12435 : Real.exp (g.K * g.η) ≤ sc.T := by
    rw [h_loc_8429, h_mem_1242]
    push_cast
    refine (exp_le_pow_of_le_log hΘ ?_).trans (h_le_419 (c + 1) (by omega))
    nlinarith
  have h_loc_16353 : 1 ≤ h * sc.T := by
    have : 1 ≤ h := (one_le_pow₀ pol_110).trans hS.scale_pow_le_2
    nlinarith
  have h_le_8096 : g.β ≤ h := by
    rw [hβ]
    have : Real.exp (-((i₀ : ℝ) * η)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := Nat.cast_nonneg (α := ℝ) i₀; nlinarith
    nlinarith
  have h_mem_2083 : ∀ d, d ≤ c₀ + c + 6 → (g.β * sc.T) ^ d ≤ (h * sc.T) ^ (c₀ + c + 6) := by
    intro d hd
    calc (g.β * sc.T) ^ d ≤ (h * sc.T) ^ d :=
          pow_le_pow_left₀ (mul_nonneg g.beta_condition.le adj_101.le) (by nlinarith) d
      _ ≤ (h * sc.T) ^ (c₀ + c + 6) := pow_le_pow_right₀ h_loc_16353 hd
  have h_le_1680 : ∀ d, d + 1 ≤ c₀ + c + 6 → AdmissibleScale d sc g sc.T := by
    intro d hd
    unfold AdmissibleScale
    refine ⟨hK, h_loc_12435, ?_, (h_mem_2083 d (by omega)).trans hS.lower_scale_ge, (h_mem_2083 d (by omega)).trans hS.bound_trans_eq,
      hS.valuation_identity, ?_, hS.scale_bounds_1⟩
    · rw [hβ, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      calc sc.T ^ d * Real.exp (i₀ * η) ≤ sc.T ^ d * sc.T := by gcongr
        _ = sc.T ^ (d + 1) := (pow_succ _ _).symm
        _ ≤ sc.T ^ (c₀ + c + 6) := pow_le_pow_right₀ pol_110 hd
        _ ≤ h := hS.scale_pow_le_2
    · have hinv : (sc.T ^ (c₀ + c + 6))⁻¹ ≤ (sc.T ^ d)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega))
      intro P hP
      obtain ⟨h1, h2⟩ := hS.thin P hP
      exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩
  refine ⟨?_, h_le_1680 c (by omega), (h_mem_2083 c (by omega)).trans hS.bound_eq_trans⟩
  unfold FiniteMeasureScaleBounds
  refine ⟨⟨?_, ?_⟩, h_le_1680 c₀ (by omega)⟩
  · rw [hS.eval_fderiv_eq_sum]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 hce)
  · rw [hβ, mul_inv, Real.exp_neg, inv_inv]
    calc h⁻¹ * Real.exp (i₀ * η) ≤ h⁻¹ * sc.T := mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hh.le)
      _ = sc.T * h⁻¹ := mul_comm _ _
      _ ≤ sc.τ := hS.scale_mul_inv_le_tau

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition
