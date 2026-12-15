module
public import P.LogMulLeOfFactorialBound_M96641

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate.RealGrowth_1

theorem product_le_large_power {Θ P M n : ℝ} (hΘ : 100 ≤ Θ) (hP0 : 0 ≤ P) (hP : P ≤ Θ) (first_period_eq : 0 ≤ M) (hM : M ≤ Θ) (form_nonneg_of_mem : 0 ≤ n)
    (hn : n ≤ Θ) : P * 2 * (M * (1200 * n + 1)) ≤ Θ ^ 40 := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have e1 : P * 2 * (M * (1200 * n + 1)) ≤ Θ * 2 * (Θ * (1201 * Θ)) := by
    gcongr; linarith
  have e2 : Θ * 2 * (Θ * (1201 * Θ)) ≤ Θ ^ 5 := by
    have : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
    have h3 : 0 ≤ Θ ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this h3]
  exact e1.trans (e2.trans (pow_le_pow_right₀ h1 (by norm_num)))

theorem is_term_conditional_prod {C h M n D h_arg_120 Θ : ℝ} (hΘ : 100 ≤ Θ) (integral_finset : 1 ≤ C) (h_le_1542 : C * 10 ^ 7 ≤ n) (hn : n ≤ Θ) (first_period_eq : 0 ≤ M)
    (hM : M ≤ Θ) (hh : 0 ≤ h) (hD0 : 0 ≤ D) (hD : D ≤ h * Θ) (h_arg_9258 : 0 ≤ h_arg_120) (h_loc_16208 : h_arg_120 ≤ Θ) :
    (1200 * n + 1) * D + C * h * (M * (1200 * n + 1)) * (1202 * n) * (h_arg_120 + 1) ≤ h * Θ ^ 40 := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have form_nonneg_of_mem : 0 ≤ n := by nlinarith
  have e1 : (1200 * n + 1) * D ≤ (1201 * Θ) * (h * Θ) := mul_le_mul (by linarith) hD (by positivity) (by positivity)
  have e2 : C * h * (M * (1200 * n + 1)) * (1202 * n) * (h_arg_120 + 1) ≤
      (Θ / 10 ^ 7) * h * (Θ * (1201 * Θ)) * (1202 * Θ) * (2 * Θ) := by
    have hC : C ≤ Θ / 10 ^ 7 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have analytic_geometry : 0 ≤ C := by linarith
    gcongr <;> linarith
  have spe_100 : (1201 * Θ) * (h * Θ) + (Θ / 10 ^ 7) * h * (Θ * (1201 * Θ)) * (1202 * Θ) * (2 * Θ) ≤ h * Θ ^ 40 := by
    have : (1201 * Θ) * Θ + (Θ / 10 ^ 7) * (Θ * (1201 * Θ)) * (1202 * Θ) * (2 * Θ) ≤ Θ ^ 5 := by
      have : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
      have h3 : 0 ≤ Θ ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this h3]
    have h5 : Θ ^ 5 ≤ Θ ^ 40 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left (this.trans h5) hh]
  linarith

theorem scaled_error_le_inv_sqrt {T Θ o : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ) (theta_pow_le_scale_1 : Θ ^ (10 ^ 6 : ℕ) ≤ T ^ (1 / 10 ^ 5 : ℝ))
    (h_le_1001 : 0 ≤ o) (ho : o ≤ T ^ (-(3 / 5 : ℝ))) :
    Θ ^ 2 * o + 2 * T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) := by
  have adj_101 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have g1 := scaled_rpow_le_of_exponent_gap hT hΘ theta_pow_le_scale_1 (a := 1 / 2) (b := 3 / 5) (by norm_num)
  have g2 := scaled_rpow_le_of_exponent_gap hT hΘ theta_pow_le_scale_1 (a := 1 / 2) (b := 9 / 10) (by norm_num)
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_1350 : Θ ^ 2 ≤ Θ ^ 1000 := pow_le_pow_right₀ h1 (by norm_num)
  have a0 := Real.rpow_nonneg adj_101.le (-(3 / 5 : ℝ))
  have exi_122 := Real.rpow_nonneg adj_101.le (-(9 / 10 : ℝ))
  have h_le_3767 : 0 ≤ Θ ^ 1000 := by positivity
  have e1 : Θ ^ 2 * o ≤ Θ ^ 1000 * T ^ (-(3 / 5 : ℝ)) := mul_le_mul h_le_1350 ho h_le_1001 h_le_3767
  have e2 : 1 ≤ Θ ^ 1000 := one_le_pow₀ h1
  nlinarith [mul_le_mul_of_nonneg_right e2 exi_122]

theorem sqrt_scaled_product_le_one {n X P : ℝ} (hP : 1 ≤ P) (h : P * Real.sqrt (n * X) * 10 ^ 12 ≤ 1) :
    Real.sqrt (400 * n * X) ≤ 1 := by
  have e : Real.sqrt (400 * n * X) = 20 * Real.sqrt (n * X) := by
    rw [show (400 : ℝ) * n * X = 20 ^ 2 * (n * X) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [e]
  have := Real.sqrt_nonneg (n * X)
  nlinarith

theorem matrix_reduction_of_auxiliary_bounds {Θ M n P q : ℝ} (hΘ : 100 ≤ Θ) (first_period_eq : 0 ≤ M) (hM : M ≤ Θ) (form_nonneg_of_mem : 0 ≤ n) (hn : n ≤ Θ) (hP0 : 0 ≤ P)
    (hP : P ≤ Θ) (tan_101 : 0 ≤ q) (hq : q ≤ Θ) : M * (1200 * n + 1) * P * q * 10 ^ 100 ≤ Θ ^ 110 := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have e1 : M * (1200 * n + 1) * P * q ≤ Θ * (1201 * Θ) * Θ * Θ := by gcongr; linarith
  have e2 : (10 : ℝ) ^ 104 ≤ Θ ^ 106 := by
    calc (10 : ℝ) ^ 104 = 100 ^ 52 := by norm_num
      _ ≤ Θ ^ 52 := by gcongr
      _ ≤ Θ ^ 106 := pow_le_pow_right₀ h1 (by norm_num)
  have spe_100 : Θ * (1201 * Θ) * Θ * Θ * 10 ^ 100 ≤ Θ ^ 110 := by
    have : Θ * (1201 * Θ) * Θ * Θ * 10 ^ 100 = 1201 * 10 ^ 100 * Θ ^ 4 := by ring
    rw [this, show Θ ^ 110 = Θ ^ 106 * Θ ^ 4 by ring]
    have h4 : 0 ≤ Θ ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right e2 h4]
  nlinarith

theorem scaled_product_le {P X h Θ t : ℝ} (hΘ : 100 ≤ Θ) (hP0 : 0 ≤ P) (hP : P ≤ Θ) (h_loc_24386 : 0 ≤ X) (hX : X ≤ h * Θ ^ 40)
    (hh : 1 ≤ h) (ht : Θ ^ 41 * 10 ^ 200 ≤ t) : P * (X + h) * 10 ^ 150 ≤ h * t := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have e1 : X + h ≤ 2 * h * Θ ^ 40 := by nlinarith [one_le_pow₀ h1 (n := 40)]
  have e2 : P * (X + h) ≤ Θ * (2 * h * Θ ^ 40) := mul_le_mul hP e1 (by linarith) (by linarith)
  have spe_100 : Θ * (2 * h * Θ ^ 40) * 10 ^ 150 ≤ h * t := by
    have : Θ * (2 * h * Θ ^ 40) * 10 ^ 150 = h * (Θ ^ 41 * (2 * 10 ^ 150)) := by ring
    rw [this]
    have h0 : (0 : ℝ) ≤ Θ ^ 41 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show Θ ^ 41 * (2 * 10 ^ 150) ≤ t by nlinarith) (by linarith : (0:ℝ) ≤ h)]
  nlinarith

theorem mul_le_small_rpow {N X T : ℝ} (pol_110 : 1 ≤ T) (lie_103 : 0 ≤ N) (hN : N ≤ T ^ (1 / 2000 : ℝ)) (h_loc_24386 : 0 ≤ X)
    (hX : X ≤ T ^ (1 / 10 ^ 5 : ℝ)) : N * X ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : (0 : ℝ) < T := by linarith
  have e : T ^ (1 / 1000 : ℝ) = T ^ (1 / 2000 : ℝ) * T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add h0]; norm_num
  have hX' : X ≤ T ^ (1 / 2000 : ℝ) := hX.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))
  rw [e]; exact mul_le_mul hN hX' h_loc_24386 (Real.rpow_nonneg h0.le _)

theorem multiplier_growth_bound {N X h T eta_100 : ℝ} (pol_110 : 1 ≤ T) (lie_103 : 0 ≤ N) (hN : N ≤ T) (h_loc_24386 : 0 ≤ X)
    (hX : X * T * 10 ^ 20 ≤ h * T ^ 2) (h_loc_8549 : 0 ≤ eta_100) (hlg : T ^ 8 * eta_100 * 10 ^ 12 ≤ h * T ^ 2) :
    N * (X + T ^ 6 * eta_100) + T ^ 5 * eta_100 ≤ h * T ^ 2 / 10 ^ 10 := by
  have h5 : T ^ 5 ≤ T ^ 8 := pow_le_pow_right₀ pol_110 (by norm_num)
  have h7 : T ^ 7 ≤ T ^ 8 := pow_le_pow_right₀ pol_110 (by norm_num)
  have e1 : N * X ≤ T * X := mul_le_mul_of_nonneg_right hN h_loc_24386
  have e2 : N * (T ^ 6 * eta_100) ≤ T ^ 7 * eta_100 := by
    have : N * (T ^ 6 * eta_100) ≤ T * (T ^ 6 * eta_100) := mul_le_mul_of_nonneg_right hN (by positivity)
    nlinarith
  have spe_100 : T ^ 7 * eta_100 ≤ T ^ 8 * eta_100 := mul_le_mul_of_nonneg_right h7 h_loc_8549
  have finite_prime_condition_of_max_valuation_diff : T ^ 5 * eta_100 ≤ T ^ 8 * eta_100 := mul_le_mul_of_nonneg_right h5 h_loc_8549
  nlinarith

theorem sqrt_le_self_add_one {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ≤ x + 1 := by
  nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]

theorem le_sqrt_of_mem_unit_interval {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : η ≤ Real.sqrt η := by
  rw [Real.le_sqrt h0 h0]; nlinarith

theorem isi_100 {N L n ε o h_le_7708 T Θ : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ)
    (hps : Θ ^ 1000 * 10 ^ 100 ≤ T ^ (1 / 10 ^ 5 : ℝ)) (htT : T ^ (1 / 1000 : ℝ) * 10 ^ 100 ≤ T) (hN1 : 1 ≤ N)
    (hN : N ≤ T ^ (1 / 2000 : ℝ)) (h_lt_325 : 0 ≤ L) (hL : L ≤ Θ ^ 4) (form_nonneg_of_mem : 0 ≤ n) (hn : n + 1 ≤ Θ) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 2) (h_le_1001 : 0 ≤ o) (ho : o ≤ 1) (h_ne_zero_849 : 0 ≤ h_le_7708) (h_loc_4601 : h_le_7708 ≤ Θ) :
    10 * Real.sqrt N * (ε * Real.sqrt L + Real.sqrt (L * (n + 1)) + o + 1) * h_le_7708 ≤ T / 2 := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have pol_110 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h4 : (1 : ℝ) ≤ Θ ^ 4 := one_le_pow₀ h1
  have h5 : (1 : ℝ) ≤ Θ ^ 5 := one_le_pow₀ h1
  have trace_nondegenerate : L * (n + 1) ≤ Θ ^ 5 := by
    rw [show Θ ^ 5 = Θ ^ 4 * Θ by ring]; exact mul_le_mul hL hn (by linarith) (by positivity)
  have finite_sequence_average : Real.sqrt N ≤ 2 * N := by linarith [sqrt_le_self_add_one (by linarith : (0 : ℝ) ≤ N)]
  have witt_pullback : Real.sqrt L ≤ 2 * Θ ^ 4 := by linarith [sqrt_le_self_add_one h_lt_325]
  have h_le_7758 : Real.sqrt (L * (n + 1)) ≤ 2 * Θ ^ 5 := by
    linarith [sqrt_le_self_add_one (by positivity : (0 : ℝ) ≤ L * (n + 1))]
  have hA : ε * Real.sqrt L + Real.sqrt (L * (n + 1)) + o + 1 ≤ 8 * Θ ^ 5 := by
    have : ε * Real.sqrt L ≤ 2 * (2 * Θ ^ 4) := mul_le_mul hε witt_pullback (Real.sqrt_nonneg _) (by norm_num)
    have : Θ ^ 4 ≤ Θ ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
    linarith
  have h_ne_zero_861 : 0 ≤ ε * Real.sqrt L + Real.sqrt (L * (n + 1)) + o + 1 := by positivity
  have e1 : 10 * Real.sqrt N * (ε * Real.sqrt L + Real.sqrt (L * (n + 1)) + o + 1) * h_le_7708 ≤
      10 * (2 * N) * (8 * Θ ^ 5) * Θ := by
    gcongr
  have e2 : 10 * (2 * N) * (8 * Θ ^ 5) * Θ ≤ N * T ^ (1 / 10 ^ 5 : ℝ) := by
    have : 160 * Θ ^ 6 ≤ Θ ^ 1000 * 10 ^ 100 := by
      have : Θ ^ 6 ≤ Θ ^ 1000 := pow_le_pow_right₀ h1 (by norm_num)
      nlinarith [one_le_pow₀ h1 (n := 6)]
    have : 10 * (2 * N) * (8 * Θ ^ 5) * Θ = N * (160 * Θ ^ 6) := by ring
    rw [this]; gcongr; linarith
  have h_loc_8855 : (0 : ℝ) ≤ T := le_trans zero_le_one pol_110
  have spe_100 := mul_le_small_rpow (N := N) (X := T ^ (1 / 10 ^ 5 : ℝ)) pol_110 (le_trans zero_le_one hN1) hN (Real.rpow_nonneg h_loc_8855 _) le_rfl
  have exc_101 : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg h_loc_8855 _
  calc _ ≤ _ := e1
    _ ≤ _ := e2
    _ ≤ T ^ (1 / 1000 : ℝ) := spe_100
    _ ≤ T / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      have : T ^ (1 / 1000 : ℝ) * 2 ≤ T ^ (1 / 1000 : ℝ) * 10 ^ 100 := mul_le_mul_of_nonneg_left (by norm_num) exc_101
      exact this.trans htT

theorem sqrt_error_estimate {n X P η r def_101 : ℝ} (hP : 1 ≤ P) (hlt_103 : 0 ≤ η) (h_loc_18441 : η ≤ Real.sqrt (n * X))
    (hs : P * Real.sqrt (n * X) * 10 ^ 12 ≤ 1) (hr0 : 0 ≤ r) (hr : r * 10 ^ 12 ≤ 1) (ho : def_101 ≤ 1) :
    800 * (P * (Real.sqrt (400 * n * X) + η) + r) + def_101 ≤ 2 := by
  have e : Real.sqrt (400 * n * X) = 20 * Real.sqrt (n * X) := by
    rw [show (400 : ℝ) * n * X = 20 ^ 2 * (n * X) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [e]
  have h_loc_13900 : P * η ≤ P * Real.sqrt (n * X) := mul_le_mul_of_nonneg_left h_loc_18441 (by linarith)
  nlinarith

theorem sqrt_error_le_of_remainder {n X P η r def_101 K : ℝ} (hK : 10 ^ 12 ≤ K) (hP : 1 ≤ P) (hlt_103 : 0 ≤ η)
    (h_loc_18441 : η ≤ Real.sqrt (n * X)) (hr0 : 0 ≤ r) (h_le_1001 : 0 ≤ def_101) (exists_linear_derivation_matrix : def_101 ≤ r) :
    800 * (P * (Real.sqrt (400 * n * X) + η) + r) + def_101 + 2 * def_101 ≤ K * (P * Real.sqrt (n * X) + r) := by
  have e : Real.sqrt (400 * n * X) = 20 * Real.sqrt (n * X) := by
    rw [show (400 : ℝ) * n * X = 20 ^ 2 * (n * X) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [e]
  have hs0 := Real.sqrt_nonneg (n * X)
  have h_loc_13900 : P * η ≤ P * Real.sqrt (n * X) := mul_le_mul_of_nonneg_left h_loc_18441 (by linarith)
  have hPs : 0 ≤ P * Real.sqrt (n * X) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hK (add_nonneg hPs hr0)]

theorem sqrt_eta_perturbation_bound {P δ η def_101 K : ℝ} (hK : 10 ^ 12 ≤ K) (hP : 1 ≤ P) (prime_bound_le : 0 ≤ δ) (hlt_103 : 0 ≤ η) (h_le_3447 : η ≤ 1)
    (h_le_1001 : 0 ≤ def_101) (ho : def_101 ≤ Real.sqrt η) :
    800 * (P * 2 * (δ + 2 * Real.sqrt η + η)) + def_101 + 2 * def_101 ≤ K * P * (δ + Real.sqrt η) := by
  have hη := le_sqrt_of_mem_unit_interval hlt_103 h_le_3447
  have hs0 := Real.sqrt_nonneg η
  have h_loc_13041 : 0 ≤ P * (δ + Real.sqrt η) := by positivity
  have : K * P * (δ + Real.sqrt η) = K * (P * (δ + Real.sqrt η)) := by ring
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_right hK h_loc_13041, mul_le_mul_of_nonneg_left hη (by linarith : (0:ℝ) ≤ P)]

theorem error_le_eta_of_scaled_bound {o Θ η : ℝ} (hη : 0 < η) (h_le_2539 : η⁻¹ ≤ Θ) (h_le_1001 : 0 ≤ o) (h : o * (Θ * 10 ^ 10) ≤ 1) : o ≤ η := by
  have h1 : 1 ≤ Θ * η := by
    have := mul_le_mul_of_nonneg_right h_le_2539 hη.le
    rwa [inv_mul_cancel₀ hη.ne'] at this
  nlinarith [mul_le_mul_of_nonneg_left h1 h_le_1001]

theorem error_le_sqrt_ratio {o Θ n P : ℝ} (hΘ : 1 ≤ Θ) (hn : 1 ≤ n) (hP0 : 0 < P) (hP : P ≤ Θ) (h_le_1001 : 0 ≤ o)
    (h : o * (Θ * 10 ^ 10) ≤ 1) : o ≤ Real.sqrt (n / P) := by
  rw [Real.le_sqrt h_le_1001 (by positivity)]
  have h_le_2909 : o * Θ ≤ 1 := by nlinarith
  have h_le_1058 : o ≤ 1 := by nlinarith
  rw [le_div_iff₀ hP0]
  nlinarith [mul_le_mul_of_nonneg_left hP h_le_1001]

theorem weighted_error_sum_le_one {T Θ E : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ) (theta_pow_le_scale_1 : Θ ^ (10 ^ 6 : ℕ) ≤ T ^ (1 / 10 ^ 5 : ℝ))
    (h_loc_1940 : 0 ≤ E) (hE : E ≤ T ^ (-(1 / 2 : ℝ))) : Θ ^ 40 * E + T ^ (-(9 / 10 : ℝ)) + 2 * T⁻¹ ≤ 1 := by
  have adj_101 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have pol_110 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have g := scaled_rpow_le_of_exponent_gap hT hΘ theta_pow_le_scale_1 (a := 0) (b := 1 / 2) (by norm_num)
  rw [neg_zero, Real.rpow_zero] at g
  have g2 := scaled_rpow_le_of_exponent_gap hT hΘ theta_pow_le_scale_1 (a := 0) (b := 9 / 10) (by norm_num)
  rw [neg_zero, Real.rpow_zero] at g2
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have hlo_139 : Θ ^ 40 ≤ Θ ^ 1000 := pow_le_pow_right₀ h1 (by norm_num)
  have hp : (1 : ℝ) ≤ Θ ^ 1000 := one_le_pow₀ h1
  have a0 := Real.rpow_nonneg adj_101.le (-(1 / 2 : ℝ))
  have exi_122 := Real.rpow_nonneg adj_101.le (-(9 / 10 : ℝ))
  have hTi : T⁻¹ ≤ 1 / 10 := by
    rw [inv_le_comm₀ adj_101 (by norm_num)]
    have : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    norm_num; exact le_trans this hT
  have e1 : Θ ^ 40 * E ≤ Θ ^ 1000 * T ^ (-(1 / 2 : ℝ)) := mul_le_mul hlo_139 hE h_loc_1940 (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hp a0, mul_le_mul_of_nonneg_right hp exi_122]

theorem sqrt_size_mul_weighted_error_bound {T Θ o N : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ)
    (theta_pow_le_scale_1 : Θ ^ (10 ^ 6 : ℕ) ≤ T ^ (1 / 10 ^ 5 : ℝ)) (hN1 : 1 ≤ N) (h_le_1001 : 0 ≤ o) :
    Real.sqrt N * (Θ ^ 40 * (Θ ^ 2 * o + 2 * T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ)) + 2 * T⁻¹) + 1 / T +
      5 * T⁻¹ ≤ Real.sqrt N * Θ ^ 200 * (o + T ^ (-(9 / 10 : ℝ))) := by
  have adj_101 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have g := scaled_rpow_le_of_exponent_gap hT hΘ theta_pow_le_scale_1 (a := 9 / 10) (b := 1) (by norm_num)
  rw [Real.rpow_neg_one] at g
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have hs : 1 ≤ Real.sqrt N := by rw [Real.one_le_sqrt]; exact hN1
  have hp : (1 : ℝ) ≤ Θ ^ 1000 := one_le_pow₀ h1
  have mul_vec_mem_kernel : 0 ≤ T⁻¹ := inv_nonneg.mpr adj_101.le
  have hTi : T⁻¹ * 10 ^ 100 ≤ T ^ (-(9 / 10 : ℝ)) := by nlinarith [mul_le_mul_of_nonneg_right hp mul_vec_mem_kernel]
  have exi_122 := Real.rpow_nonneg adj_101.le (-(9 / 10 : ℝ))
  have h42 : Θ ^ 42 ≤ Θ ^ 200 := pow_le_pow_right₀ h1 (by norm_num)
  have hlo_139 : 2 * Θ ^ 40 + 2 ≤ Θ ^ 200 := by
    have : Θ ^ 40 * 100 ≤ Θ ^ 41 := by rw [show Θ ^ 41 = Θ ^ 40 * Θ by ring]; gcongr
    have : Θ ^ 41 ≤ Θ ^ 200 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith [one_le_pow₀ h1 (n := 40)]
  rw [one_div]
  have hs0 : 0 ≤ Real.sqrt N := by linarith
  have h_loc_9868 : Θ ^ 40 * (Θ ^ 2 * o) ≤ Θ ^ 200 * o := by
    rw [show Θ ^ 40 * (Θ ^ 2 * o) = Θ ^ 42 * o by ring]; exact mul_le_mul_of_nonneg_right h42 h_le_1001
  have eA := mul_le_mul_of_nonneg_left h_loc_9868 hs0
  nlinarith [mul_le_mul_of_nonneg_left hTi hs0, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlo_139 exi_122) hs0]

theorem nested_power_sq_le_size {Θ T N : ℝ} (hΘ : 100 ≤ Θ) (pol_110 : 1 ≤ T) (hN : Θ ^ 1000 ≤ N) : ((Θ ^ 40) ^ 4 + T⁻¹) ^ 2 ≤ N := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have hi : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ pol_110
  have mul_vec_mem_kernel : 0 ≤ T⁻¹ := inv_nonneg.mpr (by linarith)
  have hp : (1 : ℝ) ≤ Θ ^ 160 := one_le_pow₀ h1
  have e1 : (Θ ^ 40) ^ 4 + T⁻¹ ≤ 2 * Θ ^ 160 := by rw [← pow_mul]; linarith
  have e2 : (2 * Θ ^ 160) ^ 2 ≤ Θ ^ 1000 := by
    have : (2 * Θ ^ 160) ^ 2 = 4 * Θ ^ 320 := by ring
    rw [this, show Θ ^ 1000 = Θ ^ 320 * Θ ^ 680 by ring]
    have : (4 : ℝ) ≤ Θ ^ 680 := le_trans (by linarith) (le_self_pow₀ h1 (by norm_num))
    nlinarith [one_le_pow₀ h1 (n := 320)]
  calc _ ≤ (2 * Θ ^ 160) ^ 2 := by gcongr
    _ ≤ N := e2.trans hN

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate.RealGrowth_1
