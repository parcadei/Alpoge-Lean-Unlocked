module

public import P.ValCombineDigits_M82504

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.LogarithmicResidueSums

open com_125

set_option maxHeartbeats 800000 in
theorem large_parameter_ratio_bound {T Θ θ I R P S ν C : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ) (theta_pow_le_scale_1 : Θ ^ 3000 ≤ T)
    (h_ne_zero_1249 : 0 ≤ θ) (hθ : θ ≤ 5 * Θ) (hI0 : 0 ≤ I) (hI : I ≤ 2 * Θ ^ 2) (hlo_118 : 0 ≤ R)
    (hP : 4 * R * T ^ 20 ≤ P) (hP0 : 0 < P) (hS0 : 0 ≤ S) (hS : S ≤ I * T ^ (1 / 1000 : ℝ))
    (h_loc_5653 : 0 ≤ ν) (hν : ν * Real.log 2 ≤ T ^ (1 / 1000 : ℝ) / 2) (analytic_geometry : 0 ≤ C) (hC : C ≤ Θ) :
    I ≤ T ^ (1 / 1000 : ℝ) ∧ 0 ≤ I * R / P ∧ I * R / P ≤ 1 ∧
      θ * (T ^ (-((1 / 3 : ℝ) ^ 1)) * Real.sqrt I) + θ * 8 * int_to_lex_product (I * R / P) S +
          2 * (θ * Real.sqrt (I * (C * ν / T))) ≤ Θ ^ 10 * T ^ (-(1 / 81 : ℝ)) := by
  have h_loc_8943 : (16 : ℝ) ≤ T := by
    refine le_trans ?_ hT
    calc (16 : ℝ) ≤ 10 ^ 2 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  clear hT
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have adj_101 : 0 < T := by linarith
  have h_le_5806 : 1 ≤ Θ := by linarith
  have h_le_3767 : 0 ≤ Θ := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = T ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = I * R / P := ⟨_, rfl⟩
  rw [← hu] at hS hν ⊢
  rw [← hτ]
  have hu0 : 0 ≤ u := hu ▸ Real.rpow_nonneg adj_101.le _
  have h_ne_zero_368 : 0 ≤ Q := hQ ▸ Real.rpow_nonneg adj_101.le _
  have h_loc_4982 : u ^ 1000 = T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le,
      show (1 / 1000 : ℝ) * ((1000 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have h_le_8379 : Q ^ 4 = T := by
    rw [hQ, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le,
      show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have h_le_3344 : 2 ≤ Q := by
    have h_lt_382 : (2 : ℝ) ^ 4 ≤ Q ^ 4 := by
      rw [h_le_8379]; linarith
    exact (pow_le_pow_iff_left₀ (by norm_num) h_ne_zero_368 (by norm_num)).1 h_lt_382
  have h_loc_3705 : 1 ≤ Q := by linarith
  have h_lt_421 : 0 < Q := by linarith
  have h_le_5124 : Θ ^ 3 ≤ u := by
    refine (pow_le_pow_iff_left₀ (pow_nonneg h_le_3767 3) hu0 (n := 1000) (by norm_num)).1 ?_
    calc (Θ ^ 3) ^ 1000 = Θ ^ 3000 := by ring
      _ ≤ T := theta_pow_le_scale_1
      _ = u ^ 1000 := h_loc_4982.symm
  have h_loc_14360 : u ≤ Q := by
    refine (pow_le_pow_iff_left₀ hu0 h_ne_zero_368 (n := 1000) (by norm_num)).1 ?_
    rw [h_loc_4982, ← h_le_8379]
    exact pow_le_pow_right₀ h_loc_3705 (by norm_num)
  have hu3 : u ^ 3 ≤ Q ^ 2 := by
    refine (pow_le_pow_iff_left₀ (pow_nonneg hu0 3) (pow_nonneg h_ne_zero_368 2) (n := 1000) (by norm_num)).1 ?_
    calc (u ^ 3) ^ 1000 = (u ^ 1000) ^ 3 := by ring
      _ = Q ^ 12 := by rw [h_loc_4982, ← h_le_8379]; ring
      _ ≤ Q ^ 2000 := pow_le_pow_right₀ h_loc_3705 (by norm_num)
      _ = (Q ^ 2) ^ 1000 := by ring
  have h_le_2267 : I ≤ Θ ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg Θ) (show (0 : ℝ) ≤ Θ - 2 by linarith)]
  have h_loc_15040 : I ≤ u := h_le_2267.trans h_le_5124
  have hIQ : I ≤ Q := h_loc_15040.trans h_loc_14360
  have h_le_4907 : 0 ≤ τ := hτ ▸ div_nonneg (mul_nonneg hI0 hlo_118) hP0.le
  have h_loc_12494 : τ * (4 * T ^ 20) ≤ I := by
    rw [hτ, div_mul_eq_mul_div, div_le_iff₀ hP0]
    nlinarith [mul_le_mul_of_nonneg_left hP hI0]
  have hW : 4 * (τ * Q ^ 79) ≤ 1 := by
    have h1 : Q * (4 * (τ * Q ^ 79)) ≤ Q * 1 := by
      have e : τ * (4 * T ^ 20) = Q * (4 * (τ * Q ^ 79)) := by rw [← h_le_8379]; ring
      linarith
    exact le_of_mul_le_mul_left h1 h_lt_421
  have h_ne_zero_699 : 0 ≤ τ * Q ^ 79 := mul_nonneg h_le_4907 (pow_nonneg h_ne_zero_368 79)
  have tau_le : τ ≤ τ * Q ^ 79 := le_mul_of_one_le_right h_le_4907 (one_le_pow₀ h_loc_3705)
  have analytic_differentiability_3 : S ≤ Q ^ 2 := by
    have : I * u ≤ Q * Q := mul_le_mul hIQ h_loc_14360 hu0 h_ne_zero_368
    nlinarith
  have h_mem_1138 : τ * S * Q ^ 4 ≤ 1 := by
    have h1 : τ * S * Q ^ 4 ≤ τ * Q ^ 2 * Q ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left analytic_differentiability_3 h_le_4907) (pow_nonneg h_ne_zero_368 4)
    have h2 : τ * Q ^ 2 * Q ^ 4 ≤ τ * Q ^ 79 := by
      rw [mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_loc_3705 (by norm_num)) h_le_4907
    linarith
  have ha0 : 0 ≤ τ ^ ((3 : ℝ) / 4) := Real.rpow_nonneg h_le_4907 _
  have ha4 : (τ ^ ((3 : ℝ) / 4)) ^ 4 = τ ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_4907,
      show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h_loc_11852 : τ ^ ((3 : ℝ) / 4) * Q ^ 4 ≤ 1 := by
    have h : (τ ^ ((3 : ℝ) / 4) * Q ^ 4) ^ 4 ≤ 1 ^ 4 := by
      calc (τ ^ ((3 : ℝ) / 4) * Q ^ 4) ^ 4 = τ ^ 3 * Q ^ 16 := by rw [mul_pow, ha4]; ring
        _ ≤ τ ^ 3 * Q ^ 237 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_loc_3705 (by norm_num)) (pow_nonneg h_le_4907 3)
        _ = (τ * Q ^ 79) ^ 3 := by ring
        _ ≤ 1 := pow_le_one₀ h_ne_zero_699 (by linarith)
        _ = 1 ^ 4 := by norm_num
    exact (pow_le_pow_iff_left₀ (mul_nonneg ha0 (pow_nonneg h_ne_zero_368 4)) zero_le_one (by norm_num)).1 h
  have hk : int_to_lex_product τ S ≤ 1 / Q := by
    have hx : (3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 2 ≤ 1 := by
      have h4 : (3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 4 ≤ 4 := by
        have e : (3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 4
            = 3 * (τ ^ ((3 : ℝ) / 4) * Q ^ 4) + τ * S * Q ^ 4 := by ring
        linarith
      have h_loc_13201 : 4 ≤ Q ^ 2 := by nlinarith
      have h5 : Q ^ 2 * ((3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 2) ≤ Q ^ 2 * 1 := by
        have e : Q ^ 2 * ((3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 2)
            = (3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 4 := by ring
        linarith
      exact le_of_mul_le_mul_left h5 (by positivity)
    unfold int_to_lex_product
    calc Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ Real.sqrt ((1 / Q) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
          exact hx
      _ = 1 / Q := Real.sqrt_sq (by positivity)
  have exh_100 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h_le_7789 : ν ≤ u := by nlinarith [mul_le_mul_of_nonneg_left exh_100.le h_loc_5653]
  have h_loc_20016 : C ≤ u := by
    have : Θ ≤ Θ ^ 3 := le_self_pow₀ h_le_5806 (by norm_num)
    linarith
  have h3 : Real.sqrt (I * (C * ν / T)) ≤ 1 / Q := by
    have h_le_283 : I * C * ν ≤ Q ^ 2 := by
      have h1 : I * C * ν ≤ u * u * u :=
        mul_le_mul (mul_le_mul h_loc_15040 h_loc_20016 analytic_geometry hu0) h_le_7789 h_loc_5653 (mul_nonneg hu0 hu0)
      have e : u * u * u = u ^ 3 := by ring
      linarith
    have hx : I * (C * ν / T) ≤ (1 / Q) ^ 2 := by
      rw [div_pow, one_pow, ← h_le_8379, show I * (C * ν / Q ^ 4) = (I * C * ν) / Q ^ 4 by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      calc I * C * ν * Q ^ 2 ≤ Q ^ 2 * Q ^ 2 := mul_le_mul_of_nonneg_right h_le_283 (sq_nonneg Q)
        _ = 1 * Q ^ 4 := by ring
    calc Real.sqrt (I * (C * ν / T)) ≤ Real.sqrt ((1 / Q) ^ 2) := Real.sqrt_le_sqrt hx
      _ = 1 / Q := Real.sqrt_sq (by positivity)
  have h_mem_2399 : Real.sqrt I ≤ 2 * Θ := by
    calc Real.sqrt I ≤ Real.sqrt ((2 * Θ) ^ 2) := Real.sqrt_le_sqrt (by
          have e : (2 * Θ) ^ 2 = 4 * Θ ^ 2 := by ring
          have := sq_nonneg Θ
          linarith)
      _ = 2 * Θ := Real.sqrt_sq (by linarith)
  have h_loc_14689 : T ^ (-(1 / 4 : ℝ)) = 1 / Q := by rw [hQ, Real.rpow_neg adj_101.le, inv_eq_one_div]
  have h13 : T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ 1 / Q := by
    rw [← h_loc_14689]; exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_15025 : 1 / Q ≤ T ^ (-(1 / 81 : ℝ)) := by
    rw [← h_loc_14689]; exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have he0 : 0 ≤ 1 / Q := by positivity
  refine ⟨h_loc_15040, h_le_4907, by linarith, ?_⟩
  have evr_100 : θ * (T ^ (-((1 / 3 : ℝ) ^ 1)) * Real.sqrt I) ≤ (5 * Θ) * (1 / Q * (2 * Θ)) :=
    mul_le_mul hθ (mul_le_mul h13 h_mem_2399 (Real.sqrt_nonneg _) he0)
      (mul_nonneg (Real.rpow_nonneg adj_101.le _) (Real.sqrt_nonneg _)) (by linarith)
  have blm_100 : θ * 8 * int_to_lex_product τ S ≤ (5 * Θ) * 8 * (1 / Q) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hθ (by norm_num)) hk (Real.sqrt_nonneg _) (by linarith)
  have def_100 : 2 * (θ * Real.sqrt (I * (C * ν / T))) ≤ 2 * ((5 * Θ) * (1 / Q)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hθ h3 (Real.sqrt_nonneg _) (by linarith)) (by norm_num)
  have h_le_2297 : 10 * Θ ^ 2 + 50 * Θ ≤ Θ ^ 10 := by
    have h_le_1350 : Θ ≤ Θ ^ 2 := by
      calc Θ = Θ * 1 := (mul_one Θ).symm
        _ ≤ Θ * Θ := mul_le_mul_of_nonneg_left h_le_5806 h_le_3767
        _ = Θ ^ 2 := (sq Θ).symm
    have h_le_3823 : (60 : ℝ) ≤ Θ ^ 8 := le_trans (by linarith) (le_self_pow₀ h_le_5806 (by norm_num))
    have h1 : 60 * Θ ^ 2 ≤ Θ ^ 8 * Θ ^ 2 := mul_le_mul_of_nonneg_right h_le_3823 (sq_nonneg Θ)
    have e : Θ ^ 10 = Θ ^ 8 * Θ ^ 2 := by ring
    linarith only [h1, e, h_le_1350]
  have hfin : (10 * Θ ^ 2 + 50 * Θ) * (1 / Q) ≤ Θ ^ 10 * (1 / Q) := mul_le_mul_of_nonneg_right h_le_2297 he0
  have hlast : Θ ^ 10 * (1 / Q) ≤ Θ ^ 10 * T ^ (-(1 / 81 : ℝ)) :=
    mul_le_mul_of_nonneg_left h_loc_15025 (pow_nonneg h_le_3767 10)
  linarith only [evr_100, blm_100, def_100, hfin, hlast]

end ExtendedRiemannHypothesis_1.Filter.LogarithmicResidueSums
