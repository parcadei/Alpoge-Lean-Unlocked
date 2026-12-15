module

public import P.NumberFieldApproximationData_M04769

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate.FiniteLogarithmicBounds

theorem log_scale_le_multiple_log_two {n cS cg : ℕ} {h T : ℝ} (hT : 1 ≤ T) (hh : 1 ≤ h) (hc : cg + 1 ≤ cS)
    (uniform_point_valuation_bound : (cS : ℝ) * Real.log (h * T) ≤ n) (hn : 2 ≤ n) :
    ((n : ℝ) + 1) * Real.log 5 + (cg : ℝ) * Real.log T ≤ (((6 * n : ℕ) : ℝ) - 1) * Real.log 2 := by
  have exc_100 := Real.log_two_gt_d9
  have h_loc_16838 : Real.log (5 / 4 : ℝ) ≤ 5 / 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have : Real.log ((2 : ℝ) ^ 2) = ((2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow _ _
    norm_num at this
    linarith
  have h5 : Real.log 5 = Real.log (5 / 4) + 2 * Real.log 2 := by
    rw [← h4, ← Real.log_mul (by norm_num : (5 / 4 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0)]
    norm_num
  have h_ne_zero_849 : 0 ≤ Real.log T := Real.log_nonneg hT
  have h_loc_4601 : Real.log T ≤ Real.log (h * T) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hcg : (cg : ℝ) ≤ cS := by exact_mod_cast (Nat.le_succ cg).trans hc
  have hA : (cg : ℝ) * Real.log T ≤ n :=
    (mul_le_mul hcg h_loc_4601 h_ne_zero_849 (Nat.cast_nonneg _)).trans uniform_point_valuation_bound
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have scaled_corrections_mem_valuation_subring := mul_le_mul_of_nonneg_left h_loc_16838 (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)
  have BinaryPolynomial_1 := mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * (n : ℝ) - 3) (by linarith : (0 : ℝ) ≤ Real.log 2 - 0.6931471803)
  push_cast
  rw [h5]
  nlinarith

private theorem rpow_le_of_exponent_bound_1 {Θ T : ℝ} {cS : ℕ} (hΘ : 1 ≤ Θ) (hc : 3000000 ≤ cS) (hT : Θ ^ cS ≤ T) {r : ℝ}
    (hr : 0 ≤ r) : Θ ^ ((3000000 : ℝ) * r) ≤ T ^ r := by
  have h_le_3767 : (0 : ℝ) ≤ Θ := by linarith
  calc Θ ^ ((3000000 : ℝ) * r) = (Θ ^ (3000000 : ℝ)) ^ r := Real.rpow_mul h_le_3767 _ _
    _ = (Θ ^ (3000000 : ℕ)) ^ r := by rw [← Real.rpow_natCast]; norm_num
    _ ≤ (Θ ^ cS) ^ r := Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ hΘ hc) hr
    _ ≤ T ^ r := Real.rpow_le_rpow (by positivity) hT hr

private theorem theta_pow_le_rpow {Θ T : ℝ} {cS : ℕ} (hΘ : 1 ≤ Θ) (hc : 3000000 ≤ cS) (hT : Θ ^ cS ≤ T) {r : ℝ}
    (hr : 0 ≤ r) (a : ℕ) (ha : (a : ℝ) = 3000000 * r) : Θ ^ a ≤ T ^ r := by
  have h := rpow_le_of_exponent_bound_1 hΘ hc hT hr
  rwa [← ha, Real.rpow_natCast] at h

private theorem mul_pow_le_of_mul_le {Θ c : ℝ} (hΘ : 1 ≤ Θ) (hc : c ≤ Θ) {a b : ℕ} (hab : a < b) : c * Θ ^ a ≤ Θ ^ b := by
  have e : Θ ^ b = Θ ^ (b - a) * Θ ^ a := by rw [← pow_add, Nat.sub_add_cancel hab.le]
  rw [e]
  have h1 : Θ ≤ Θ ^ (b - a) := le_self_pow₀ hΘ (by omega)
  exact mul_le_mul_of_nonneg_right (hc.trans h1) (pow_nonneg (by linarith) _)

theorem sqrt_ceil_error_bound {Θ T : ℝ} {cS : ℕ} (hΘ : 100 ≤ Θ) (hc : 3000000 ≤ cS) (hT : Θ ^ cS ≤ T) :
    (⌈Θ ^ 1000⌉₊ : ℝ) ≤ T ^ (1 / 2000 : ℝ) ∧
      Real.sqrt (⌈Θ ^ 1000⌉₊ : ℝ) * Θ ^ 200 * (T ^ (-(4 / 5 : ℝ)) + T ^ (-(9 / 10 : ℝ))) ≤ T ^ (-(3 / 4 : ℝ)) ∧
      T ^ (1 / 1000 : ℝ) / 3 ≤ 2 / 5 * T ^ (1 / 1000 : ℝ) - Θ ^ 500 := by
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_3767 : (0 : ℝ) ≤ Θ := by linarith
  have pol_110 : (1 : ℝ) ≤ T := (one_le_pow₀ h_le_5806).trans hT
  have adj_101 : (0 : ℝ) < T := by linarith
  have hP1 : (1 : ℝ) ≤ Θ ^ 1000 := one_le_pow₀ h_le_5806
  have hN : (⌈Θ ^ 1000⌉₊ : ℝ) ≤ 2 * Θ ^ 1000 := by
    have := Nat.ceil_lt_add_one (pow_nonneg h_le_3767 1000)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Θ ^ 1500 ≤ T ^ (1 / 2000 : ℝ) := theta_pow_le_rpow h_le_5806 hc hT (by norm_num) 1500 (by norm_num)
    have h2 : 2 * Θ ^ 1000 ≤ Θ ^ 1500 := mul_pow_le_of_mul_le h_le_5806 (by linarith) (by norm_num)
    linarith
  · have hs : Real.sqrt (⌈Θ ^ 1000⌉₊ : ℝ) ≤ 2 * Θ ^ 500 := by
      have e : (2 * Θ ^ 500) ^ 2 = 4 * Θ ^ 1000 := by ring
      calc Real.sqrt (⌈Θ ^ 1000⌉₊ : ℝ) ≤ Real.sqrt ((2 * Θ ^ 500) ^ 2) :=
            Real.sqrt_le_sqrt (by rw [e]; linarith)
        _ = 2 * Θ ^ 500 := Real.sqrt_sq (mul_nonneg (by norm_num) (pow_nonneg h_le_3767 _))
    have h_loc_102 : T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(4 / 5 : ℝ)) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    have h_le_2079 : 0 ≤ T ^ (-(4 / 5 : ℝ)) := Real.rpow_nonneg adj_101.le _
    have h_le_5132 : 0 ≤ T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg adj_101.le _
    have neg_three_quarters_lt_im : T ^ (-(3 / 4 : ℝ)) = T ^ (1 / 20 : ℝ) * T ^ (-(4 / 5 : ℝ)) := by
      rw [← Real.rpow_add adj_101]
      norm_num
    have h_le_6587 : 4 * Θ ^ 700 ≤ T ^ (1 / 20 : ℝ) :=
      (mul_pow_le_of_mul_le h_le_5806 (by linarith) (by norm_num : 700 < 150000)).trans
        (theta_pow_le_rpow h_le_5806 hc hT (by norm_num) 150000 (by norm_num))
    have h_le_1350 : 0 ≤ Θ ^ 200 := pow_nonneg h_le_3767 _
    calc Real.sqrt (⌈Θ ^ 1000⌉₊ : ℝ) * Θ ^ 200 * (T ^ (-(4 / 5 : ℝ)) + T ^ (-(9 / 10 : ℝ)))
        ≤ (2 * Θ ^ 500) * Θ ^ 200 * (2 * T ^ (-(4 / 5 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hs h_le_1350) (by linarith) (add_nonneg h_le_2079 h_le_5132)
            (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg h_le_3767 _)) h_le_1350)
      _ = (4 * Θ ^ 700) * T ^ (-(4 / 5 : ℝ)) := by ring
      _ ≤ T ^ (1 / 20 : ℝ) * T ^ (-(4 / 5 : ℝ)) := mul_le_mul_of_nonneg_right h_le_6587 h_le_2079
      _ = T ^ (-(3 / 4 : ℝ)) := neg_three_quarters_lt_im.symm
  · have h1 : 15 * Θ ^ 500 ≤ T ^ (1 / 1000 : ℝ) :=
      (mul_pow_le_of_mul_le h_le_5806 (by linarith) (by norm_num : 500 < 3000)).trans
        (theta_pow_le_rpow h_le_5806 hc hT (by norm_num) 3000 (by norm_num))
    linarith

theorem analytic_slice_on_ball_1 {x parity_subring h T : ℝ} {n P h₀ : ℕ} (hx : 3 ≤ x) (hn : (n : ℝ) ≤ x) (hn1 : 1 ≤ n)
    (h2 : (2 : ℝ) ^ h₀ ≤ 2 * (n : ℝ) ^ P) (h_loc_16353 : 1 ≤ Real.log (h * T)) (hKs : 1000 * ((P : ℝ) + 2) ≤ parity_subring)
    (hS : parity_subring * Real.log x ^ 2 * Real.log (h * T) ^ 2 ≤ n) :
    100 * ((h₀ : ℝ) + 1) * Real.log (h * T) ≤ n := by
  have exc_100 := Real.log_two_gt_d9
  have form_nonneg_of_mem : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have h_le_2154 : 1 ≤ Real.log x := by
    have he := Real.exp_one_lt_d9
    have : Real.log (Real.exp 1) ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) (by linarith)
    rwa [Real.log_exp] at this
  have hln : Real.log n ≤ Real.log x := Real.log_le_log form_nonneg_of_mem hn
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have exh_100 : (h₀ : ℝ) * Real.log 2 ≤ Real.log 2 + P * Real.log n := by
    have := Real.log_le_log (by positivity) h2
    rwa [Real.log_pow, Real.log_mul (by norm_num) (pow_pos form_nonneg_of_mem P).ne', Real.log_pow] at this
  have hA : (h₀ : ℝ) ≤ 1 + 2 * P * Real.log x := by
    by_contra hc
    push_neg at hc
    have m1 := mul_lt_mul_of_pos_right hc (by linarith : (0 : ℝ) < Real.log 2)
    have dot_product_singleton_words := mul_le_mul_of_nonneg_left hln hP0
    have ad_cube_apply_eq_ad_apply := mul_nonneg (mul_nonneg hP0 (by linarith : (0 : ℝ) ≤ Real.log x))
      (by linarith : (0 : ℝ) ≤ 2 * Real.log 2 - 1)
    nlinarith
  have h_lt_325 : (0 : ℝ) ≤ Real.log (h * T) := by linarith
  have hB : (h₀ : ℝ) + 1 ≤ 2 * ((P : ℝ) + 2) * Real.log x := by nlinarith
  have hu : 1 ≤ Real.log x * Real.log (h * T) := one_le_mul_of_one_le_of_one_le h_le_2154 h_loc_16353
  have h_loc_1898 : 200 * ((P : ℝ) + 2) ≤ parity_subring := by linarith
  calc 100 * ((h₀ : ℝ) + 1) * Real.log (h * T)
      ≤ 100 * (2 * ((P : ℝ) + 2) * Real.log x) * Real.log (h * T) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) h_lt_325
    _ = (200 * ((P : ℝ) + 2)) * (Real.log x * Real.log (h * T)) := by ring
    _ ≤ parity_subring * (Real.log x * Real.log (h * T)) ^ 2 :=
        mul_le_mul h_loc_1898 (by nlinarith) (by linarith) (by linarith)
    _ = parity_subring * Real.log x ^ 2 * Real.log (h * T) ^ 2 := by ring
    _ ≤ n := hS

theorem scaled_log_sq_le_nat_sq {x C parity_subring h T : ℝ} {n eq : ℕ} (hx : 3 ≤ x) (hn : (n : ℝ) ≤ x) (hn1 : 1 ≤ n) (hC : 0 ≤ C)
    (heq : (eq : ℝ) * Real.log 2 ≤ C * n * Real.log n) (hh : 1 ≤ h) (hT : 1 ≤ T) (hKs : 10 ^ 6 * C ≤ parity_subring)
    (hS : parity_subring * Real.log x ^ 2 * Real.log (h * T) ^ 2 ≤ n) :
    10 ^ 5 * (eq : ℝ) * Real.log T ^ 2 ≤ (n : ℝ) ^ 2 := by
  have exc_100 := Real.log_two_gt_d9
  have form_nonneg_of_mem : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have h_le_2154 : 1 ≤ Real.log x := by
    have he := Real.exp_one_lt_d9
    have : Real.log (Real.exp 1) ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) (by linarith)
    rwa [Real.log_exp] at this
  have hln : Real.log n ≤ Real.log x := Real.log_le_log form_nonneg_of_mem hn
  have h_loc_24718 : (0 : ℝ) ≤ eq := Nat.cast_nonneg _
  have hE : (eq : ℝ) ≤ 2 * C * n * Real.log x := by
    have m1 := mul_le_mul_of_nonneg_left hln (mul_nonneg hC form_nonneg_of_mem.le)
    have dot_product_singleton_words := mul_nonneg h_loc_24718 (by linarith : (0 : ℝ) ≤ 2 * Real.log 2 - 1)
    nlinarith
  have adj_101 : 0 ≤ Real.log T := Real.log_nonneg hT
  have h_mem_1944 : Real.log T ≤ Real.log (h * T) := Real.log_le_log (by linarith) (by nlinarith)
  have polynomial_relation_iff : Real.log T ^ 2 ≤ Real.log (h * T) ^ 2 := pow_le_pow_left₀ adj_101 h_mem_1944 2
  have val_151 : Real.log x ≤ Real.log x ^ 2 := by nlinarith
  have intermediate_field_matrix_2 : 0 ≤ 2 * 10 ^ 5 * C * Real.log (h * T) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hC) (sq_nonneg _)
  have hK : 2 * 10 ^ 5 * C * Real.log x * Real.log (h * T) ^ 2 ≤ n := by
    calc 2 * 10 ^ 5 * C * Real.log x * Real.log (h * T) ^ 2
        = (2 * 10 ^ 5 * C * Real.log (h * T) ^ 2) * Real.log x := by ring
      _ ≤ (2 * 10 ^ 5 * C * Real.log (h * T) ^ 2) * Real.log x ^ 2 := mul_le_mul_of_nonneg_left val_151 intermediate_field_matrix_2
      _ = (2 * 10 ^ 5 * C) * (Real.log x ^ 2 * Real.log (h * T) ^ 2) := by ring
      _ ≤ parity_subring * (Real.log x ^ 2 * Real.log (h * T) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = parity_subring * Real.log x ^ 2 * Real.log (h * T) ^ 2 := by ring
      _ ≤ n := hS
  calc 10 ^ 5 * (eq : ℝ) * Real.log T ^ 2
      ≤ 10 ^ 5 * (2 * C * n * Real.log x) * Real.log (h * T) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hE (by norm_num)) polynomial_relation_iff (sq_nonneg _)
          (mul_nonneg (by norm_num) (by linarith))
    _ = (n : ℝ) * (2 * 10 ^ 5 * C * Real.log x * Real.log (h * T) ^ 2) := by ring
    _ ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_left hK form_nonneg_of_mem.le
    _ = (n : ℝ) ^ 2 := by ring

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate.FiniteLogarithmicBounds
