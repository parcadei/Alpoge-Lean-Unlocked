module

public import P.AdjointInvariantProjector_M93831

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.ResidueIntegration_3.LogarithmicWeight.tuple_height_mono_and_coordinate_bound

set_option maxHeartbeats 800000 in
theorem projective_height_error_bound {C T S M β n z t L D W ε h_arg_13799 h_arg_3051 o R Rx : ℝ} (hC : 0 < C) (hCS : C ≤ S) (hz : 10 ^ 6 ≤ z)
    (h_mem_158 : z ≤ S) (hST : S ^ 40 ≤ T) (h_loc_22088 : T ^ 4 ≤ β) (hM1 : 1 ≤ M) (hn1 : 1 ≤ n) (hnz : n ≤ z)
    (exc_101 : 0 ≤ t) (ht : t ≤ 2 * n * β) (h_lt_325 : 0 ≤ L) (hL : L ≤ 2 * z) (hW : 0 ≤ W) (hε0 : 0 ≤ ε) (congruent_one_pow : ε ≤ 1)
    (h_le_1001 : 0 ≤ o) (ho : o ≤ (S ^ 10)⁻¹)
    (h_loc_24872 : h_arg_13799 ≤ 100 * M / Real.sqrt T + ε * Real.sqrt M * Real.sqrt (3 * z * M))
    (h_lt_528 : 0 ≤ h_arg_3051) (h_loc_13118 : h_arg_3051 ≤ Real.sqrt (M * (z + 1)) + ε * Real.sqrt M)
    (hR1 : 1 ≤ R) (h_loc_15028 : 0 ≤ Rx) (h_loc_19073 : 2 * (R + Rx + 4) ≤ 4 * T ^ 2) :
    D - (W - L * (2 * M * β / z ^ 2 + M * β / S ^ 2 + ε * Real.sqrt M * t * Real.sqrt (3 * z * M))) +
        t * L * (h_arg_13799 + h_arg_3051 ^ 2 / (2 * S ^ 10)) + C * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) +
        S ^ 10 * (2000 * (Real.sqrt (3 * z * M) + 1)) +
        2000 * (R + Rx + 4) * Real.log (32 * (R + Rx + 4) * T) ≤
      D - W + M * β * (20 * ε * n * z ^ 2 + 9 / z) := by
  have h_loc_8439 : 0 < z := by linarith
  have hz' : z ≠ 0 := h_loc_8439.ne'
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hS' : S ≠ 0 := hS0.ne'
  have h_le_5725 : 0 < S ^ 10 := pow_pos hS0 10
  have h_le_2247 : 1 ≤ S ^ 40 := one_le_pow₀ hS1
  have pol_110 : 1 ≤ T := le_trans h_le_2247 hST
  have adj_101 : 0 < T := by linarith
  have integral_base_eq : 1 ≤ T ^ 4 := one_le_pow₀ pol_110
  have h_ne_zero_1056 : 0 < β := by linarith
  have first_period_eq : 0 < M := by linarith
  have form_nonneg_of_mem : 0 < n := by linarith
  have hB0 : 0 < M * β := mul_pos first_period_eq h_ne_zero_1056
  have hu0 : 0 ≤ M * β / z := div_nonneg hB0.le h_loc_8439.le
  have h_loc_7038 : 0 ≤ ε * n * z ^ 2 * (M * β) := by
    have := mul_nonneg (mul_nonneg hε0 form_nonneg_of_mem.le) (sq_nonneg z)
    exact mul_nonneg this hB0.le
  have h_le_5791 : 0 ≤ t * L := mul_nonneg exc_101 h_lt_325
  have h4 : 0 ≤ 4 * n * β * z := by
    have := mul_nonneg (mul_nonneg form_nonneg_of_mem.le h_ne_zero_1056.le) h_loc_8439.le
    linarith
  have h_le_2284 : t * L ≤ 4 * n * β * z := by
    have := mul_le_mul ht hL h_lt_325 (by linarith)
    linarith
  have h_le_901 : z ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ h_loc_8439.le h_mem_158 2
  have h_le_3807 : Real.sqrt (3 * z) ≤ z := by
    calc Real.sqrt (3 * z) ≤ Real.sqrt (z ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = z := Real.sqrt_sq h_loc_8439.le
  have h_le_4324 : 0 ≤ Real.sqrt (3 * z) := Real.sqrt_nonneg _
  have h_mem_1607 : Real.sqrt M ≤ M := by
    calc Real.sqrt M ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = M := Real.sqrt_sq first_period_eq.le
  have hsplit : Real.sqrt (3 * z * M) = Real.sqrt (3 * z) * Real.sqrt M := by
    rw [Real.sqrt_mul (by linarith)]
  have hQ : Real.sqrt M * Real.sqrt (3 * z * M) = M * Real.sqrt (3 * z) := by
    rw [hsplit, mul_comm (Real.sqrt (3 * z)), ← mul_assoc, Real.mul_self_sqrt first_period_eq.le]
  have h_ne_zero_368 : 0 ≤ Real.sqrt (3 * z * M) := Real.sqrt_nonneg _
  have h_le_4768 : Real.sqrt (3 * z * M) ≤ z * M := by
    rw [hsplit]
    exact mul_le_mul h_le_3807 h_mem_1607 (Real.sqrt_nonneg _) h_loc_8439.le
  have H1 : L * (2 * M * β / z ^ 2) ≤ 4 * (M * β / z) := by
    calc L * (2 * M * β / z ^ 2) ≤ 2 * z * (2 * M * β / z ^ 2) :=
          mul_le_mul_of_nonneg_right hL (div_nonneg (by linarith) (sq_nonneg z))
      _ = 4 * (M * β / z) := by field_simp <;> ring
  have H2 : L * (M * β / S ^ 2) ≤ 2 * (M * β / z) := by
    calc L * (M * β / S ^ 2) ≤ 2 * z * (M * β / S ^ 2) :=
          mul_le_mul_of_nonneg_right hL (div_nonneg hB0.le (sq_nonneg S))
      _ = 2 * (M * β / z) * (z ^ 2 / S ^ 2) := by field_simp <;> ring
      _ ≤ 2 * (M * β / z) * 1 :=
          mul_le_mul_of_nonneg_left (div_le_one_of_le₀ h_le_901 (sq_nonneg S)) (by linarith)
      _ = 2 * (M * β / z) := mul_one _
  have binary_cubic_covariant : L * (ε * Real.sqrt M * t * Real.sqrt (3 * z * M)) ≤ 4 * ε * n * z ^ 2 * (M * β) := by
    have shifted_commutator_sandwich_eq_zero : ε * (M * Real.sqrt (3 * z)) ≤ ε * (M * z) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_le_3807 first_period_eq.le) hε0
    have mul_106 := mul_le_mul h_le_2284 shifted_commutator_sandwich_eq_zero (mul_nonneg hε0 (mul_nonneg first_period_eq.le h_le_4324)) h4
    have e : L * (ε * Real.sqrt M * t * Real.sqrt (3 * z * M)) = t * L * (ε * (Real.sqrt M * Real.sqrt (3 * z * M))) := by ring
    rw [e, hQ]
    linarith
  have valuation_absolute_value_bound_2 : t * L * h_arg_13799 ≤ t * L * (100 * M / Real.sqrt T) + t * L * (ε * Real.sqrt M * Real.sqrt (3 * z * M)) := by
    have := mul_le_mul_of_nonneg_left h_loc_24872 h_le_5791
    linarith
  have h_loc_23778 : S ^ 20 ≤ Real.sqrt T := by
    calc S ^ 20 = Real.sqrt ((S ^ 20) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt T := Real.sqrt_le_sqrt (by
          calc (S ^ 20) ^ 2 = S ^ 40 := by ring
            _ ≤ T := hST)
  have h_loc_4792 : z ^ 4 ≤ S ^ 20 := by
    have h1 : z ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ h_loc_8439.le h_mem_158 4
    have h2 : S ^ 4 ≤ S ^ 20 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have h_le_6845 : n * z ^ 2 ≤ z ^ 3 := by
    have := mul_le_mul_of_nonneg_right hnz (sq_nonneg z)
    linarith
  have h_le_4307 : 800 * z ^ 3 ≤ z ^ 4 := by
    have := mul_le_mul_of_nonneg_right (show (800 : ℝ) ≤ z by linarith) (pow_nonneg h_loc_8439.le 3)
    linarith
  have h_le_2031 : 0 < Real.sqrt T := Real.sqrt_pos.2 adj_101
  have h_le_7553 : t * L * (100 * M / Real.sqrt T) ≤ 1 / 2 * (M * β / z) := by
    calc t * L * (100 * M / Real.sqrt T) ≤ 4 * n * β * z * (100 * M / Real.sqrt T) :=
          mul_le_mul_of_nonneg_right h_le_2284 (div_nonneg (by linarith) h_le_2031.le)
      _ = M * β / z * (400 * n * z ^ 2 / Real.sqrt T) := by field_simp <;> ring
      _ ≤ M * β / z * (1 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hu0
          rw [div_le_iff₀ h_le_2031]
          linarith
      _ = 1 / 2 * (M * β / z) := by ring
  have hw : Real.sqrt (z + 1) ≤ z := by
    calc Real.sqrt (z + 1) ≤ Real.sqrt (z ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = z := Real.sqrt_sq h_loc_8439.le
  have hw0 : 0 ≤ Real.sqrt (z + 1) := Real.sqrt_nonneg _
  have exists_norm_reduction : Real.sqrt (z + 1) ^ 2 = z + 1 := Real.sq_sqrt (by linarith)
  have h_le_6454 : h_arg_3051 ≤ Real.sqrt M * (Real.sqrt (z + 1) + 1) := by
    rw [Real.sqrt_mul first_period_eq.le] at h_loc_13118
    have := mul_le_of_le_one_left (Real.sqrt_nonneg M) congruent_one_pow
    linarith
  have h_le_5311 : h_arg_3051 ^ 2 ≤ 4 * z * M := by
    have h1 := pow_le_pow_left₀ h_lt_528 h_le_6454 2
    rw [mul_pow, Real.sq_sqrt first_period_eq.le] at h1
    have h2 : (Real.sqrt (z + 1) + 1) ^ 2 ≤ 4 * z := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 first_period_eq.le
    linarith
  have h_le_3741 : 16 * n * z ^ 3 ≤ S ^ 9 := by
    have h1 := mul_le_mul_of_nonneg_right hnz (pow_nonneg h_loc_8439.le 3)
    have h2 := mul_le_mul_of_nonneg_right (show (16 : ℝ) ≤ z by linarith) (pow_nonneg h_loc_8439.le 4)
    have h3 : z ^ 5 ≤ S ^ 5 := pow_le_pow_left₀ h_loc_8439.le h_mem_158 5
    have h4 : S ^ 5 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have h_le_3271 : S ^ 9 ≤ S ^ 10 := pow_le_pow_right₀ hS1 (by norm_num)
  have polynomial_descent_property : t * L * (h_arg_3051 ^ 2 / (2 * S ^ 10)) ≤ 1 / 2 * (M * β / z) := by
    calc t * L * (h_arg_3051 ^ 2 / (2 * S ^ 10)) ≤ 4 * n * β * z * (4 * z * M / (2 * S ^ 10)) :=
          mul_le_mul h_le_2284 (div_le_div_of_nonneg_right h_le_5311 (by positivity))
            (div_nonneg (sq_nonneg h_arg_3051) (by positivity)) h4
      _ = M * β / z * (8 * n * z ^ 3 / S ^ 10) := by field_simp <;> ring
      _ ≤ M * β / z * (1 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hu0
          rw [div_le_iff₀ h_le_5725]
          linarith
      _ = 1 / 2 * (M * β / z) := by ring
  have h_le_8337 : o + 1 / T ≤ 2 / S ^ 10 := by
    have h1 : S ^ 10 ≤ T := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) hST
    have h2 : 1 / T ≤ 1 / S ^ 10 := one_div_le_one_div_of_le h_le_5725 h1
    rw [inv_eq_one_div] at ho
    calc o + 1 / T ≤ 1 / S ^ 10 + 1 / S ^ 10 := add_le_add ho h2
      _ = 2 / S ^ 10 := by ring
  have h_le_3871 : 0 ≤ o + 1 / T := by positivity
  have binary_polynomial_absolute_value_condition : C * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) ≤ 1 / 2 * (M * β / z) := by
    have a1 : C * (t * L) ≤ S * (4 * n * β * z) := mul_le_mul hCS h_le_2284 h_le_5791 hS0.le
    have a2 := mul_le_mul a1 h_le_8337 h_le_3871 (mul_nonneg hS0.le h4)
    have a3 := mul_le_mul a2 h_le_4768 h_ne_zero_368 (mul_nonneg (mul_nonneg hS0.le h4) (by positivity))
    have e : S * (4 * n * β * z) * (2 / S ^ 10) * (z * M) = M * β / z * (8 * n * z ^ 3 / S ^ 9) := by
      field_simp <;> ring
    have le_one_sub_inv_mul : M * β / z * (8 * n * z ^ 3 / S ^ 9) ≤ M * β / z * (1 / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hu0
      rw [div_le_iff₀ (pow_pos hS0 9)]
      linarith
    have e2 : C * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) = C * (t * L) * (o + 1 / T) * Real.sqrt (3 * z * M) := by ring
    rw [e2]
    linarith
  have h_loc_5999 : 8000 * z ^ 2 * S ^ 10 ≤ β := by
    have h1 := mul_le_mul_of_nonneg_right (show (8000 : ℝ) ≤ z by linarith) (sq_nonneg z)
    have h2 : z ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ h_loc_8439.le h_mem_158 3
    have h3 : S ^ 13 ≤ S ^ 160 := pow_le_pow_right₀ hS1 (by norm_num)
    have h4 : S ^ 160 ≤ T ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) hST 4
      calc S ^ 160 = (S ^ 40) ^ 4 := by ring
        _ ≤ T ^ 4 := this
    have h5 := mul_le_mul_of_nonneg_right (show 8000 * z ^ 2 ≤ S ^ 3 by linarith) (pow_nonneg hS0.le 10)
    have e : S ^ 3 * S ^ 10 = S ^ 13 := by ring
    linarith
  have RingOfIntegers_1 : S ^ 10 * (2000 * (Real.sqrt (3 * z * M) + 1)) ≤ 1 / 2 * (M * β / z) := by
    have h1 : Real.sqrt (3 * z * M) + 1 ≤ 2 * z * M := by
      have : 1 ≤ z * M := one_le_mul_of_one_le_of_one_le (by linarith) hM1
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2000 * S ^ 10 by positivity)
    have h3 : 1 / 2 * (M * β / z) = M * β / (2 * z) := by field_simp
    rw [h3, le_div_iff₀ (by linarith)]
    have h4 := mul_le_mul_of_nonneg_left h_loc_5999 first_period_eq.le
    have h5 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 2 * z by linarith)
    linarith
  have h_loc_24386 : 0 < R + Rx + 4 := by linarith
  have h_loc_732 : R + Rx + 4 ≤ 2 * T ^ 2 := by linarith
  have h_le_4892 : 64 ≤ T := by
    have h1 : z ^ 2 ≤ S ^ 40 := le_trans h_le_901 (pow_le_pow_right₀ hS1 (by norm_num))
    have := mul_le_mul hz hz (by norm_num) h_loc_8439.le
    linarith
  have exh_100 : Real.log (32 * (R + Rx + 4) * T) ≤ 4 * T := by
    have h1 : 32 * (R + Rx + 4) * T ≤ T ^ 4 := by
      have := mul_le_mul_of_nonneg_right h_loc_732 adj_101.le
      have h2 := mul_le_mul_of_nonneg_right h_le_4892 (pow_nonneg adj_101.le 3)
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_le_sub_one_of_pos adj_101
    push_cast at h2
    linarith
  have hle_124 : 0 ≤ Real.log (32 * (R + Rx + 4) * T) :=
    Real.log_nonneg (by
      have := mul_le_mul (show (1 : ℝ) ≤ 32 * (R + Rx + 4) by linarith) pol_110 zero_le_one (by linarith)
      linarith)
  have polynomial_derivative_bound : 2000 * (R + Rx + 4) * Real.log (32 * (R + Rx + 4) * T) ≤ 1 / 2 * (M * β / z) := by
    have h1 := mul_le_mul h_loc_732 exh_100 hle_124 (by positivity)
    have h_loc_16434 : 32000 * z ≤ T := by
      have h2 : z ^ 2 ≤ S ^ 40 := le_trans h_le_901 (pow_le_pow_right₀ hS1 (by norm_num))
      have := mul_le_mul_of_nonneg_right (show (32000 : ℝ) ≤ z by linarith) h_loc_8439.le
      linarith
    have h3 : 1 / 2 * (M * β / z) = M * β / (2 * z) := by field_simp
    rw [h3, le_div_iff₀ (by linarith)]
    have h4 := mul_le_mul_of_nonneg_right h_loc_16434 (pow_nonneg adj_101.le 3)
    have h5 := le_mul_of_one_le_left h_ne_zero_1056.le hM1
    have abv_100 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ z by linarith)
    linarith
  have field_condition_of_matrix_valuation : M * β * (20 * ε * n * z ^ 2 + 9 / z) = 20 * (ε * n * z ^ 2 * (M * β)) + 9 * (M * β / z) := by
    field_simp
  linarith

end ExtendedRiemannHypothesis_1.ResidueIntegration_3.LogarithmicWeight.tuple_height_mono_and_coordinate_bound

end
