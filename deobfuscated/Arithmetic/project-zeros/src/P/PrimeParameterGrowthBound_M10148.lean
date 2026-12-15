module
public import P.UltrascaleStepEstimate_M18183

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.LogarithmicScale.ScaleSeparationBounds_1

open com_125 ExtendedRiemannHypothesis_1

variable {C₀ C PeriodGrowthBounds ϑ B : ℝ} {K ce : ℕ} {x : ℝ} {sc : RationalUltrascale} {h ε Θ : ℝ} {n κ rational_matrix_point_condition N : ℕ}
  (H : ScaleSeparationBounds_1 C₀ C PeriodGrowthBounds ϑ B K ce x sc h ε Θ n κ rational_matrix_point_condition N)
include H

theorem sqrt_error_le_log_bound : Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
    (C * n ^ 3 * Real.sqrt (ε * κ) + C * prime_power_residue_family_condition.neg_mul_error_bound sc 9)) ≤
    logarithmic_constant C₀ C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by
  have hk := H.one_le_integral_lift_1
  have hn := H.one_le_parameter
  have hl := H.one_le_log
  have hε0 := H.epsilon_pos_1
  have hC := H.hC
  have hq : 1 ≤ ((n : ℝ) + 1) * n * Real.log n :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hn) hl
  have hL : Real.log ε⁻¹ + 2 ≤ (2 * C₀ + 10) * Real.log n := by rw [H.log_inv_epsilon]; nlinarith
  have hA : Real.sqrt N * Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) ≤
      Real.sqrt (2 * C₀ + 10) * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg N),
      ← Real.sqrt_mul (show (0 : ℝ) ≤ 2 * C₀ + 10 by linarith [H.hC₀])]
    apply Real.sqrt_le_sqrt
    have hp : 0 ≤ (κ : ℝ) * N * (n + 1) * n := by positivity
    calc (N : ℝ) * ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2))
        = ((κ : ℝ) * N * (n + 1) * n) * (Real.log ε⁻¹ + 2) := by ring
      _ ≤ ((κ : ℝ) * N * (n + 1) * n) * ((2 * C₀ + 10) * Real.log n) := mul_le_mul_of_nonneg_left hL hp
      _ = (2 * C₀ + 10) * ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by ring
  have abv_100 : (n : ℝ) ^ 6 * ε ≤ 1 := by
    have hr := H.nat_rpow_neg_pos
    have hr1 := H.adjoint_bound_le_one
    rw [H.galois_stabilizer_infinite_place, div_pow, ← mul_div_assoc, div_le_one (pow_pos (pow_pos H.cast_index_pos 4) 2)]
    calc (n : ℝ) ^ 6 * ((n : ℝ) ^ (-C₀)) ^ 2 ≤ (n : ℝ) ^ 6 * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hr.le hr1) (by positivity)
      _ = (n : ℝ) ^ 6 := by ring
      _ ≤ ((n : ℝ) ^ 4) ^ 2 := by rw [← pow_mul]; exact pow_le_pow_right₀ hn (by norm_num)
  have h_le_1864 : (κ : ℝ) * N ≤ (κ : ℝ) * N * (n + 1) * n * Real.log n := by
    calc (κ : ℝ) * N = (κ : ℝ) * N * 1 := by ring
      _ ≤ (κ : ℝ) * N * (((n : ℝ) + 1) * n * Real.log n) := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = (κ : ℝ) * N * (n + 1) * n * Real.log n := by ring
  have hB : Real.sqrt N * (n : ℝ) ^ 3 * Real.sqrt (ε * κ) ≤
      Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N),
      Real.sq_sqrt (mul_nonneg hε0.le (Nat.cast_nonneg κ))]
    calc (N : ℝ) * ((n : ℝ) ^ 3) ^ 2 * (ε * κ) = ((n : ℝ) ^ 6 * ε) * ((κ : ℝ) * N) := by ring
      _ ≤ 1 * ((κ : ℝ) * N) := mul_le_mul_of_nonneg_right abv_100 (by positivity)
      _ ≤ _ := by rw [one_mul]; exact h_le_1864
  have hNX : (N : ℝ) ≤ (κ : ℝ) * N * (n + 1) * n * Real.log n := by
    have : (1 : ℝ) ≤ κ * (((n : ℝ) + 1) * n * Real.log n) := one_le_mul_of_one_le_of_one_le hk hq
    calc (N : ℝ) = N * 1 := by ring
      _ ≤ N * ((κ : ℝ) * (((n : ℝ) + 1) * n * Real.log n)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = (κ : ℝ) * N * (n + 1) * n * Real.log n := by ring
  have hC' : Real.sqrt N * (C * prime_power_residue_family_condition.neg_mul_error_bound sc 9) ≤ C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by
    calc Real.sqrt N * (C * prime_power_residue_family_condition.neg_mul_error_bound sc 9) ≤ Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) * (C * 1) :=
          mul_le_mul (Real.sqrt_le_sqrt hNX) (mul_le_mul_of_nonneg_left H.neg_mul_error_bound_le_one hC.le)
            (mul_nonneg hC.le H.error_bound_nonneg) (Real.sqrt_nonneg _)
      _ = C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by ring
  calc Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
      (C * n ^ 3 * Real.sqrt (ε * κ) + C * prime_power_residue_family_condition.neg_mul_error_bound sc 9))
      = Real.sqrt N * Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
        C * (Real.sqrt N * (n : ℝ) ^ 3 * Real.sqrt (ε * κ)) + Real.sqrt N * (C * prime_power_residue_family_condition.neg_mul_error_bound sc 9) := by ring
    _ ≤ Real.sqrt (2 * C₀ + 10) * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) +
        C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) +
        C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) :=
      add_le_add (add_le_add hA (mul_le_mul_of_nonneg_left hB hC.le)) hC'
    _ = logarithmic_constant C₀ C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by unfold logarithmic_constant; ring

theorem one_le_sqrt_add_errors : 1 ≤ Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
    (C * n ^ 3 * Real.sqrt (ε * κ) + C * prime_power_residue_family_condition.neg_mul_error_bound sc 9) + C * sc.T ^ (-(49 / 50 : ℝ)) := by
  have hk := H.one_le_integral_lift_1
  have hn := H.one_le_parameter
  have hl : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg H.one_le_inv_epsilon
  have h1 : 1 ≤ Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) := by
    rw [Real.one_le_sqrt]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hk (by linarith)) hn) (by linarith)
  have h2 : 0 ≤ C * n ^ 3 * Real.sqrt (ε * κ) :=
    mul_nonneg (mul_nonneg H.hC.le (by positivity)) (Real.sqrt_nonneg _)
  have h3 : 0 ≤ C * prime_power_residue_family_condition.neg_mul_error_bound sc 9 := mul_nonneg H.hC.le H.error_bound_nonneg
  have h4 : 0 ≤ C * sc.T ^ (-(49 / 50 : ℝ)) :=
    mul_nonneg H.hC.le (Real.rpow_nonneg (by linarith [H.one_le_ultrascale_threshold]) _)
  linarith

theorem prime_parameter_growth_bound : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log rational_matrix_point_condition + n + Real.log ((κ : ℝ) * n))) +
    sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤
    period_growth_scale C₀ C PeriodGrowthBounds * h * ((κ : ℝ) * N * (n + 1)) * n ^ 2 * Real.log n := by
  have log_height_linear_family : (0 : ℝ) ≤ h := by linarith [H.one_le_height_2]
  have hC := H.hC
  have hk := H.one_le_integral_lift_1
  have hn := H.one_le_parameter
  have hl := H.one_le_log
  have hN := H.one_le_abs_norm_height_one_prime
  have h3 : 0 < period_growth_constant C₀ PeriodGrowthBounds := by unfold period_growth_constant; have := abs_nonneg PeriodGrowthBounds; linarith [H.hC₀]
  have hM1 : (1 : ℝ) ≤ (κ : ℝ) * N * (n + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk hN) (by linarith)
  have hW : (1 : ℝ) ≤ (κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ hn)) hl
  have hP : 0 ≤ C * h * ((κ : ℝ) * N * (n + 1)) * n :=
    mul_nonneg (mul_nonneg (mul_nonneg hC.le log_height_linear_family) (by positivity)) (by positivity)
  have s1 : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log rational_matrix_point_condition + n + Real.log ((κ : ℝ) * n))) ≤
      C * period_growth_constant C₀ PeriodGrowthBounds * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := by
    calc (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log rational_matrix_point_condition + n + Real.log ((κ : ℝ) * n)))
        = C * h * ((κ : ℝ) * N * (n + 1)) * n * (Real.log rational_matrix_point_condition + n + Real.log ((κ : ℝ) * n)) := by ring
      _ ≤ C * h * ((κ : ℝ) * N * (n + 1)) * n * (period_growth_constant C₀ PeriodGrowthBounds * n * Real.log n) :=
        mul_le_mul_of_nonneg_left H.period_growth_le hP
      _ = C * period_growth_constant C₀ PeriodGrowthBounds * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := by ring
  have s2 : sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ 1 * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := by
    rw [one_mul]; exact H.pow_mul_log_le_height.trans (le_mul_of_one_le_right log_height_linear_family hW)
  have int_109 : 0 ≤ h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n) := mul_nonneg log_height_linear_family (by linarith)
  have hc : C * period_growth_constant C₀ PeriodGrowthBounds + 1 ≤ period_growth_scale C₀ C PeriodGrowthBounds := by unfold period_growth_scale; nlinarith [sq_nonneg (logarithmic_constant C₀ C)]
  calc _ ≤ C * period_growth_constant C₀ PeriodGrowthBounds * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) +
        1 * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := add_le_add s1 s2
    _ = (C * period_growth_constant C₀ PeriodGrowthBounds + 1) * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := by ring
    _ ≤ period_growth_scale C₀ C PeriodGrowthBounds * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := mul_le_mul_of_nonneg_right hc int_109
    _ = _ := by ring

theorem constant_mul_log_le : log_threshold C₀ C ϑ B * Real.log n ≤ n := by
  have hC := H.hC
  have hb : 0 ≤ |B| / ϑ := div_nonneg (abs_nonneg B) H.theta_pos_1.le
  have det_eq_weight_two_minor := Real.sqrt_nonneg (2 * C₀ + 10)
  have h4 : 0 ≤ log_threshold C₀ C ϑ B := by
    unfold log_threshold logarithmic_constant; exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := H.cast_index_pos.le
  have exh_100 : Real.log n ≤ 2 * Real.sqrt n := by
    have := Real.log_le_rpow_div form_nonneg_of_mem (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.sqrt_eq_rpow]; linarith
  have hs : 2 * log_threshold C₀ C ϑ B ≤ Real.sqrt n := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    have := H.four_mul_sq_le_size; nlinarith
  calc log_threshold C₀ C ϑ B * Real.log n ≤ log_threshold C₀ C ϑ B * (2 * Real.sqrt n) := mul_le_mul_of_nonneg_left exh_100 h4
    _ = (2 * log_threshold C₀ C ϑ B) * Real.sqrt n := by ring
    _ ≤ Real.sqrt n * Real.sqrt n := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    _ = n := Real.mul_self_sqrt form_nonneg_of_mem

theorem weighted_sum_le_of_margin : 10 * Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
    (C * n ^ 3 * Real.sqrt (ε * κ) + C * prime_power_residue_family_condition.neg_mul_error_bound sc 9) + C * sc.T ^ (-(49 / 50 : ℝ)) + 1) * Real.log sc.T ≤
    (n : ℝ) ^ 2 * Real.sqrt ((κ : ℝ) * N * (n + 1)) := by
  have hN := H.one_le_abs_norm_height_one_prime
  have hn := H.one_le_parameter
  have hk := H.one_le_integral_lift_1
  have hC := H.hC
  have hM1 : (N : ℝ) ≤ (κ : ℝ) * N * (n + 1) := by
    calc (N : ℝ) = 1 * N * 1 := by ring
      _ ≤ (κ : ℝ) * N * (n + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hk (by positivity)) (by linarith) (by norm_num) (by positivity)
  have first_period_eq : (0 : ℝ) ≤ (κ : ℝ) * N * (n + 1) := by positivity
  have e1 : Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) =
      Real.sqrt ((κ : ℝ) * N * (n + 1)) * Real.sqrt (n * Real.log n) := by
    rw [← Real.sqrt_mul first_period_eq]; congr 1; ring
  have hnl : Real.sqrt (n * Real.log n) ≤ n :=
    calc Real.sqrt (n * Real.log n) ≤ Real.sqrt ((n : ℝ) * n) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left H.log_nat_cast_le_self (by linarith))
      _ = n := Real.sqrt_mul_self (by linarith)
  have h_mem_1528 : 0 ≤ Real.sqrt ((κ : ℝ) * N * (n + 1)) := Real.sqrt_nonneg _
  have h_loc_9699 : Real.sqrt N ≤ Real.sqrt ((κ : ℝ) * N * (n + 1)) := Real.sqrt_le_sqrt hM1
  have ho : C * sc.T ^ (-(49 / 50 : ℝ)) ≤ C := by
    have : sc.T ^ (-(49 / 50 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos H.one_le_ultrascale_threshold (by norm_num)
    nlinarith
  have h_le_1001 : 0 ≤ C * sc.T ^ (-(49 / 50 : ℝ)) :=
    mul_nonneg hC.le (Real.rpow_nonneg (by linarith [H.one_le_ultrascale_threshold]) _)
  have h2 : 0 ≤ logarithmic_constant C₀ C := by unfold logarithmic_constant; have := Real.sqrt_nonneg (2 * C₀ + 10); linarith
  have a1 : Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
      (C * n ^ 3 * Real.sqrt (ε * κ) + C * prime_power_residue_family_condition.neg_mul_error_bound sc 9)) ≤
      logarithmic_constant C₀ C * (Real.sqrt ((κ : ℝ) * N * (n + 1)) * n) := by
    refine H.sqrt_error_le_log_bound.trans ?_
    rw [e1]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnl h_mem_1528) h2
  have a2 : Real.sqrt N * (C * sc.T ^ (-(49 / 50 : ℝ)) + 1) ≤ Real.sqrt ((κ : ℝ) * N * (n + 1)) * (C + 1) :=
    mul_le_mul h_loc_9699 (by linarith) (by linarith) h_mem_1528
  have a3 : Real.sqrt ((κ : ℝ) * N * (n + 1)) * (C + 1) ≤ (C + 1) * n * Real.sqrt ((κ : ℝ) * N * (n + 1)) := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ C + 1) h_mem_1528) (by linarith : (0 : ℝ) ≤ n - 1)]
  have h_loc_3471 : Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
      (C * n ^ 3 * Real.sqrt (ε * κ) + C * prime_power_residue_family_condition.neg_mul_error_bound sc 9) + C * sc.T ^ (-(49 / 50 : ℝ)) + 1) ≤
      (logarithmic_constant C₀ C + C + 1) * n * Real.sqrt ((κ : ℝ) * N * (n + 1)) := by
    have := add_le_add a1 a2
    nlinarith
  have h_ne_zero_849 : 0 ≤ Real.log sc.T := Real.log_nonneg H.one_le_ultrascale_threshold
  have hK : 10 * (logarithmic_constant C₀ C + C + 1) * Real.log sc.T ≤ n := by
    have hp : 0 ≤ 10 * (logarithmic_constant C₀ C + C + 1) := by linarith
    have hlo_200 : 0 ≤ Real.log n := by linarith [H.one_le_log]
    calc 10 * (logarithmic_constant C₀ C + C + 1) * Real.log sc.T ≤ 10 * (logarithmic_constant C₀ C + C + 1) * (|B| / ϑ * Real.log n) :=
          mul_le_mul_of_nonneg_left H.log_scale_le_2 hp
      _ ≤ 10 * (logarithmic_constant C₀ C + C + 1) * ((|B| / ϑ + 1) * Real.log n) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hp
      _ = log_threshold C₀ C ϑ B * Real.log n := by unfold log_threshold; ring
      _ ≤ n := H.constant_mul_log_le
  calc _ = 10 * Real.log sc.T * (Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
        (C * n ^ 3 * Real.sqrt (ε * κ) + C * prime_power_residue_family_condition.neg_mul_error_bound sc 9) + C * sc.T ^ (-(49 / 50 : ℝ)) + 1)) := by ring
    _ ≤ 10 * Real.log sc.T * ((logarithmic_constant C₀ C + C + 1) * n * Real.sqrt ((κ : ℝ) * N * (n + 1))) :=
        mul_le_mul_of_nonneg_left h_loc_3471 (by linarith)
    _ = (10 * (logarithmic_constant C₀ C + C + 1) * Real.log sc.T) * (n * Real.sqrt ((κ : ℝ) * N * (n + 1))) := by ring
    _ ≤ n * (n * Real.sqrt ((κ : ℝ) * N * (n + 1))) :=
        mul_le_mul_of_nonneg_right hK (mul_nonneg (by linarith) h_mem_1528)
    _ = (n : ℝ) ^ 2 * Real.sqrt ((κ : ℝ) * N * (n + 1)) := by ring

theorem valuation_derivation_change_le : Real.sqrt N * (C * sc.T ^ (-(49 / 50 : ℝ))) + 1 / sc.T ≤ sc.T ^ (-(4 / 5 : ℝ)) := by
  have hT := H.one_le_ultrascale_threshold
  have adj_101 : 0 < sc.T := by linarith
  have hC := H.hC
  have hN : (N : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by linarith [H.twice_card_le_scale_power, H.one_le_abs_norm_height_one_prime]
  have hsN : Real.sqrt N ≤ sc.T ^ (1 / 200 : ℝ) := by
    calc Real.sqrt N ≤ Real.sqrt (sc.T ^ (1 / 100 : ℝ)) := Real.sqrt_le_sqrt hN
      _ = sc.T ^ (1 / 200 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul adj_101.le]; norm_num
  have e1 : sc.T ^ (1 / 200 : ℝ) * sc.T ^ (-(49 / 50 : ℝ)) = sc.T ^ (-(39 / 40 : ℝ)) := by
    rw [← Real.rpow_add adj_101]; norm_num
  have e2 : 1 / sc.T ≤ sc.T ^ (-(39 / 40 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have spe_100 : sc.T ^ (-(4 / 5 : ℝ)) = sc.T ^ (7 / 40 : ℝ) * sc.T ^ (-(39 / 40 : ℝ)) := by
    rw [← Real.rpow_add adj_101]; norm_num
  have integral_finset : C + 1 ≤ sc.T ^ (7 / 40 : ℝ) :=
    H.hxC.trans (Real.rpow_le_rpow (by linarith [H.one_le_parameter_2]) H.parameter_le_scale_2 (by norm_num))
  have hp : 0 ≤ sc.T ^ (-(39 / 40 : ℝ)) := Real.rpow_nonneg adj_101.le _
  have hq : 0 ≤ sc.T ^ (-(49 / 50 : ℝ)) := Real.rpow_nonneg adj_101.le _
  calc Real.sqrt N * (C * sc.T ^ (-(49 / 50 : ℝ))) + 1 / sc.T
      ≤ sc.T ^ (1 / 200 : ℝ) * (C * sc.T ^ (-(49 / 50 : ℝ))) + sc.T ^ (-(39 / 40 : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_right hsN (mul_nonneg hC.le hq)) e2
    _ = (C + 1) * sc.T ^ (-(39 / 40 : ℝ)) := by rw [← e1]; ring
    _ ≤ sc.T ^ (7 / 40 : ℝ) * sc.T ^ (-(39 / 40 : ℝ)) := mul_le_mul_of_nonneg_right integral_finset hp
    _ = sc.T ^ (-(4 / 5 : ℝ)) := spe_100.symm

theorem analytic_bound_of_coeff_vanishing : Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
    (C * n ^ 3 * Real.sqrt (ε * κ) + C * prime_power_residue_family_condition.neg_mul_error_bound sc 9)) ≤
    Real.sqrt (period_growth_scale C₀ C PeriodGrowthBounds * ((κ : ℝ) * N * (n + 1)) * n * Real.log n) := by
  refine H.sqrt_error_le_log_bound.trans ?_
  have hC := H.hC
  have h2 : 0 ≤ logarithmic_constant C₀ C := by unfold logarithmic_constant; have := Real.sqrt_nonneg (2 * C₀ + 10); linarith
  have hlo_200 : 0 ≤ Real.log n := by linarith [H.one_le_log]
  have h_loc_24386 : 0 ≤ (κ : ℝ) * N * (n + 1) * n * Real.log n := mul_nonneg (by positivity) hlo_200
  have h3 : 0 < period_growth_constant C₀ PeriodGrowthBounds := by unfold period_growth_constant; have := abs_nonneg PeriodGrowthBounds; linarith [H.hC₀]
  have hc : logarithmic_constant C₀ C ^ 2 ≤ period_growth_scale C₀ C PeriodGrowthBounds := by
    unfold period_growth_scale; have := mul_pos hC h3; linarith
  calc logarithmic_constant C₀ C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n)
      = Real.sqrt (logarithmic_constant C₀ C ^ 2 * ((κ : ℝ) * N * (n + 1) * n * Real.log n)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2]
    _ ≤ Real.sqrt (period_growth_scale C₀ C PeriodGrowthBounds * ((κ : ℝ) * N * (n + 1) * n * Real.log n)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hc h_loc_24386)
    _ = _ := by congr 1; ring

theorem normalized_error_le_neg_rpow : (C * n ^ 3 * Real.sqrt (ε * κ) + C * prime_power_residue_family_condition.neg_mul_error_bound sc 9) / Real.sqrt ((κ : ℝ) * (n + 1)) ≤
    (n : ℝ) ^ (-C₀) := by
  have hk := H.one_le_integral_lift_1
  have hn := H.one_le_parameter
  have hC := H.hC
  have hε0 := H.epsilon_pos_1
  have hr := H.nat_rpow_neg_pos
  have hr1 := H.adjoint_bound_le_one
  have heq := H.galois_stabilizer_infinite_place
  have twice_const_le := H.twice_const_le
  obtain ⟨ρ, hρ⟩ : ∃ ρ, (n : ℝ) ^ (-C₀) = ρ := ⟨_, rfl⟩
  rw [hρ] at heq hr hr1 ⊢
  have hM : 0 < Real.sqrt ((κ : ℝ) * (n + 1)) := Real.sqrt_pos.mpr (by positivity)
  have h_le_1871 : (κ : ℝ) ≤ κ * (n + 1) := le_mul_of_one_le_right (Nat.cast_nonneg κ) (by linarith)
  have a1 : Real.sqrt (ε * κ) ≤ Real.sqrt ε * Real.sqrt ((κ : ℝ) * (n + 1)) := by
    rw [← Real.sqrt_mul hε0.le]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h_le_1871 hε0.le)
  have a2 : ε⁻¹ ≤ Real.sqrt ((κ : ℝ) * (n + 1)) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    linarith [H.one_le_integral_lift]
  have h_le_4618 : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos H.cast_index_pos 4
  have h_lt_263 : Real.sqrt ε = ρ / (n : ℝ) ^ 4 := by
    rw [heq, Real.sqrt_sq (div_nonneg hr.le h_le_4618.le)]
  have c0 : C * (n : ℝ) ^ 3 * (ρ / (n : ℝ) ^ 4) ≤ ρ / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ h_le_4618 (by norm_num)]
    have : (2 * C) * ((n : ℝ) ^ 3 * ρ) ≤ n * ((n : ℝ) ^ 3 * ρ) :=
      mul_le_mul_of_nonneg_right twice_const_le (mul_pos (pow_pos H.cast_index_pos 3) hr).le
    nlinarith
  have h_le_6519 : (n : ℝ) ≤ ((n : ℝ) ^ 4) ^ 2 := by
    rw [← pow_mul]; exact le_self_pow₀ hn (by norm_num)
  have c1 : C * ε ≤ ρ / 2 := by
    rw [heq, div_pow, mul_div_assoc', div_le_div_iff₀ (pow_pos h_le_4618 2) (by norm_num)]
    have p1 : ρ ^ 2 ≤ ρ := by nlinarith
    have p2 : C * ρ ^ 2 * 2 ≤ 2 * C * ρ := by nlinarith
    have projection_eq_of_bracket_eq_zero : 2 * C * ρ ≤ n * ρ := mul_le_mul_of_nonneg_right twice_const_le hr.le
    have transpose_mul_form_eq_form_mul : (n : ℝ) * ρ ≤ ((n : ℝ) ^ 4) ^ 2 * ρ := mul_le_mul_of_nonneg_right h_le_6519 hr.le
    linarith
  have evr_100 : C * (n : ℝ) ^ 3 * Real.sqrt (ε * κ) ≤ ρ / 2 * Real.sqrt ((κ : ℝ) * (n + 1)) :=
    calc C * (n : ℝ) ^ 3 * Real.sqrt (ε * κ) ≤ C * (n : ℝ) ^ 3 * (Real.sqrt ε * Real.sqrt ((κ : ℝ) * (n + 1))) :=
          mul_le_mul_of_nonneg_left a1 (mul_nonneg hC.le (by positivity))
      _ = (C * (n : ℝ) ^ 3 * (ρ / (n : ℝ) ^ 4)) * Real.sqrt ((κ : ℝ) * (n + 1)) := by rw [h_lt_263]; ring
      _ ≤ ρ / 2 * Real.sqrt ((κ : ℝ) * (n + 1)) := mul_le_mul_of_nonneg_right c0 hM.le
  have d1 : 1 ≤ ε * Real.sqrt ((κ : ℝ) * (n + 1)) :=
    calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε0.ne').symm
      _ ≤ ε * Real.sqrt ((κ : ℝ) * (n + 1)) := mul_le_mul_of_nonneg_left a2 hε0.le
  have blm_100 : C * prime_power_residue_family_condition.neg_mul_error_bound sc 9 ≤ ρ / 2 * Real.sqrt ((κ : ℝ) * (n + 1)) :=
    calc C * prime_power_residue_family_condition.neg_mul_error_bound sc 9 ≤ C * 1 := mul_le_mul_of_nonneg_left H.neg_mul_error_bound_le_one hC.le
      _ ≤ C * (ε * Real.sqrt ((κ : ℝ) * (n + 1))) := mul_le_mul_of_nonneg_left d1 hC.le
      _ = (C * ε) * Real.sqrt ((κ : ℝ) * (n + 1)) := by ring
      _ ≤ ρ / 2 * Real.sqrt ((κ : ℝ) * (n + 1)) := mul_le_mul_of_nonneg_right c1 hM.le
  rw [div_le_iff₀ hM]
  linarith

end ExtendedRiemannHypothesis_1.Base.LogarithmicScale.ScaleSeparationBounds_1
