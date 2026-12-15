module
public import P.ScaleErrorLeFourthPow_M42569

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.RealLogarithm_3
namespace Base

variable {T h Y h_arg_11094 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y h_arg_11094 Θ η s c K n)
include b

theorem scale_rpow_eq_pow : T ^ (1 / 1000 : ℝ) = s ^ 100 := by rw [b.local_growth_norm_rpow]; norm_num
theorem scale_rpow_eq_pow_2 : T ^ (1 / 2000 : ℝ) = s ^ 50 := by rw [b.local_growth_norm_rpow]; norm_num
theorem scale_rpow_eq_pow_1 : T ^ (1 / 4000 : ℝ) = s ^ 25 := by rw [b.local_growth_norm_rpow]; norm_num

theorem log_terms_le_fractional_powers {U z M' : ℝ} (dedekind_valuation : T ^ (1 / 1000 : ℝ) / 32 ≤ U) (double_le_scaled_pow : U ≤ T ^ (1 / 1000 : ℝ) / 2)
    (hz : z ≤ h_arg_11094) (hM' : M' ≤ Θ) :
    3 * (n : ℝ) * Real.log Y ≤ T ^ (1 / 2000 : ℝ) ∧ U + 30 * Real.log T ≤ T ^ (1 / 1000 : ℝ) ∧
      z + 20 * Real.log T + T ^ (1 / 2000 : ℝ) ≤ U ∧ Real.log h ≤ T ^ (1 / 4000 : ℝ) ∧
      3 * (n : ℝ) * Real.log Y + 2 * T ^ (1 / 4000 : ℝ) + 40 * Real.log T ≤ T ^ (1 / 1000 : ℝ) ∧
      M' ≤ T ^ (1 / 100000 : ℝ) ∧ 3 * (n : ℝ) * Real.log Y ≤ h_arg_11094 ^ 2 := by
  rw [b.scale_rpow_eq_pow] at dedekind_valuation double_le_scaled_pow ⊢
  rw [b.scale_rpow_eq_pow_2, b.scale_rpow_eq_pow_1, ← b.scale_eq_rpow]
  have h_loc_24771 := b.log_growth_bound_1
  have hL := b.log_scale_le_bound
  have h_mem_2028 := b.hundred_le
  have h_le_881 := b.theta_lower_bound
  have h_le_1350 : Θ ^ 2 ≤ s := b.theta_pow_le_scale_2 (by norm_num)
  have h_le_5806 : Θ ^ 1 ≤ s := b.theta_pow_le_scale_2 (by norm_num)
  have hs := b.hundred_le_scale_2
  have h_le_4474 : s ≤ s ^ 50 := b.le_pow_of_one_le (by norm_num)
  have h_loc_10886 : s ≤ s ^ 25 := b.le_pow_of_one_le (by norm_num)
  have h_loc_1487 : s ^ 100 = s ^ 50 * s ^ 50 := by ring
  have h_loc_13176 : s ^ 100 = s ^ 25 * s ^ 75 := by ring
  have h_loc_24497 : 100 * s ≤ s ^ 75 := b.hundred_mul_le_pow (by norm_num)
  have h_le_6577 : 100 * s ≤ s ^ 50 := b.hundred_mul_le_pow (by norm_num)
  have hsq : 43 * Θ ≤ s := by nlinarith
  have hlh : Real.log h ≤ h_arg_11094 := b.log_le_log_mul_right.trans b.log_height_mul_scale_le_bound
  have p1 : 100 * s ^ 50 ≤ s ^ 100 := by rw [h_loc_1487]; nlinarith
  have p2 : 100 * s ^ 25 ≤ s ^ 100 := by rw [h_loc_13176]; nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem large_degree_power_bounds {R o rr r M z complex_matrix_function_condition ρ : ℝ} (hlo_118 : 0 ≤ R) (h_loc_5105 : R ≤ Θ) (h_le_1001 : 0 ≤ o) (h_le_1058 : o ≤ 1) (h_lt_1281 : 0 ≤ rr)
    (h_loc_5812 : rr ≤ h_arg_11094) (hr1 : 1 ≤ r) (hrn : r ≤ n) (hM1 : 1 ≤ M) (h_loc_20499 : M ≤ Θ) (h_loc_8439 : 0 ≤ z) (hz : z ≤ h_arg_11094)
    (h_loc_15807 : |complex_matrix_function_condition| ≤ K) (hρ : ρ = rr + 2 * r) :
    complex_matrix_function_condition * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + complex_matrix_function_condition * Real.sqrt (rr + 1) * (o + 1) ≤
        12 * K * Θ ^ 4 ∧
      complex_matrix_function_condition * ρ * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) ≤ T ∧ 1 ≤ ρ ∧ ρ ≤ 3 * Θ := by
  have h_mem_2028 := b.hundred_le
  have h_le_881 := b.theta_lower_bound
  have hΘ := b.hundred_le_theta
  have hL := b.log_scale_le_bound
  have coefficient_norm_4 := b.one_le_log_scale
  have hn := b.scale_error_le_fourth_pow
  have hK := b.one_le_parameter_1
  have h_loc_14572 := b.index_le_theta
  have h_le_7972 : Real.sqrt (M * z + 1) ≤ M * z + 1 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ M) h_loc_8439]
  have h_le_7863 : Real.sqrt (rr + 1) ≤ rr + 1 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have h_loc_5860 : M * z ≤ Θ * Θ := mul_le_mul h_loc_20499 (hz.trans h_le_881) h_loc_8439 (by linarith)
  have hP0 : 0 ≤ R + 1 + Real.sqrt (M * z + 1) * Real.log T := by positivity
  have hP : R + 1 + Real.sqrt (M * z + 1) * Real.log T ≤ 4 * Θ ^ 3 := by
    have h1 : Real.sqrt (M * z + 1) * Real.log T ≤ (Θ * Θ + 1) * Θ :=
      mul_le_mul (h_le_7972.trans (by linarith)) (hL.trans h_le_881) (by linarith) (by positivity)
    nlinarith
  have h_ne_zero_368 : 0 ≤ Real.sqrt (rr + 1) * (o + 1) := by positivity
  have hQ : Real.sqrt (rr + 1) * (o + 1) ≤ 4 * Θ := by
    have := mul_le_mul (h_le_7863.trans (by linarith : rr + 1 ≤ 2 * Θ)) (by linarith : o + 1 ≤ 2) (by linarith)
      (by linarith)
    linarith
  have rea_104 : rr + 1 ≤ 2 * Θ := by linarith
  have h_le_5827 : 1 ≤ ρ := by rw [hρ]; linarith
  have h_le_5372 : ρ ≤ 3 * Θ := by
    rw [hρ]; have : (r : ℝ) ≤ h_arg_11094 := hrn.trans hn
    linarith
  have hX := mul_le_mul hP rea_104 (by linarith) (by positivity)
  have h_le_1585 : complex_matrix_function_condition ≤ K := (le_abs_self complex_matrix_function_condition).trans h_loc_15807
  refine ⟨?_, ?_, h_le_5827, h_le_5372⟩
  · have e1 : complex_matrix_function_condition * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + complex_matrix_function_condition * Real.sqrt (rr + 1) * (o + 1) =
        complex_matrix_function_condition * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1)) := by ring
    rw [e1]
    have h0 : 0 ≤ (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1) := by
      positivity
    calc complex_matrix_function_condition * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1))
        ≤ K * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1)) :=
          mul_le_mul_of_nonneg_right h_le_1585 h0
      _ ≤ K * (4 * Θ ^ 3 * (2 * Θ) + 4 * Θ) := by gcongr
      _ ≤ 12 * K * Θ ^ 4 := by nlinarith [pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ Θ) (by norm_num : 1 ≤ 4)]
  · have e1 : complex_matrix_function_condition * ρ * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) =
        complex_matrix_function_condition * (ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1))) := by ring
    rw [e1]
    have h0 : 0 ≤ ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1)) := by positivity
    have abv_100 : Θ ^ 7 ≤ T := (b.theta_pow_le_scale_2 (by norm_num)).trans b.scale_le_threshold
    calc complex_matrix_function_condition * (ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1)))
        ≤ K * (ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1))) := mul_le_mul_of_nonneg_right h_le_1585 h0
      _ ≤ Θ * (3 * Θ * (4 * Θ ^ 3 * (2 * Θ))) := by gcongr
      _ = 24 * Θ ^ 6 := by ring
      _ ≤ Θ ^ 7 := by nlinarith [pow_pos (by linarith : (0:ℝ) < Θ) 6]
      _ ≤ T := abv_100

theorem ceil_size_bounds {A ρ : ℝ} (h_le_5827 : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ) (hA : A ≤ 7 / 5 * h * ρ * (12 * K * Θ ^ 4) + 2) :
    (⌈A⌉₊ : ℝ) ≤ 7 / 5 * h * ρ * (12 * K * Θ ^ 4) + 3 ∧ (⌈A⌉₊ : ℝ) ≤ h * T := by
  have hh := b.one_le_height_2
  have hK := b.one_le_parameter_1
  have h_loc_14572 := b.index_le_theta
  have hΘ := b.hundred_le_theta
  have h1 : (⌈A⌉₊ : ℝ) ≤ 7 / 5 * h * ρ * (12 * K * Θ ^ 4) + 3 := by
    rcases le_or_gt A 0 with h_ne_zero_861 | h_ne_zero_861
    · rw [Nat.ceil_eq_zero.mpr h_ne_zero_861]; push_cast
      have h0 : 0 ≤ h * ρ * (K * Θ ^ 4) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by positivity))
      nlinarith
    · linarith [Nat.ceil_lt_add_one h_ne_zero_861.le]
  refine ⟨h1, h1.trans ?_⟩
  have h7 : Θ ^ 7 ≤ T := (b.theta_pow_le_scale_2 (by norm_num)).trans b.scale_le_threshold
  have h2 : 7 / 5 * ρ * (12 * K * Θ ^ 4) + 3 ≤ Θ ^ 7 := by
    have : 7 / 5 * ρ * (12 * K * Θ ^ 4) ≤ 7 / 5 * (3 * Θ) * (12 * Θ * Θ ^ 4) := by gcongr
    have h_loc_14860 : Θ ^ 7 = Θ * Θ ^ 6 := by ring
    have abv_100 : 1 ≤ Θ ^ 6 := one_le_pow₀ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hΘ (by positivity : (0:ℝ) ≤ Θ ^ 6)]
  nlinarith [mul_le_mul_of_nonneg_left (h2.trans h7) (by linarith : (0:ℝ) ≤ h)]

end Base

namespace Base

variable {T h Y h_arg_11094 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y h_arg_11094 Θ η s c K n)
include b

theorem weighted_quadratic_error_le {ρ rr D : ℝ} (h_le_5827 : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ) (h_lt_1281 : 0 ≤ rr) (h_loc_5812 : rr ≤ h_arg_11094) (hD0 : 0 ≤ D)
    (hD : D ≤ h * Θ) : ρ * (rr + 1) ^ 2 * D ≤ h * T ^ 2 / 10 ^ 10 := by
  have hΘ := b.hundred_le_theta
  have h_le_881 := b.theta_lower_bound
  have hh := b.one_le_height_2
  have rea_104 : rr + 1 ≤ 2 * Θ := by linarith [b.hundred_le]
  have h1 : ρ * (rr + 1) ^ 2 ≤ 12 * Θ ^ 3 := by
    calc ρ * (rr + 1) ^ 2 ≤ (3 * Θ) * (2 * Θ) ^ 2 := by gcongr
      _ = 12 * Θ ^ 3 := by ring
  have hlo_156 : Θ ^ 10 ≤ T := (b.theta_pow_le_scale_2 (by norm_num)).trans b.scale_le_threshold
  have abv_100 : (10 : ℝ) ^ 10 * 12 ≤ Θ ^ 6 := by
    calc (10 : ℝ) ^ 10 * 12 ≤ 100 ^ 6 := by norm_num
      _ ≤ Θ ^ 6 := by gcongr
  have h2 : 12 * Θ ^ 4 * 10 ^ 10 ≤ T ^ 2 := by
    have e : Θ ^ 10 = Θ ^ 4 * Θ ^ 6 := by ring
    have h3 : Θ ^ 10 * Θ ^ 10 ≤ T * T := mul_le_mul hlo_156 hlo_156 (by positivity) (by linarith [b.hundred_le_thirtieth_power])
    have h4 : 12 * Θ ^ 4 * 10 ^ 10 ≤ Θ ^ 10 := by
      rw [e]; nlinarith [pow_pos (by linarith : (0:ℝ) < Θ) 4]
    have h5 : Θ ^ 10 ≤ Θ ^ 10 * Θ ^ 10 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
    nlinarith
  have h0 : 0 ≤ ρ * (rr + 1) ^ 2 := by positivity
  calc ρ * (rr + 1) ^ 2 * D ≤ 12 * Θ ^ 3 * (h * Θ) := mul_le_mul h1 hD hD0 (by positivity)
    _ = h * (12 * Θ ^ 4 * 10 ^ 10) / 10 ^ 10 := by ring
    _ ≤ h * T ^ 2 / 10 ^ 10 := by gcongr

theorem exists_valuation_unit_family {z : ℝ} (hz : z ≤ h_arg_11094) :
    z ≤ T ^ (1 / 1000 : ℝ) ∧ z + 2 * (n : ℝ) * Real.log 2 ≤ T ^ (1 / 1000 : ℝ) := by
  rw [b.scale_rpow_eq_pow]
  have hn := b.scale_error_le_fourth_pow
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlo_200 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hΘ := b.hundred_le_theta
  have h_le_881 := b.theta_lower_bound
  have h2 : Θ ^ 2 ≤ s := b.theta_pow_le_scale_2 (by norm_num)
  have h_loc_18083 : s ≤ s ^ 100 := b.le_pow_of_one_le (by norm_num)
  have hn2 : 2 * (n : ℝ) * Real.log 2 ≤ 2 * h_arg_11094 := by
    have := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 2 * n)
    linarith
  constructor <;> nlinarith

theorem rpow_le_two_pow {C : ℝ} {E : ℕ} (hC : |C| ≤ K) (hE : 2 * n ≤ E) : T ^ C ≤ (2 : ℝ) ^ E := by
  refine b.pow_le_two_pow_of_log_le ?_
  have hl : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hle_121 : (2 * n : ℝ) ≤ E := by exact_mod_cast hE
  have h1 : C * Real.log T ≤ K * Real.log T :=
    mul_le_mul_of_nonneg_right ((le_abs_self C).trans hC) (by linarith [b.one_le_log_scale])
  have h2 := mul_le_mul hle_121 hl (by norm_num) (by positivity)
  linarith [b.mul_log_le_index]

theorem mul_le_small_rpow_1 {M' z : ℝ} (h_ne_zero_979 : 0 ≤ M') (hM' : M' ≤ Θ) (h_loc_8439 : 0 ≤ z) (hz : z ≤ h_arg_11094) :
    M' * z ≤ T ^ (1 / 1000 : ℝ) ∧ M' * z ≤ T ^ (1 / 2000 : ℝ) := by
  rw [b.scale_rpow_eq_pow, b.scale_rpow_eq_pow_2]
  have h1 : M' * z ≤ Θ * Θ := mul_le_mul hM' (hz.trans b.theta_lower_bound) h_loc_8439 (by linarith [b.hundred_le_theta])
  have h2 : Θ ^ 2 ≤ s := b.theta_pow_le_scale_2 (by norm_num)
  have e : Θ ^ 2 = Θ * Θ := by ring
  exact ⟨by nlinarith [b.le_pow_of_one_le (k := 100) (by norm_num)], by nlinarith [b.le_pow_of_one_le (k := 50) (by norm_num)]⟩

end Base

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.RealLogarithm_3
