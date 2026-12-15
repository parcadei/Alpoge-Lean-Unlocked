module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.RealLogarithm_3

structure Base (T h Y h_arg_11094 Θ η s c K : ℝ) (n : ℕ) : Prop where
  hundred_le_thirtieth_power : 100 ≤ T
  scale_eq_rpow : s = T ^ (1 / 100000 : ℝ)
  scale_pow_le_2 : T ^ 100 ≤ h
  height_mul_time_le : h * T ≤ Y
  hundred_le : 100 ≤ h_arg_11094
  theta_lower_bound : h_arg_11094 ≤ Θ
  theta_pow_le_size : Θ ^ 100 ≤ s
  cn : c * Real.log (h * T) ≤ n
  log_growth_bound_1 : n * Real.log Y ≤ h_arg_11094
  quadratic_le_constant : 4 * K ^ 2 + 100 ≤ c
  one_le_parameter_1 : 1 ≤ K
  measure_eq_of_bound : 2 ≤ n
  inv_sq_pos : 0 < η
  eta_mul_pow_le_one : η * h_arg_11094 ^ 100 ≤ 1
  inv_sqrt_le_eta : T ^ (-(1 / 2 : ℝ)) ≤ η

namespace Base

variable {T h Y h_arg_11094 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y h_arg_11094 Θ η s c K n)
include b

theorem scale_pos : 0 < T := by linarith [b.hundred_le_thirtieth_power]

theorem one_le_height_2 : 1 ≤ h := by
  have := b.hundred_le_thirtieth_power
  have h1 : (1 : ℝ) ≤ T ^ 100 := one_le_pow₀ (by linarith)
  linarith [b.scale_pow_le_2]

theorem scale_le_height : T ≤ h :=
  le_trans (le_self_pow₀ (by linarith [b.hundred_le_thirtieth_power]) (by norm_num)) b.scale_pow_le_2

theorem one_le_log_scale : 1 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le b.scale_pos]; linarith [Real.exp_one_lt_d9, b.hundred_le_thirtieth_power]

theorem scale_product_pos_1 : 0 < h * T := mul_pos (by linarith [b.one_le_height_2]) b.scale_pos

theorem scaled_log_sq_le : Real.log T ≤ Real.log (h * T) :=
  Real.log_le_log b.scale_pos (by nlinarith [b.one_le_height_2, b.hundred_le_thirtieth_power])

theorem log_le_log_mul_right : Real.log h ≤ Real.log (h * T) :=
  Real.log_le_log (by linarith [b.one_le_height_2]) (by nlinarith [b.one_le_height_2, b.hundred_le_thirtieth_power])

theorem log_mul_le_log : Real.log (h * T) ≤ Real.log Y := Real.log_le_log b.scale_product_pos_1 b.height_mul_time_le

theorem index_le_exponent : K ≤ c := by nlinarith [b.quadratic_le_constant, b.one_le_parameter_1]

theorem hundred_le_constant : 100 ≤ c := by nlinarith [b.quadratic_le_constant]

theorem mul_log_scale_le_length : c * Real.log T ≤ n :=
  le_trans (mul_le_mul_of_nonneg_left b.scaled_log_sq_le (by linarith [b.hundred_le_constant])) b.cn

theorem scale_error_le_fourth_pow : (n : ℝ) ≤ h_arg_11094 := by
  have h1 : 1 ≤ Real.log Y := le_trans b.one_le_log_scale (b.scaled_log_sq_le.trans b.log_mul_le_log)
  nlinarith [b.log_growth_bound_1, mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)]

theorem log_mul_le_index : Real.log (h * T) ≤ n := by
  have h1 : 1 ≤ Real.log (h * T) := b.one_le_log_scale.trans b.scaled_log_sq_le
  nlinarith [b.cn, b.hundred_le_constant, mul_le_mul_of_nonneg_right b.hundred_le_constant (by linarith : (0 : ℝ) ≤ Real.log (h * T))]

theorem truncated_cubic_coefficient_le : c ≤ h_arg_11094 := by
  have h1 : 1 ≤ Real.log (h * T) := b.one_le_log_scale.trans b.scaled_log_sq_le
  nlinarith [b.cn, b.scale_error_le_fourth_pow, mul_le_mul_of_nonneg_left h1 (by linarith [b.hundred_le_constant] : (0 : ℝ) ≤ c)]

theorem hundred_mul_log_le_index : 100 * Real.log T ≤ n := by
  nlinarith [b.mul_log_scale_le_length, mul_le_mul_of_nonneg_right b.hundred_le_constant (by linarith [b.one_le_log_scale] : (0 : ℝ) ≤ Real.log T)]

theorem mul_log_le_index : K * Real.log T ≤ n :=
  le_trans (mul_le_mul_of_nonneg_right b.index_le_exponent (by linarith [b.one_le_log_scale])) b.mul_log_scale_le_length

theorem log_scale_le_bound : Real.log T ≤ h_arg_11094 := by nlinarith [b.hundred_mul_log_le_index, b.scale_error_le_fourth_pow, b.one_le_log_scale]

theorem log_height_mul_scale_le_bound : Real.log (h * T) ≤ h_arg_11094 := b.log_mul_le_index.trans b.scale_error_le_fourth_pow

theorem hundred_le_theta : 100 ≤ Θ := le_trans b.hundred_le b.theta_lower_bound

theorem theta_pow_le_scale_2 {k : ℕ} (hk : k ≤ 100) : Θ ^ k ≤ s :=
  le_trans (pow_le_pow_right₀ (by linarith [b.hundred_le_theta]) hk) b.theta_pow_le_size

theorem hundred_le_scale_2 : 100 ≤ s := le_trans b.hundred_le_theta ((pow_one Θ).symm.le.trans (b.theta_pow_le_scale_2 (by norm_num)))

theorem local_growth_norm_rpow (k : ℕ) : s ^ k = T ^ ((k : ℝ) * (1 / 100000)) := by
  rw [b.scale_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul b.scale_pos.le, mul_comm]

theorem hundred_mul_le_pow {k : ℕ} (hk : 2 ≤ k) : 100 * s ≤ s ^ k := by
  have := b.hundred_le_scale_2
  calc 100 * s ≤ s * s := by nlinarith
    _ = s ^ 2 := by ring
    _ ≤ s ^ k := pow_le_pow_right₀ (by linarith) hk

theorem le_pow_of_one_le {k : ℕ} (hk : 1 ≤ k) : s ≤ s ^ k := le_self_pow₀ (by linarith [b.hundred_le_scale_2]) (by omega)

theorem invariant_pair_iterate_eq : T = s ^ 100000 := by rw [b.local_growth_norm_rpow]; norm_num

theorem scale_le_threshold : s ≤ T := by rw [b.invariant_pair_iterate_eq]; exact b.le_pow_of_one_le (by norm_num)

theorem pow_le_two_pow_of_log_le {a : ℝ} {m : ℕ} (ha : a * Real.log T ≤ m * Real.log 2) : T ^ a ≤ (2 : ℝ) ^ m := by
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos b.scale_pos a) (by positivity), Real.log_rpow b.scale_pos,
    Real.log_pow]
  exact ha

theorem pow_le_dyadic_bound {k : ℕ} (hk : (k : ℝ) ≤ c) : T ^ k ≤ (2 : ℝ) ^ (2 * n) := by
  rw [← Real.rpow_natCast]
  refine b.pow_le_two_pow_of_log_le ?_
  have hl : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  push_cast
  nlinarith [b.mul_log_scale_le_length, mul_le_mul_of_nonneg_right hk (by linarith [b.one_le_log_scale] : (0 : ℝ) ≤ Real.log T),
    mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 2 * n)]

end Base

namespace Base

variable {T h Y h_arg_11094 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y h_arg_11094 Θ η s c K n)
include b

theorem index_le_theta : K ≤ Θ := b.index_le_exponent.trans (b.truncated_cubic_coefficient_le.trans b.theta_lower_bound)

theorem scale_neg_half_eq_inv : T ^ (-(1 / 2 : ℝ)) = (s ^ 50000)⁻¹ := by
  rw [Real.rpow_neg b.scale_pos.le, b.local_growth_norm_rpow]; norm_num

theorem inv_pow_le_sqrt_eta : (s ^ 25000)⁻¹ ≤ Real.sqrt η := by
  have h1 : ((s ^ 25000)⁻¹) ^ 2 ≤ η := by
    have := b.inv_sqrt_le_eta
    rw [b.scale_neg_half_eq_inv] at this
    calc ((s ^ 25000)⁻¹) ^ 2 = (s ^ 50000)⁻¹ := by rw [inv_pow, ← pow_mul]
      _ ≤ η := this
  calc (s ^ 25000)⁻¹ = Real.sqrt (((s ^ 25000)⁻¹) ^ 2) := by
        rw [Real.sqrt_sq (by have := b.hundred_le_scale_2; positivity)]
    _ ≤ Real.sqrt η := Real.sqrt_le_sqrt h1

theorem eta_le_one_1 : η ≤ 1 := by
  have h1 : (1 : ℝ) ≤ h_arg_11094 ^ 100 := one_le_pow₀ (by linarith [b.hundred_le])
  nlinarith [b.eta_mul_pow_le_one, b.inv_sq_pos]

theorem eta_le_sqrt : η ≤ Real.sqrt η := by
  have h := b.eta_le_one_1
  have h0 := b.inv_sq_pos
  calc η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt h0.le).symm
    _ ≤ Real.sqrt η * 1 := by
        gcongr
        exact Real.sqrt_le_one.mpr h
    _ = Real.sqrt η := mul_one _

theorem inverse_sqrt_error_bound {x : ℝ} (hx : x ≤ K * Θ ^ 2) : x * T ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt η / 100 := by
  rw [b.scale_neg_half_eq_inv]
  have hs := b.hundred_le_scale_2
  have hΘ := b.hundred_le_theta
  have hK := b.index_le_theta
  have h1 : 100 * (K * Θ ^ 2) ≤ s ^ 25000 := by
    calc 100 * (K * Θ ^ 2) ≤ Θ * (Θ * Θ ^ 2) := by
          have hK0 : 0 ≤ K := by linarith [b.one_le_parameter_1]
          have h2 : 0 ≤ Θ ^ 2 := sq_nonneg _
          nlinarith [mul_le_mul_of_nonneg_right hK h2, mul_nonneg hK0 h2]
      _ = Θ ^ 4 := by ring
      _ ≤ s := b.theta_pow_le_scale_2 (by norm_num)
      _ ≤ s ^ 25000 := b.le_pow_of_one_le (by norm_num)
  have hpos : 0 < s ^ 25000 := by positivity
  have e : (s ^ 50000)⁻¹ = (s ^ 25000)⁻¹ * (s ^ 25000)⁻¹ := by
    rw [← mul_inv, ← pow_add]
  rw [e]
  have hsq := b.inv_pow_le_sqrt_eta
  have hinv : 0 ≤ (s ^ 25000)⁻¹ := by positivity
  by_cases hx0 : x ≤ 0
  · have : x * ((s ^ 25000)⁻¹ * (s ^ 25000)⁻¹) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx0 (by positivity)
    have : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
    linarith
  push_neg at hx0
  have h2 : x * (s ^ 25000)⁻¹ ≤ 1 / 100 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]; linarith
  calc x * ((s ^ 25000)⁻¹ * (s ^ 25000)⁻¹) = (x * (s ^ 25000)⁻¹) * (s ^ 25000)⁻¹ := by ring
    _ ≤ (1 / 100) * Real.sqrt η := by gcongr
    _ = Real.sqrt η / 100 := by ring

theorem scaled_error_le_sqrt_div : K * η * h_arg_11094 ≤ Real.sqrt η / 100 := by
  have h0 := b.inv_sq_pos
  have h_mem_2028 := b.hundred_le
  have hK : K ≤ h_arg_11094 := b.index_le_exponent.trans b.truncated_cubic_coefficient_le
  have hq : Real.sqrt η * h_arg_11094 ^ 50 ≤ 1 := by
    have h1 : (Real.sqrt η * h_arg_11094 ^ 50) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt h0.le, ← pow_mul]; exact b.eta_mul_pow_le_one
    nlinarith [sq_nonneg (Real.sqrt η * h_arg_11094 ^ 50 - 1), Real.sqrt_nonneg η, pow_pos (by linarith : (0:ℝ) < h_arg_11094) 50]
  have h3 : 100 * K * h_arg_11094 ≤ h_arg_11094 ^ 50 := by
    calc 100 * K * h_arg_11094 ≤ h_arg_11094 * h_arg_11094 * h_arg_11094 := by
          have hK0 : 0 ≤ K := by linarith [b.one_le_parameter_1]
          nlinarith [mul_le_mul h_mem_2028 hK (by linarith) (by linarith)]
      _ = h_arg_11094 ^ 3 := by ring
      _ ≤ h_arg_11094 ^ 50 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hsq : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have e : η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt h0.le).symm
  have h4 : 100 * K * h_arg_11094 * Real.sqrt η ≤ 1 := by nlinarith
  calc K * η * h_arg_11094 = (100 * K * h_arg_11094 * Real.sqrt η) * Real.sqrt η / 100 := by linear_combination (K * h_arg_11094) * e
    _ ≤ 1 * Real.sqrt η / 100 := by gcongr
    _ = Real.sqrt η / 100 := by ring

theorem mul_error_le_sqrt {field_condition_of_matrix_valuation e : ℝ} (h_loc_102 : Θ ^ 100 * field_condition_of_matrix_valuation ≤ η) (he : e ≤ field_condition_of_matrix_valuation) (he0 : 0 ≤ e) : K * e ≤ Real.sqrt η / 100 := by
  have hK := b.index_le_theta
  have hΘ := b.hundred_le_theta
  have h1 : 100 * K ≤ Θ ^ 100 := by
    calc 100 * K ≤ Θ * Θ := by nlinarith [b.one_le_parameter_1]
      _ = Θ ^ 2 := by ring
      _ ≤ Θ ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2 : 100 * K * e ≤ η := by
    calc 100 * K * e ≤ Θ ^ 100 * field_condition_of_matrix_valuation := mul_le_mul h1 he he0 (by positivity)
      _ ≤ η := h_loc_102
  linarith [b.eta_le_sqrt]

theorem inv_le_rpow_neg_half : T⁻¹ ≤ T ^ (-(1 / 2 : ℝ)) := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [b.hundred_le_thirtieth_power]) (by norm_num)

end Base

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.RealLogarithm_3
