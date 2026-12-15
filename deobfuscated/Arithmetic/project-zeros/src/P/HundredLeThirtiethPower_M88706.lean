module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace com_125.Field.Quantitative_1.subspace_bound_condition.LogarithmicBound

theorem hundred_le_thirtieth_power {measure_eq_2 : ℝ} (hT : 100 ≤ measure_eq_2) : 100 ≤ measure_eq_2 ^ 30 :=
  hT.trans (le_self_pow₀ (by linarith) (by norm_num))

theorem zpow_le_div_hundred {measure_eq_2 : ℝ} (hT : 100 ≤ measure_eq_2) {a b : ℤ} (hab : a + 1 ≤ b) : measure_eq_2 ^ a ≤ measure_eq_2 ^ b / 100 := by
  have h0 : 0 < measure_eq_2 := by linarith
  have h1 : measure_eq_2 ^ a = measure_eq_2 ^ b * measure_eq_2 ^ (a - b) := by rw [← zpow_add₀ h0.ne']; ring_nf
  have h2 : measure_eq_2 ^ (a - b) ≤ measure_eq_2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by linarith) (by omega)
  have h3 : measure_eq_2 ^ (-1 : ℤ) ≤ 1 / 100 := by
    rw [zpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hT
  have h4 : 0 ≤ measure_eq_2 ^ b := zpow_nonneg h0.le _
  rw [h1]; nlinarith

theorem zpow_thirtieth_pow (measure_eq_2 : ℝ) (n : ℤ) : (measure_eq_2 ^ 30) ^ n = measure_eq_2 ^ (30 * n) := by
  rw [← zpow_natCast, ← zpow_mul]; norm_num

theorem shifted_power_decay {measure_eq_2 x : ℝ} (hT : 100 ≤ measure_eq_2) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ measure_eq_2 ^ 6) :
    (x + 1) * (measure_eq_2 ^ 30) ^ (-8 : ℤ) ≤ measure_eq_2 ^ (-200 : ℤ) := by
  have h0 : 0 < measure_eq_2 := by linarith
  have hx3 : x ≤ measure_eq_2 ^ 3 := by
    by_contra h
    push_neg at h
    have : (measure_eq_2 ^ 3) ^ 2 < x ^ 2 := by
      exact pow_lt_pow_left₀ h (by positivity) (by norm_num)
    nlinarith
  have h4 : x + 1 ≤ measure_eq_2 ^ (4 : ℤ) := by
    have e : measure_eq_2 ^ 4 = measure_eq_2 ^ 3 * measure_eq_2 := pow_succ measure_eq_2 3
    have projection_eq_of_bracket_eq_zero : 1 ≤ measure_eq_2 ^ 3 := one_le_pow₀ (by linarith)
    have : measure_eq_2 ^ 3 + 1 ≤ measure_eq_2 ^ 4 := by rw [e]; nlinarith
    exact_mod_cast (show x + 1 ≤ measure_eq_2 ^ (4 : ℕ) by linarith)
  rw [zpow_thirtieth_pow]
  have h5 : measure_eq_2 ^ (4 : ℤ) * measure_eq_2 ^ (30 * -8 : ℤ) = measure_eq_2 ^ (-236 : ℤ) := by
    rw [← zpow_add₀ h0.ne']; norm_num
  have abv_100 := zpow_le_div_hundred hT (a := -236) (b := -200) (by norm_num)
  have h7 : 0 ≤ measure_eq_2 ^ (30 * -8 : ℤ) := zpow_nonneg h0.le _
  have h_loc_9582 : 0 ≤ measure_eq_2 ^ (-200 : ℤ) := zpow_nonneg h0.le _
  nlinarith

theorem valuation_le_one_of_integral_model {measure_eq_2 β : ℝ} (hT : 100 ≤ measure_eq_2) (hβ : 0 ≤ β) :
    20 * β * (measure_eq_2 ^ 30) ^ (-20 : ℤ) ≤ β * measure_eq_2 ^ (-140 : ℤ) := by
  have h0 : 0 < measure_eq_2 := by linarith
  rw [zpow_thirtieth_pow, show (30 : ℤ) * -20 = -600 by norm_num]
  have h1 := zpow_le_div_hundred hT (a := -600) (b := -140) (by norm_num)
  have h2 : 0 ≤ measure_eq_2 ^ (-140 : ℤ) := zpow_nonneg h0.le _
  have h3 := mul_le_mul_of_nonneg_left h1 hβ
  have h4 := mul_nonneg hβ h2
  nlinarith

theorem log_parameter_estimate {measure_eq_2 β t x : ℝ} (hT : 100 ≤ measure_eq_2) (exc_101 : 0 ≤ t) (ht : t ≤ β) (hx0 : 0 ≤ x)
    (hx : x ^ 2 ≤ measure_eq_2 ^ 6) : t * (x + 1) * (measure_eq_2 ^ 30) ^ (-8 : ℤ) ≤ β * measure_eq_2 ^ (-140 : ℤ) := by
  have h0 : 0 < measure_eq_2 := by linarith
  have h1 := shifted_power_decay hT hx0 hx
  have h2 := zpow_le_div_hundred hT (a := -200) (b := -140) (by norm_num)
  have h3 : 0 ≤ measure_eq_2 ^ (-140 : ℤ) := zpow_nonneg h0.le _
  have h4 : 0 ≤ (x + 1) * (measure_eq_2 ^ 30) ^ (-8 : ℤ) := by positivity
  calc t * (x + 1) * (measure_eq_2 ^ 30) ^ (-8 : ℤ) = t * ((x + 1) * (measure_eq_2 ^ 30) ^ (-8 : ℤ)) := by ring
    _ ≤ β * measure_eq_2 ^ (-140 : ℤ) := by nlinarith

theorem neg_pow_mul_coordinate_le {measure_eq_2 β galois_integral_coordinate : ℝ} (hT : 100 ≤ measure_eq_2) (hβ : 0 ≤ β) (h_lt_1089 : 0 ≤ galois_integral_coordinate)
    (h_loc_20689 : galois_integral_coordinate ≤ β * measure_eq_2 ^ 2) : measure_eq_2 ^ (-40 : ℤ) * galois_integral_coordinate ≤ β := by
  have h0 : 0 < measure_eq_2 := by linarith
  have h1 : measure_eq_2 ^ (-40 : ℤ) * measure_eq_2 ^ (2 : ℤ) = measure_eq_2 ^ (-38 : ℤ) := by rw [← zpow_add₀ h0.ne']; norm_num
  have h2 : measure_eq_2 ^ (-38 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
  have h3 : 0 ≤ measure_eq_2 ^ (-40 : ℤ) := zpow_nonneg h0.le _
  have h4 : (measure_eq_2 ^ (2 : ℤ)) = measure_eq_2 ^ 2 := by norm_cast
  calc measure_eq_2 ^ (-40 : ℤ) * galois_integral_coordinate ≤ measure_eq_2 ^ (-40 : ℤ) * (β * measure_eq_2 ^ 2) := mul_le_mul_of_nonneg_left h_loc_20689 h3
    _ = β * (measure_eq_2 ^ (-40 : ℤ) * measure_eq_2 ^ (2 : ℤ)) := by rw [h4]; ring
    _ ≤ β := by rw [h1]; nlinarith

theorem log_one_add_le_sq_2 {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) : Real.log (1 + h) ≤ T ^ 2 := by
  have adj_101 : 0 < T := by linarith
  have h1 : 1 + h ≤ T ^ 63 := by
    have : T ^ 62 * 1 ≤ T ^ 62 * (T - 1) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have : 1 ≤ T ^ 62 := one_le_pow₀ (by linarith)
    nlinarith [pow_succ T 62]
  have h2 : Real.log (1 + h) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos adj_101
  push_cast at h2
  nlinarith

end com_125.Field.Quantitative_1.subspace_bound_condition.LogarithmicBound
