module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace com_125.complex_realization_condition

open Filter

theorem eventually_log_le_weighted_power {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) {d : ℕ} (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, ∀ Y₀ ζ : ℝ, x ^ A ≤ Y₀ → x ^ (-(A / (3 * d))) ≤ ζ →
      Real.log (2 * Y₀) ≤ ε * Y₀ * ζ ^ (d + 1) := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have h1 : ∀ᶠ Y : ℝ in atTop, Real.log Y ≤ ε / 2 * Y ^ ((1 : ℝ) / 3) := by
    have hb := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).bound hε2
    filter_upwards [hb, eventually_ge_atTop 1] with Y hY h_le_6454
    have hl : 0 ≤ Real.log Y := Real.log_nonneg h_le_6454
    have hp : 0 ≤ Y ^ ((1 : ℝ) / 3) := by positivity
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg hp] at hY
  have h2 : ∀ᶠ Y : ℝ in atTop, Real.log 2 ≤ ε / 2 * Y ^ ((1 : ℝ) / 3) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul_atTop hε2).eventually_ge_atTop _
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h1.and (h2.and (eventually_gt_atTop 0)))
  filter_upwards [(tendsto_rpow_atTop hA).eventually_ge_atTop T, eventually_ge_atTop 1]
    with x h_loc_6446 hx1 Y₀ ζ hY hζ
  obtain ⟨h_loc_2689, exc_100, h_mem_1528⟩ := hT Y₀ (h_loc_6446.trans hY)
  have hx0 : 0 ≤ x := by linarith
  have hxp : 0 < x := by linarith
  have exh_100 : Real.log (2 * Y₀) ≤ ε * Y₀ ^ ((1 : ℝ) / 3) := by
    rw [Real.log_mul two_ne_zero h_mem_1528.ne']
    linarith
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : -(2 * A / 3) ≤ -(A / (3 * d)) * ((d : ℝ) + 1) := by
    have e1 : A / (3 * d) * d = A / 3 := by field_simp
    have e2 : A / (3 * d) ≤ A / 3 :=
      div_le_div_of_nonneg_left hA.le (by norm_num) (by linarith)
    have spe_100 : -(A / (3 * d)) * ((d : ℝ) + 1) = -(A / (3 * d) * d) - A / (3 * d) := by ring
    rw [spe_100, e1]
    linarith
  have hz : x ^ (-(2 * A / 3)) ≤ ζ ^ (d + 1) := by
    have ten_101 : (x ^ (-(A / (3 * d)))) ^ (d + 1) ≤ ζ ^ (d + 1) := by gcongr
    have hrw : (x ^ (-(A / (3 * d)))) ^ (d + 1) = x ^ (-(A / (3 * d)) * ((d : ℝ) + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
      push_cast
      ring_nf
    rw [hrw] at ten_101
    exact (Real.rpow_le_rpow_of_exponent_le hx1 parabolic_lie_automorphism_exp_of_nilpotent_ad).trans ten_101
  have h_loc_14487 : Y₀ ^ ((1 : ℝ) / 3) ≤ Y₀ * x ^ (-(2 * A / 3)) := by
    have hxa : 0 < x ^ (2 * A / 3) := Real.rpow_pos_of_pos hxp _
    rw [Real.rpow_neg hx0, ← div_eq_mul_inv, le_div_iff₀ hxa]
    have finite_prime_condition_of_max_valuation_diff : x ^ (2 * A / 3) = (x ^ A) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_mul hx0]
      ring_nf
    have integral_polynomial_hypothesis_of_aux_conditions : (x ^ A) ^ ((2 : ℝ) / 3) ≤ Y₀ ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) hY (by norm_num)
    have eval_zero_combination_eq_sq : Y₀ ^ ((1 : ℝ) / 3) * Y₀ ^ ((2 : ℝ) / 3) = Y₀ := by
      rw [← Real.rpow_add h_mem_1528]
      norm_num
    have hc : 0 ≤ Y₀ ^ ((1 : ℝ) / 3) := by positivity
    calc Y₀ ^ ((1 : ℝ) / 3) * x ^ (2 * A / 3)
        ≤ Y₀ ^ ((1 : ℝ) / 3) * Y₀ ^ ((2 : ℝ) / 3) := by
          rw [finite_prime_condition_of_max_valuation_diff]; exact mul_le_mul_of_nonneg_left integral_polynomial_hypothesis_of_aux_conditions hc
      _ = Y₀ := eval_zero_combination_eq_sq
  calc Real.log (2 * Y₀) ≤ ε * Y₀ ^ ((1 : ℝ) / 3) := exh_100
    _ ≤ ε * (Y₀ * x ^ (-(2 * A / 3))) := mul_le_mul_of_nonneg_left h_loc_14487 hε.le
    _ ≤ ε * (Y₀ * ζ ^ (d + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz h_mem_1528.le) hε.le
    _ = ε * Y₀ * ζ ^ (d + 1) := by ring


end com_125.complex_realization_condition
