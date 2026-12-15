module
public import P.LocalComponentLifting_M51577

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125.Field.Quantitative_1.subspace_bound_condition.RealLogBounds
open com_125

theorem lex_product_le {T h τ : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T) (h_le_4907 : 0 ≤ τ) (hτ : τ ≤ (T ^ 1000)⁻¹) :
    int_to_lex_product τ h ≤ 2 * (T ^ 375)⁻¹ := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have h_loc_18580 : 0 < T := by linarith
  have h1 : τ ^ ((3 : ℝ) / 4) ≤ (T ^ 750)⁻¹ := by
    calc τ ^ ((3 : ℝ) / 4) ≤ ((T ^ 1000)⁻¹) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h_le_4907 hτ (by norm_num)
      _ = (T ^ 750)⁻¹ := by
          rw [Real.inv_rpow (pow_pos h_loc_18580 1000).le, ← Real.rpow_natCast, ← Real.rpow_mul h_loc_18580.le,
            ← Real.rpow_natCast T 750]
          norm_num
  have h2 : τ * h ≤ (T ^ 750)⁻¹ := by
    calc τ * h ≤ (T ^ 1000)⁻¹ * T := mul_le_mul hτ hh h0 (inv_nonneg.mpr (pow_pos h_loc_18580 1000).le)
      _ ≤ (T ^ 750)⁻¹ := by
          rw [inv_mul_le_iff₀ (pow_pos h_loc_18580 1000)]
          have e : T ^ 1000 * (T ^ 750)⁻¹ = T ^ 250 := by
            rw [show T ^ 1000 = T ^ 250 * T ^ 750 by ring, mul_assoc,
              mul_inv_cancel₀ (pow_pos h_loc_18580 750).ne', mul_one]
          rw [e]
          exact le_self_pow₀ pol_110 (by norm_num)
  have h3 : (2 * (T ^ 375)⁻¹) ^ 2 = 4 * (T ^ 750)⁻¹ := by
    rw [mul_pow, inv_pow, ← pow_mul]
    norm_num
  have h4 : 0 ≤ 2 * (T ^ 375)⁻¹ := by
    have := (pow_pos h_loc_18580 375).le
    positivity
  unfold int_to_lex_product
  calc Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * h) ≤ Real.sqrt ((2 * (T ^ 375)⁻¹) ^ 2) :=
        Real.sqrt_le_sqrt (by rw [h3]; linarith)
    _ = 2 * (T ^ 375)⁻¹ := Real.sqrt_sq h4

theorem log_one_add_le_sq_3 {measure_eq_2 T β P u : ℝ} (h_loc_13560 : 100 ≤ measure_eq_2) (hT : T = measure_eq_2 ^ 30) (hβ : 1 ≤ β)
    (h_le_2928 : Real.log β ≤ T) (hP : 1 ≤ P) (h_le_7061 : P ≤ measure_eq_2) (hu0 : 0 ≤ u) (hu : u ≤ 8 * P * β * T ^ 2) :
    Real.log (1 + u) ≤ T ^ 2 := by
  have pol_110 : (1 : ℝ) ≤ measure_eq_2 := by linarith
  have h_lt_334 : 0 < measure_eq_2 := by linarith
  have h_ne_zero_1056 : 0 < β := by linarith
  have h_le_5166 : measure_eq_2 ≤ T := by rw [hT]; exact le_self_pow₀ pol_110 (by norm_num)
  have adj_101 : 0 < T := by linarith
  have polynomial_relation_iff : 1 ≤ T ^ 2 := one_le_pow₀ (by linarith)
  have hX : 1 ≤ measure_eq_2 * β * T ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le pol_110 hβ) polynomial_relation_iff
  have hu' : u ≤ 8 * (measure_eq_2 * β * T ^ 2) := by
    calc u ≤ 8 * P * β * T ^ 2 := hu
      _ ≤ 8 * measure_eq_2 * β * T ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_1056.le) (sq_nonneg T)
      _ = 8 * (measure_eq_2 * β * T ^ 2) := by ring
  have hle : 1 + u ≤ 16 * measure_eq_2 * β * T ^ 2 := by linarith
  have exh_100 : Real.log (1 + u) ≤ Real.log (16 * measure_eq_2 * β * T ^ 2) :=
    Real.log_le_log (by linarith) hle
  have e : Real.log (16 * measure_eq_2 * β * T ^ 2) = Real.log (16 * measure_eq_2) + Real.log β + 2 * Real.log T := by
    rw [Real.log_mul (mul_pos (mul_pos (by norm_num) h_lt_334) h_ne_zero_1056).ne' (pow_pos adj_101 2).ne',
      Real.log_mul (mul_pos (by norm_num) h_lt_334).ne' h_ne_zero_1056.ne', Real.log_pow]
    push_cast
    ring
  have a1 : Real.log (16 * measure_eq_2) ≤ 16 * T := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 * measure_eq_2 by linarith)
    linarith
  have a2 : Real.log T ≤ T := by
    have := Real.log_le_sub_one_of_pos adj_101
    linarith
  have a3 : 19 * T ≤ T ^ 2 := by nlinarith
  linarith

theorem log_scaled_square_bounds {measure_eq_2 T β : ℝ} (h_loc_13560 : 100 ≤ measure_eq_2) (hT : T = measure_eq_2 ^ 30) (hβ : 1 ≤ β) :
    0 ≤ Real.log (8 * β * T ^ 2) ∧ Real.log (8 * β * T ^ 2) ≤ Real.log (β * measure_eq_2 ^ 61) := by
  have pol_110 : (1 : ℝ) ≤ measure_eq_2 := by linarith
  have polynomial_relation_iff : T ^ 2 = measure_eq_2 ^ 60 := by rw [hT]; ring
  have hY : 1 ≤ β * measure_eq_2 ^ 60 := one_le_mul_of_one_le_of_one_le hβ (one_le_pow₀ pol_110)
  have hA : 1 ≤ 8 * β * T ^ 2 := by rw [polynomial_relation_iff]; linarith
  refine ⟨Real.log_nonneg hA, Real.log_le_log (by linarith) ?_⟩
  have k := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ measure_eq_2 by linarith) (le_trans zero_le_one hY)
  rw [polynomial_relation_iff]
  linarith

theorem log_parameter_bound {measure_eq_2 T β τ d P u Γ q q' : ℝ} {c : ℕ} (h_loc_13560 : 100 ≤ measure_eq_2) (hT : T = measure_eq_2 ^ 30) (hc : 1000 ≤ c)
    (h_loc_22088 : T ^ c ≤ β) (hτ : β⁻¹ ≤ τ) (has_matrix_derivative_at_ratio : 0 ≤ d) (hd : d ≤ measure_eq_2) (hP : 1 ≤ P) (h_le_7061 : P ≤ measure_eq_2) (hu0 : 0 ≤ u)
    (hu : u ≤ 8 * P * β * T ^ 2) (hΓ : (β * measure_eq_2) ^ 3 ≤ Γ) (hq' : 0 ≤ q') (hq : q' * Γ ≤ q) :
    d * u * q' / q ≤ τ / 4 ∧ d * u * q' / q ≤ (measure_eq_2 ^ 1000)⁻¹ := by
  have pol_110 : (1 : ℝ) ≤ measure_eq_2 := by linarith
  have h_lt_334 : 0 < measure_eq_2 := by linarith
  have h_loc_10516 : measure_eq_2 ≤ T := by rw [hT]; exact le_self_pow₀ pol_110 (by norm_num)
  have h_le_8034 : (1 : ℝ) ≤ T := by linarith
  have adj_101 : 0 < T := by linarith
  have h_le_5762 : T ^ 1000 ≤ β := le_trans (pow_le_pow_right₀ h_le_8034 hc) h_loc_22088
  have h_le_1699 : 1 ≤ β := le_trans (one_le_pow₀ h_le_8034) h_le_5762
  have h_ne_zero_1056 : 0 < β := by linarith
  have h_le_6979 : 0 < Γ := lt_of_lt_of_le (pow_pos (mul_pos h_ne_zero_1056 h_lt_334) 3) hΓ
  have hu' : u ≤ 8 * measure_eq_2 * β * T ^ 2 :=
    le_trans hu (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_1056.le) (sq_nonneg T))
  have hdu : d * u / Γ ≤ 8 * T ^ 2 / β ^ 2 := by
    rw [div_le_div_iff₀ h_le_6979 (pow_pos h_ne_zero_1056 2)]
    calc d * u * β ^ 2 ≤ measure_eq_2 * (8 * measure_eq_2 * β * T ^ 2) * β ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hd hu' hu0 h_lt_334.le) (sq_nonneg β)
      _ = 8 * T ^ 2 * (β ^ 3 * measure_eq_2 ^ 2) := by ring
      _ ≤ 8 * T ^ 2 * (β ^ 3 * measure_eq_2 ^ 3) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num)) (pow_pos h_ne_zero_1056 3).le)
            (by positivity)
      _ = 8 * T ^ 2 * (β * measure_eq_2) ^ 3 := by ring
      _ ≤ 8 * T ^ 2 * Γ := mul_le_mul_of_nonneg_left hΓ (by positivity)
  have hB : d * u * q' / q ≤ 8 * T ^ 2 / β ^ 2 := by
    rcases eq_or_lt_of_le hq' with h | h
    · rw [← h, mul_zero, zero_div]
      positivity
    · have tan_101 : 0 < q' * Γ := mul_pos h h_le_6979
      calc d * u * q' / q ≤ d * u * q' / (q' * Γ) :=
            div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg has_matrix_derivative_at_ratio hu0) hq') tan_101 hq
        _ = d * u / Γ := by rw [mul_comm q' Γ, mul_div_mul_right _ _ h.ne']
        _ ≤ 8 * T ^ 2 / β ^ 2 := hdu
  have h32 : 32 * T ^ 2 ≤ β := by
    calc 32 * T ^ 2 ≤ T ^ 998 * T ^ 2 :=
          mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_self_pow₀ h_le_8034 (by norm_num)))
            (sq_nonneg T)
      _ = T ^ 1000 := by ring
      _ ≤ β := h_le_5762
  have c1 : 8 * T ^ 2 / β ^ 2 ≤ τ / 4 := by
    calc 8 * T ^ 2 / β ^ 2 ≤ 1 / (4 * β) := by
          rw [div_le_div_iff₀ (pow_pos h_ne_zero_1056 2) (by linarith)]
          have := mul_le_mul_of_nonneg_right h32 h_ne_zero_1056.le
          linarith
      _ = β⁻¹ / 4 := by ring
      _ ≤ τ / 4 := by linarith
  have h_loc_9582 : 8 * T ^ 2 * measure_eq_2 ^ 1000 ≤ T ^ 1000 := by
    have a : T ^ 34 = measure_eq_2 ^ 1000 * measure_eq_2 ^ 20 := by rw [hT]; ring
    have b : 8 ≤ measure_eq_2 ^ 20 := le_trans (by linarith) (le_self_pow₀ pol_110 (by norm_num))
    have c : T ^ 34 ≤ T ^ 998 := pow_le_pow_right₀ h_le_8034 (by norm_num)
    have k := mul_le_mul_of_nonneg_left b (pow_pos h_lt_334 1000).le
    have h_loc_15802 : 8 * measure_eq_2 ^ 1000 ≤ T ^ 998 := by linarith
    calc 8 * T ^ 2 * measure_eq_2 ^ 1000 = T ^ 2 * (8 * measure_eq_2 ^ 1000) := by ring
      _ ≤ T ^ 2 * T ^ 998 := mul_le_mul_of_nonneg_left h_loc_15802 (sq_nonneg T)
      _ = T ^ 1000 := by ring
  have c2 : 8 * T ^ 2 / β ^ 2 ≤ (measure_eq_2 ^ 1000)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (pow_pos h_ne_zero_1056 2) (pow_pos h_lt_334 1000)]
    have := le_self_pow₀ h_le_1699 (show (2 : ℕ) ≠ 0 by norm_num)
    linarith
  exact ⟨le_trans hB c1, le_trans hB c2⟩

end com_125.Field.Quantitative_1.subspace_bound_condition.RealLogBounds
