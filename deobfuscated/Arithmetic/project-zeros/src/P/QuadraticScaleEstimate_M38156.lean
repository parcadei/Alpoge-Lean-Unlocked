module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace com_125.Field.Quantitative_1.RealEmbeddings

theorem quadratic_scale_estimate_1 {T G e Λ R' N S K d c : ℝ} (hT : 100 ≤ T) (hle_120 : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T)
    (hΛ : (G / e) ^ 20 ≤ Λ) (hR' : 0 ≤ R') (h_le_7940 : R' ≤ 10 * T ^ 2 / e) (lie_103 : 0 ≤ N) (hN : N ≤ T)
    (hc0 : 0 ≤ c) (hc : c ≤ T) (has_matrix_derivative_at_ratio : 0 ≤ d) (hd : d ≤ T) (hS : S = G + R' + 2) (hK : K = e ^ 2 / (8 * S)) :
    1 / 10 + d * (G + c * (N + 1) + c * S * (2 * S / e)) / (K * Λ) < 1 := by
  have adj_101 : 0 < T := by linarith
  have hne_106 : 0 < G := by linarith
  have h_loc_6344 : e * T ≤ 1 := by rwa [le_div_iff₀ adj_101] at he1
  set Q := G / e with h_loc_22225
  have h_loc_5163 : G ≤ Q := by rw [h_loc_22225, le_div_iff₀ he]; nlinarith
  have h_mem_229 : T * T ≤ Q := by
    rw [h_loc_22225, le_div_iff₀ he]; nlinarith
  have h_le_8379 : 10 ^ 4 ≤ Q := by nlinarith
  have h_loc_3705 : 1 ≤ Q := by linarith
  have h_ne_zero_368 : 0 < Q := by linarith
  have h_loc_22122 : T ≤ Q := by nlinarith
  have h_loc_117 : 1 ≤ e * Q := by rw [h_loc_22225, mul_div_cancel₀ _ he.ne']; linarith
  have h_le_6068 : R' ≤ 10 * Q ^ 2 := by
    have h1 : 10 * T ^ 2 / e ≤ 10 * Q ^ 2 := by
      rw [div_le_iff₀ he]
      have : T ^ 2 ≤ Q * G := by nlinarith
      nlinarith
    linarith
  have hS0 : 0 < S := by rw [hS]; linarith
  have analytic_differentiability_3 : S ≤ 13 * Q ^ 2 := by rw [hS]; nlinarith
  have h3 : 1 / e ≤ Q := by rw [div_le_iff₀ he]; linarith
  have hS2 : S ^ 2 ≤ 169 * Q ^ 4 := by nlinarith
  have analytic_condition_12 : S * (2 * S / e) ≤ 338 * Q ^ 5 := by
    have h2 : S * (2 * S / e) = 2 * S ^ 2 * (1 / e) := by field_simp
    rw [h2]
    have : 0 ≤ 1 / e := by positivity
    have h4 : 2 * S ^ 2 * (1 / e) ≤ 2 * (169 * Q ^ 4) * Q := by gcongr
    nlinarith
  have h_le_6882 : 0 ≤ S * (2 * S / e) := by positivity
  have h_loc_13823 : Q ≤ Q ^ 5 := by
    calc Q = Q ^ 1 := (pow_one Q).symm
      _ ≤ Q ^ 5 := pow_le_pow_right₀ h_loc_3705 (by norm_num)
  have h_le_8704 : Q ^ 2 ≤ Q ^ 5 := pow_le_pow_right₀ h_loc_3705 (by norm_num)
  have hinner : G + c * (N + 1) + c * S * (2 * S / e) ≤ 400 * Q ^ 6 := by
    have hle_103 : c * (N + 1) ≤ Q * (Q + 1) := by
      apply mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h_mem_621 : c * S * (2 * S / e) ≤ Q * (338 * Q ^ 5) := by
      rw [mul_assoc]; exact mul_le_mul (by linarith) analytic_condition_12 h_le_6882 (by linarith)
    have abv_100 : Q * (338 * Q ^ 5) = 338 * Q ^ 6 := by ring
    have h_ne_zero_575 : Q * (Q + 1) = Q ^ 2 + Q := by ring
    have h_le_8817 : Q ^ 2 ≤ Q ^ 6 := pow_le_pow_right₀ h_loc_3705 (by norm_num)
    have h_loc_20251 : Q ≤ Q ^ 6 := by
      calc Q = Q ^ 1 := (pow_one Q).symm
        _ ≤ Q ^ 6 := pow_le_pow_right₀ h_loc_3705 (by norm_num)
    linarith
  have h_le_8655 : 0 ≤ G + c * (N + 1) + c * S * (2 * S / e) := by positivity
  have hnum : d * (G + c * (N + 1) + c * S * (2 * S / e)) ≤ 400 * Q ^ 7 := by
    have := mul_le_mul (show d ≤ Q by linarith) hinner h_le_8655 h_ne_zero_368.le
    have h7 : Q * (400 * Q ^ 6) = 400 * Q ^ 7 := by ring
    linarith
  have hK0 : 0 < K := by rw [hK]; positivity
  have hden : Q ^ 16 / 104 ≤ K * Λ := by
    have h_loc_20888 : Q ^ 20 ≤ Λ := hΛ
    have h_le_4909 : 1 / (104 * Q ^ 4) ≤ K := by
      rw [hK, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 1 ≤ e ^ 2 * Q ^ 2 := by
        calc (1 : ℝ) ≤ (e * Q) ^ 2 := one_le_pow₀ h_loc_117
          _ = e ^ 2 * Q ^ 2 := by ring
      linarith only [mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 104 * Q ^ 2 by positivity), analytic_differentiability_3]
    calc Q ^ 16 / 104 = 1 / (104 * Q ^ 4) * Q ^ 20 := by field_simp
      _ ≤ K * Λ := mul_le_mul h_le_4909 h_loc_20888 (by positivity) hK0.le
  have h_lt_316 : 0 < Q ^ 16 / 104 := by positivity
  have h_loc_12721 : d * (G + c * (N + 1) + c * S * (2 * S / e)) / (K * Λ) ≤ 400 * Q ^ 7 / (Q ^ 16 / 104) :=
    div_le_div₀ (by positivity) hnum h_lt_316 hden
  have hfin : 400 * Q ^ 7 / (Q ^ 16 / 104) ≤ 1 / 2 := by
    rw [div_le_iff₀ h_lt_316]
    have h_loc_102 : (10 : ℝ) ^ 36 ≤ Q ^ 9 := by
      calc (10 : ℝ) ^ 36 = (10 ^ 4) ^ 9 := by norm_num
        _ ≤ Q ^ 9 := pow_le_pow_left₀ (by norm_num) h_le_8379 9
    have h_lt_382 : Q ^ 16 = Q ^ 7 * Q ^ 9 := by ring
    rw [h_lt_382]
    have h7 : 0 < Q ^ 7 := by positivity
    have hB : (83200 : ℝ) ≤ Q ^ 9 := le_trans (by norm_num) h_loc_102
    have hm := mul_le_mul_of_nonneg_left hB h7.le
    linarith
  linarith

end com_125.Field.Quantitative_1.RealEmbeddings
