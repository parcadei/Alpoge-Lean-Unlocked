module
public import Mathlib

@[expose] public section

namespace com_125

theorem scale_error_bound {T G e Λ R' B' S K : ℝ} (hT : 100 ≤ T) (hle_120 : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T)
    (hΛ : (G / e) ^ 20 ≤ Λ) (hR' : 0 ≤ R') (h_le_7940 : R' ≤ 10 * T ^ 2 / e) (hB' : 0 ≤ B')
    (h_le_4192 : B' ≤ 2000 * (T + 1)) (hS : S = G + R' + 2) (hK : K = e ^ 2 / (8 * S)) :
    1 / 10 + (G + B' + 2000 * S * (2 * S / e)) / (K * Λ) < 1 := by
  have adj_101 : 0 < T := by linarith
  have hne_106 : 0 < G := by linarith
  have h_loc_6344 : e * T ≤ 1 := by rwa [le_div_iff₀ adj_101] at he1
  have h_lt_922 : e ≤ 1 := by nlinarith
  set Q := G / e with h_loc_22225
  have h_loc_3384 : T ≤ 1 / e := by rw [le_div_iff₀ he]; linarith
  have h_loc_5163 : G ≤ Q := by rw [h_loc_22225, le_div_iff₀ he]; nlinarith
  have h_mem_229 : T * T ≤ Q := by
    rw [h_loc_22225, le_div_iff₀ he]; nlinarith
  have h_le_8379 : 10 ^ 4 ≤ Q := by nlinarith
  have h_loc_3705 : 1 ≤ Q := by linarith
  have h_ne_zero_368 : 0 < Q := by linarith
  have h_loc_117 : 1 ≤ e * Q := by rw [h_loc_22225, mul_div_cancel₀ _ he.ne']; linarith
  have h_le_6068 : R' ≤ 10 * Q ^ 2 := by
    have h1 : 10 * T ^ 2 / e ≤ 10 * Q ^ 2 := by
      rw [div_le_iff₀ he]
      have : T ^ 2 ≤ Q * G := by nlinarith
      nlinarith
    linarith
  have hS0 : 0 < S := by rw [hS]; linarith
  have analytic_differentiability_3 : S ≤ 13 * Q ^ 2 := by rw [hS]; nlinarith
  have hnum : G + B' + 2000 * S * (2 * S / e) ≤ 10 ^ 6 * Q ^ 5 := by
    have h2 : 2000 * S * (2 * S / e) = 4000 * S ^ 2 * (1 / e) := by field_simp; ring
    have h3 : 1 / e ≤ Q := by rw [div_le_iff₀ he]; linarith
    have hS2 : S ^ 2 ≤ 169 * Q ^ 4 := by nlinarith
    have h4 : 4000 * S ^ 2 * (1 / e) ≤ 4000 * (169 * Q ^ 4) * Q := by
      have : 0 ≤ 1 / e := by positivity
      gcongr
    have h_loc_13823 : Q ≤ Q ^ 5 := by
      calc Q = Q ^ 1 := (pow_one Q).symm
        _ ≤ Q ^ 5 := pow_le_pow_right₀ h_loc_3705 (by norm_num)
    nlinarith
  have hK0 : 0 < K := by rw [hK]; positivity
  have hden : Q ^ 16 / 104 ≤ K * Λ := by
    have h_loc_20888 : Q ^ 20 ≤ Λ := hΛ
    have h_le_4909 : 1 / (104 * Q ^ 4) ≤ K := by
      rw [hK, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 1 ≤ e ^ 2 * Q ^ 2 := by nlinarith
      nlinarith
    calc Q ^ 16 / 104 = 1 / (104 * Q ^ 4) * Q ^ 20 := by field_simp
      _ ≤ K * Λ := mul_le_mul h_le_4909 h_loc_20888 (by positivity) hK0.le
  have h_lt_316 : 0 < Q ^ 16 / 104 := by positivity
  have h_loc_12721 : (G + B' + 2000 * S * (2 * S / e)) / (K * Λ) ≤ 10 ^ 6 * Q ^ 5 / (Q ^ 16 / 104) :=
    div_le_div₀ (by positivity) hnum h_lt_316 hden
  have hfin : 10 ^ 6 * Q ^ 5 / (Q ^ 16 / 104) ≤ 1 / 2 := by
    rw [div_le_iff₀ h_lt_316]
    have h_loc_5274 : (10 : ℝ) ^ 44 ≤ Q ^ 11 := by
      calc (10 : ℝ) ^ 44 = (10 ^ 4) ^ 11 := by norm_num
        _ ≤ Q ^ 11 := pow_le_pow_left₀ (by norm_num) h_le_8379 11
    have h_lt_382 : Q ^ 16 = Q ^ 5 * Q ^ 11 := by ring
    rw [h_lt_382]
    have h5 : 0 < Q ^ 5 := by positivity
    have hB : (208000000 : ℝ) ≤ Q ^ 11 := le_trans (by norm_num) h_loc_5274
    have hm := mul_le_mul_of_nonneg_left hB h5.le
    linarith
  linarith

theorem bin_entropy_le_three_sqrt {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.binEntropy x ≤ 3 * √x := by
  rcases h0.eq_or_lt with rfl | hx
  · simp
  have hs : 0 < √x := Real.sqrt_pos.mpr hx
  have hsx : √x * √x = x := Real.mul_self_sqrt h0
  have h_loc_12726 : Real.log x⁻¹ ≤ 2 * (√x)⁻¹ := by
    have hx' : x⁻¹ = ((√x)⁻¹) ^ 2 := by rw [inv_pow, Real.sq_sqrt h0]
    rw [hx', Real.log_pow]
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
    push_cast
    linarith
  have h_loc_5194 : Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith))
  have hs1 : √x ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hxs : x ≤ √x := by nlinarith
  have hb : Real.binEntropy x = x * Real.log x⁻¹ + (1 - x) * Real.log (1 - x)⁻¹ := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def, Real.log_inv, Real.log_inv]
    ring
  have mem_base_of_mem_dvr_localizations : x * Real.log x⁻¹ ≤ 2 * √x := by
    have := mul_le_mul_of_nonneg_left h_loc_12726 h0
    have he : x * (2 * (√x)⁻¹) = 2 * √x := by field_simp; nlinarith
    linarith
  have height_pair_one : (1 - x) * Real.log (1 - x)⁻¹ ≤ x := by
    have := mul_le_mul_of_nonneg_left h_loc_5194 (by linarith : (0 : ℝ) ≤ 1 - x)
    have eva_108 : (1 - x) ≠ 0 := by linarith
    have he : (1 - x) * ((1 - x)⁻¹ - 1) = x := by rw [mul_sub, mul_inv_cancel₀ eva_108]; ring
    linarith
  linarith

end com_125
