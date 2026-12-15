module
public import P.LogPowLeMulEighthPower_M83798

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module

theorem pow_mul_log_pow_lt_fourth_root {d : ℕ} (hd : 1 ≤ d) {X : ℝ} (hX : 10 ^ 50 * d ≤ X) {p : ℕ}
    (hp : X ^ (640 * d) < p) : X ^ (65 * d) * log p ^ (8 * d + 3) < (p : ℝ) ^ (1 / 4 : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hX1 : 1 ≤ X := by
    have h_le_4474 : (1 : ℝ) ≤ 10 ^ 50 := by norm_num
    nlinarith
  have h_loc_24386 : 0 ≤ X := by linarith
  have h_le_8709 : 1 ≤ X ^ (640 * d) := one_le_pow₀ hX1
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hp0 : (0 : ℝ) ≤ p := by linarith
  set q : ℝ := (p : ℝ) ^ (1 / 8 : ℝ) with hq
  have tan_101 : 0 < q := Real.rpow_pos_of_pos (by linarith) _
  have h_le_6437 : q ^ 8 = p := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hp0]
    norm_num
  have h_loc_24861 : X ^ (80 * d) < q := by
    refine lt_of_pow_lt_pow_left₀ 8 tan_101.le ?_
    rw [h_le_6437, ← pow_mul]
    have h : 80 * d * 8 = 640 * d := by ring
    rw [h]
    exact hp
  have exh_100 := log_pow_le_mul_eighth_power hp1 (8 * d + 3)
  rw [← hq] at exh_100
  have hc : (8 * ((8 * d + 3 : ℕ) : ℝ)) ≤ X := by
    push_cast
    have h_le_4474 : (88 : ℝ) ≤ 10 ^ 50 := by norm_num
    nlinarith
  have hc0 : (0 : ℝ) ≤ 8 * ((8 * d + 3 : ℕ) : ℝ) := by positivity
  have h_subset_83 : (8 * ((8 * d + 3 : ℕ) : ℝ)) ^ (8 * d + 3) ≤ X ^ (11 * d) :=
    (pow_le_pow_left₀ hc0 hc _).trans (pow_le_pow_right₀ hX1 (by omega))
  have h_loc_10335 : log p ^ (8 * d + 3) ≤ X ^ (11 * d) * q :=
    exh_100.trans (mul_le_mul_of_nonneg_right h_subset_83 tan_101.le)
  have h_lt_382 : X ^ (65 * d) * X ^ (11 * d) ≤ X ^ (80 * d) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hX1 (by omega)
  have hq4 : (p : ℝ) ^ (1 / 4 : ℝ) = q * q := by
    rw [hq, ← Real.rpow_add (by linarith)]
    norm_num
  rw [hq4]
  calc X ^ (65 * d) * log p ^ (8 * d + 3) ≤ X ^ (65 * d) * (X ^ (11 * d) * q) :=
        mul_le_mul_of_nonneg_left h_loc_10335 (pow_nonneg h_loc_24386 _)
    _ = X ^ (65 * d) * X ^ (11 * d) * q := by ring
    _ ≤ X ^ (80 * d) * q := mul_le_mul_of_nonneg_right h_lt_382 tan_101.le
    _ < q * q := mul_lt_mul_of_pos_right h_loc_24861 tan_101

end Corollaries_1
