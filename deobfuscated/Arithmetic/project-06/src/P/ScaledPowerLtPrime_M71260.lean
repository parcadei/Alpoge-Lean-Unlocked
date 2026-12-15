module
public import P.WeierstrassRealBound_M96340
public import P.LogPowLeMulEighthPower_M83798

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module

theorem scaled_power_lt_prime {c γ d : ℕ} (hd : 1 ≤ d) {κ a t : ℝ} (hκ₁ : 1 ≤ κ)
    (hκ : κ < 6 / 5) (ha : 0 ≤ a) (ht : 0 ≤ t) {p : ℕ} (hp : weierstrass_real_bound_1 c γ d κ a < p)
    (hH : t + 1 ≤ 200 * (1 + a) * log p / (1 - 5 * κ / 6)) : (c : ℝ) * (d + t) ^ γ < p := by
  unfold weierstrass_real_bound_1 at hp
  have hlt_103 : 0 < 1 - 5 * κ / 6 := by linarith
  set η : ℝ := 1 - 5 * κ / 6 with hη
  set Y : ℝ := (1 + a) / η with hY
  have h_le_6454 : 1 ≤ Y := by
    rw [hY, le_div_iff₀ hlt_103]
    linarith
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h_ne_zero_669 : (0 : ℝ) ≤ γ := Nat.cast_nonneg γ
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  set B : ℝ := d * (γ + 1) * (1 + a) / η with hB
  have scale_eq : B = d * (γ + 1) * Y := by rw [hB, hY]; ring
  have hB1 : 1 ≤ B := by
    rw [scale_eq]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le exists_normalized_moment_derivative (by linarith)) h_le_6454
  set Z : ℝ := 10 ^ 50 * (c + 1) * B ^ 2 with int_109
  have hp' : Z ^ (8 * (γ + 1)) < p := hp
  clear_value η Y B Z
  have h_loc_20404 : B ≤ (c + 1) * B ^ 2 := by
    nlinarith [mul_nonneg hc0 (sq_nonneg B), mul_nonneg (by linarith : (0 : ℝ) ≤ B)
      (by linarith : (0 : ℝ) ≤ B - 1)]
  have h_le_7942 : 10 ^ 50 * B ≤ Z := by
    rw [int_109, mul_assoc]
    exact mul_le_mul_of_nonneg_left h_loc_20404 (by norm_num)
  have map_zeta_ratio : 1 ≤ Z := by nlinarith
  have h_loc_5869 : (c : ℝ) ≤ Z := by
    have h1 : 1 ≤ 10 ^ 50 * B ^ 2 := by nlinarith
    calc (c : ℝ) ≤ (c + 1) * 1 := by linarith
      _ ≤ (c + 1) * (10 ^ 50 * B ^ 2) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = Z := by rw [int_109]; ring
  have h_mem_666 : Z ≤ Z ^ (8 * (γ + 1)) := le_self_pow₀ map_zeta_ratio (by omega)
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hL : 1 ≤ log p := by
    rw [Real.le_log_iff_exp_le hp0]
    have h3 : (3 : ℝ) ≤ 10 ^ 50 * B := by nlinarith
    linarith [Real.exp_one_lt_d9]
  set q : ℝ := (p : ℝ) ^ (1 / 8 : ℝ) with hq
  have tangent_size_one_of_height_axioms : 1 ≤ q := Real.one_le_rpow hp1 (by norm_num)
  have tan_101 : 0 < q := by linarith
  have h_le_6437 : q ^ 8 = p := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    norm_num
  clear_value q
  have h_loc_23255 : Z ^ (γ + 1) < q := by
    refine lt_of_pow_lt_pow_left₀ 8 tan_101.le ?_
    rw [h_le_6437, ← pow_mul, mul_comm]
    exact hp'
  have exh_100 := log_pow_le_mul_eighth_power hp1 γ
  rw [← hq] at exh_100
  set L : ℝ := log p with h_loc_21268
  clear_value L
  have ht' : t ≤ 200 * Y * L := by
    have h : 200 * (1 + a) * L / η = 200 * Y * L := by rw [hY]; ring
    linarith
  have h_le_6967 : 1 ≤ Y * L := one_le_mul_of_one_le_of_one_le h_le_6454 hL
  have hdt : (d : ℝ) + t ≤ 201 * d * Y * L := by
    have h1 : (d : ℝ) ≤ d * (Y * L) := le_mul_of_one_le_right (by linarith) h_le_6967
    have h2 : Y * L ≤ d * (Y * L) := le_mul_of_one_le_left (by linarith) exists_normalized_moment_derivative
    nlinarith
  have first_period_eq : 0 ≤ 201 * d * Y := by positivity
  have ten_101 : ((d : ℝ) + t) ^ γ ≤ (201 * d * Y) ^ γ * L ^ γ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hdt γ
  have h_le_4271 : 201 * d * Y * (8 * γ) ≤ Z := by
    have h : 201 * d * Y * (8 * γ) ≤ 1608 * B := by
      rw [scale_eq]
      have h_le_7812 : 0 ≤ (d : ℝ) * Y := by positivity
      nlinarith
    have h' : 1608 * B ≤ 10 ^ 50 * B := by nlinarith
    linarith
  have h_le_4292 : (201 * d * Y) ^ γ * (8 * γ) ^ γ ≤ Z ^ γ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h_le_4271 γ
  have hdt' : ((d : ℝ) + t) ^ γ ≤ Z ^ γ * q := by
    calc ((d : ℝ) + t) ^ γ ≤ (201 * d * Y) ^ γ * L ^ γ := ten_101
      _ ≤ (201 * d * Y) ^ γ * ((8 * γ) ^ γ * q) :=
          mul_le_mul_of_nonneg_left exh_100 (pow_nonneg first_period_eq _)
      _ = (201 * d * Y) ^ γ * (8 * γ) ^ γ * q := by ring
      _ ≤ Z ^ γ * q := mul_le_mul_of_nonneg_right h_le_4292 tan_101.le
  have hlo_172 : q * q ≤ (p : ℝ) := by
    rw [← h_le_6437, ← pow_two]
    exact pow_le_pow_right₀ tangent_size_one_of_height_axioms (by norm_num)
  calc (c : ℝ) * (d + t) ^ γ ≤ c * (Z ^ γ * q) := mul_le_mul_of_nonneg_left hdt' hc0
    _ ≤ Z * (Z ^ γ * q) := mul_le_mul_of_nonneg_right h_loc_5869 (by positivity)
    _ = Z ^ (γ + 1) * q := by ring
    _ < q * q := mul_lt_mul_of_pos_right h_loc_23255 tan_101
    _ ≤ p := hlo_172

end Corollaries_1
