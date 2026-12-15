module
public import P.WeierstrassRealBound_M96340
public import P.LogPowLeMulEighthPower_M83798

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module

theorem large_prime_estimates_1 {c γ d : ℕ} (hd : 1 ≤ d) {κ a : ℝ} (hκ₁ : 1 ≤ κ) (hκ : κ < 6 / 5)
    (ha : 0 ≤ a) {p : ℕ} (hp : weierstrass_real_bound_1 c γ d κ a < p) :
    144 * 480 * d + 1 < p ∧ 1000 ≤ p ∧ ⌈8 / (1 - 5 * κ / 6)⌉₊ ^ 2 ≤ p ∧
      10 ^ 40 * (log p ^ 3 + 1) ≤ (1 - 5 * κ / 6) * (p : ℝ) ^ (1 / 4 : ℝ) := by
  unfold weierstrass_real_bound_1 at hp
  set η : ℝ := 1 - 5 * κ / 6 with h_arg_1263
  have hlt_103 : 0 < η := by rw [h_arg_1263]; linarith
  have h_le_3447 : η ≤ 1 / 6 := by rw [h_arg_1263]; linarith
  have hinv : 6 ≤ 1 / η := by rw [le_div_iff₀ hlt_103]; linarith
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hcR : (1 : ℝ) ≤ (c : ℝ) + 1 := by have := (Nat.cast_nonneg c : (0 : ℝ) ≤ c); linarith
  have h_loc_24413 : (1 : ℝ) ≤ (γ : ℝ) + 1 := by have := (Nat.cast_nonneg γ : (0 : ℝ) ≤ γ); linarith
  set W : ℝ := (d : ℝ) * ((γ : ℝ) + 1) * (1 + a) / η with h_arg_5154
  set Y : ℝ := (1 + a) / η with h_arg_7064
  have h_loc_24685 : 1 / η ≤ Y := div_le_div_of_nonneg_right (by linarith) hlt_103.le
  have h_le_6454 : 1 ≤ Y := by linarith
  have h_loc_15393 : W = (d : ℝ) * ((γ : ℝ) + 1) * Y := by rw [h_arg_5154, h_arg_7064]; ring
  have h_le_3399 : (d : ℝ) ≤ (d : ℝ) * ((γ : ℝ) + 1) := le_mul_of_one_le_right (by linarith) h_loc_24413
  have h_loc_10532 : (1 : ℝ) ≤ (d : ℝ) * ((γ : ℝ) + 1) := hdR.trans h_le_3399
  have h_loc_999 : (d : ℝ) ≤ W := by
    rw [h_loc_15393]
    exact h_le_3399.trans (le_mul_of_one_le_right (by linarith) h_le_6454)
  have hWY : Y ≤ W := by
    rw [h_loc_15393]
    exact le_mul_of_one_le_left (by linarith) h_loc_10532
  have polynomial_condition_6 : (1 : ℝ) ≤ W := hdR.trans h_loc_999
  have h_loc_295 : W ≤ W ^ 2 := le_self_pow₀ polynomial_condition_6 (by norm_num)
  set X : ℝ := 10 ^ 50 * ((c : ℝ) + 1) * W ^ 2 with h_arg_8804
  have h_mem_1673 : 10 ^ 50 * (d : ℝ) ≤ X := by
    calc 10 ^ 50 * (d : ℝ) = 10 ^ 50 * 1 * (d : ℝ) := by ring
      _ ≤ X := by rw [h_arg_8804]; gcongr; exact h_loc_999.trans h_loc_295
  have h_le_720 : 10 ^ 50 * (1 / η) ^ 2 ≤ X := by
    calc 10 ^ 50 * (1 / η) ^ 2 = 10 ^ 50 * 1 * (1 / η) ^ 2 := by ring
      _ ≤ X := by rw [h_arg_8804]; gcongr; exact h_loc_24685.trans hWY
  clear_value X W Y
  have hX1 : 1 ≤ X := by linarith
  have h_le_8709 : X < p := lt_of_le_of_lt (le_self_pow₀ hX1 (by omega : 8 * (γ + 1) ≠ 0)) hp
  have hp1 : (1 : ℝ) ≤ p := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : ((144 * 480 * d + 1 : ℕ) : ℝ) < p := by push_cast; linarith
    exact_mod_cast h
  · have h : ((1000 : ℕ) : ℝ) < p := by push_cast; linarith
    exact_mod_cast h.le
  · have hM : (⌈8 / η⌉₊ : ℝ) < 8 / η + 1 := Nat.ceil_lt_add_one (by positivity)
    have h_loc_69 : 8 / η + 1 ≤ 9 * (1 / η) := by
      have : 8 / η = 8 * (1 / η) := by ring
      rw [this]; linarith
    have hM2 : ((⌈8 / η⌉₊ ^ 2 : ℕ) : ℝ) < p := by
      push_cast
      calc (⌈8 / η⌉₊ : ℝ) ^ 2 ≤ (9 * (1 / η)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hM.le.trans h_loc_69) 2
        _ = 81 * (1 / η) ^ 2 := by ring
        _ ≤ 10 ^ 50 * (1 / η) ^ 2 := by gcongr; norm_num
        _ ≤ X := h_le_720
        _ < p := h_le_8709
    exact_mod_cast hM2.le
  · set q : ℝ := (p : ℝ) ^ (1 / 8 : ℝ) with h_arg_8980
    have h_loc_9582 : X ^ (8 : ℝ) ≤ p := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, rpow_natCast]
      exact le_trans (pow_le_pow_right₀ hX1 (by omega : 8 ≤ 8 * (γ + 1))) hp.le
    have hq : X ≤ q := by
      calc X = (X ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by
            rw [← rpow_mul (by linarith)]; norm_num
        _ ≤ q := rpow_le_rpow (by positivity) h_loc_9582 (by norm_num)
    have tangent_size_one_of_height_axioms : 1 ≤ q := hX1.trans hq
    have rat_norm_inv_two_le_one : (p : ℝ) ^ (1 / 4 : ℝ) = q ^ 2 := by
      rw [h_arg_8980, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
    have h_loc_14487 : ((p : ℝ) ^ (1 / 24 : ℝ)) ^ 3 = q := by
      rw [h_arg_8980, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
    have exh_100 : log p ≤ (p : ℝ) ^ (1 / 24 : ℝ) / (1 / 24) :=
      log_le_rpow_div (by positivity) (by norm_num)
    have h_le_2791 : log p ^ 3 ≤ 24 ^ 3 * q := by
      calc log p ^ 3 ≤ ((p : ℝ) ^ (1 / 24 : ℝ) / (1 / 24)) ^ 3 :=
            pow_le_pow_left₀ (log_nonneg hp1) exh_100 3
        _ = 24 ^ 3 * q := by rw [div_pow, h_loc_14487]; ring
    have h_le_4846 : 10 ^ 50 ≤ η * q := by
      calc (10 : ℝ) ^ 50 ≤ 10 ^ 50 * (1 / η) := by linarith
        _ = η * (10 ^ 50 * (1 / η) ^ 2) := by field_simp
        _ ≤ η * X := mul_le_mul_of_nonneg_left h_le_720 hlt_103.le
        _ ≤ η * q := mul_le_mul_of_nonneg_left hq hlt_103.le
    rw [rat_norm_inv_two_le_one]
    calc 10 ^ 40 * (log p ^ 3 + 1) ≤ 10 ^ 40 * (24 ^ 3 * q + q) := by linarith
      _ ≤ 10 ^ 50 * q := by linarith
      _ ≤ η * q * q := mul_le_mul_of_nonneg_right h_le_4846 (by linarith)
      _ = η * q ^ 2 := by ring

end Corollaries_1
