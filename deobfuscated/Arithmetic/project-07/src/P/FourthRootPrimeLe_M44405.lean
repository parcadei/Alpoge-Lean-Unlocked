module
public import P.KroneckerReductionHypotheses_M40439

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma weierstrass_height_bound_lower (d D : ℕ) (h : ℝ) (hd : 1 ≤ d) (hD : 1 ≤ D) (hh : 0 ≤ h) :
    (10 : ℝ) ^ 12 ≤ weierstrass_height_bound d D h := by
  unfold weierstrass_height_bound
  set b : ℝ := 10 ^ 12 * (d : ℝ) ^ 7 * 2 ^ d * 144 ^ (2 * d) * (D : ℝ) ^ 8 * (h + 1) ^ 2 with hb
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have h7 : (1 : ℝ) ≤ (d : ℝ) ^ 7 := one_le_pow₀ hd'
  have h2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have h_loc_13987 : (1 : ℝ) ≤ 144 ^ (2 * d) := one_le_pow₀ (by norm_num)
  have hlo_152 : (1 : ℝ) ≤ (D : ℝ) ^ 8 := one_le_pow₀ hD'
  have h_loc_110 : (1 : ℝ) ≤ (h + 1) ^ 2 := one_le_pow₀ (by linarith)
  have h_loc_22744 : (10 : ℝ) ^ 12 ≤ b := by
    have h_loc_14054 : (1 : ℝ) ≤ (d : ℝ) ^ 7 * 2 ^ d := one_le_mul_of_one_le_of_one_le h7 h2
    have h_loc_12422 : (1 : ℝ) ≤ (d : ℝ) ^ 7 * 2 ^ d * 144 ^ (2 * d) :=
      one_le_mul_of_one_le_of_one_le h_loc_14054 h_loc_13987
    have h_loc_1697 : (1 : ℝ) ≤ (d : ℝ) ^ 7 * 2 ^ d * 144 ^ (2 * d) * (D : ℝ) ^ 8 :=
      one_le_mul_of_one_le_of_one_le h_loc_12422 hlo_152
    have szp_100 : (1 : ℝ) ≤ (d : ℝ) ^ 7 * 2 ^ d * 144 ^ (2 * d) * (D : ℝ) ^ 8 * (h + 1) ^ 2 :=
      one_le_mul_of_one_le_of_one_le h_loc_1697 h_loc_110
    have : b = 10 ^ 12 * ((d : ℝ) ^ 7 * 2 ^ d * 144 ^ (2 * d) * (D : ℝ) ^ 8 * (h + 1) ^ 2) := by
      rw [hb]; ring
    rw [this]
    nlinarith
  calc (10 : ℝ) ^ 12 ≤ b := h_loc_22744
    _ = b ^ 1 := (pow_one b).symm
    _ ≤ b ^ (4 * d) := pow_le_pow_right₀ (by linarith) (by omega)

private lemma quarter_lt_log_cube (p : ℕ) (hp : 2 ≤ p) : (1 / 4 : ℝ) < log p ^ 3 := by
  have h2 : log 2 ≤ log (p : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hp)
  have h_loc_17018 : (0.69 : ℝ) < log p := by linarith [Real.log_two_gt_d9]
  have h3 : (0.69 : ℝ) ^ 3 < log p ^ 3 := pow_lt_pow_left₀ h_loc_17018 (by norm_num) (by norm_num)
  norm_num at h3 ⊢
  linarith

theorem fourth_root_prime_le (d D : ℕ) (h : ℝ) (p : ℕ) (hd : 1 ≤ d) (hD : 1 ≤ D)
    (hh : 0 ≤ h) (hp : 2 ≤ p) (hle : (p : ℝ) ^ (1 / 4 : ℝ) ≤ 3 * weierstrass_height_bound d D h) :
    (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * d * weierstrass_height_bound d D h * (h + log p ^ 3) := by
  set B := weierstrass_height_bound d D h with hB
  set X := h + log (p : ℝ) ^ 3 with hX
  have h_loc_22560 : (10 : ℝ) ^ 12 ≤ B := weierstrass_height_bound_lower d D h hd hD hh
  have h_loc_7209 : (1 / 4 : ℝ) < X := by have := quarter_lt_log_cube p hp; rw [hX]; linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h_mem_828 : (1 / 4 : ℝ) ≤ d * X := by nlinarith
  have h3 : (3 : ℝ) ≤ 10 ^ 40 * d * X := by nlinarith
  calc (p : ℝ) ^ (1 / 4 : ℝ) ≤ 3 * B := hle
    _ ≤ (10 ^ 40 * d * X) * B := mul_le_mul_of_nonneg_right h3 (by linarith)
    _ = 10 ^ 40 * d * B * X := by ring

theorem prime_quarter_power_le_height_bound (d D : ℕ) (h : ℝ) (p : ℕ) (hd : 1 ≤ d) (hD : 1 ≤ D)
    (hh : 0 ≤ h) (hp : 2 ≤ p) (hp' : p < 1000) :
    (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * d * weierstrass_height_bound d D h * (h + log p ^ 3) := by
  have h_le_8525 : (p : ℝ) < 1000 := by exact_mod_cast hp'
  have h_loc_18707 : (p : ℝ) ≤ (6 : ℝ) ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
    linarith
  have abv_100 : ((6 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = 6 := by
    rw [← Real.rpow_mul (by norm_num)]
    norm_num
  have h_loc_22560 : (10 : ℝ) ^ 12 ≤ weierstrass_height_bound d D h := weierstrass_height_bound_lower d D h hd hD hh
  apply fourth_root_prime_le d D h p hd hD hh hp
  calc (p : ℝ) ^ (1 / 4 : ℝ) ≤ ((6 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) h_loc_18707 (by norm_num)
    _ = 6 := abv_100
    _ ≤ 3 * weierstrass_height_bound d D h := by linarith

theorem floor_quarter_power_log_bound (d D : ℕ) (h : ℝ) (p l : ℕ) (hd : 1 ≤ d) (hD : 1 ≤ D) (hh : 0 ≤ h)
    (hp : 2 ≤ p) (hl : 5 ≤ l) (hle_127 : (l : ℝ) ≤ weierstrass_height_bound d D h)
    (h_loc_4271 : (⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ : ℝ) * log l ≤ 10 ^ 34 * d * (h + log p ^ 3)) :
    (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * d * weierstrass_height_bound d D h * (h + log p ^ 3) := by
  set B := weierstrass_height_bound d D h with hB
  set X := h + log (p : ℝ) ^ 3 with hX
  set y := (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) with hy
  have h_loc_22560 : (10 : ℝ) ^ 12 ≤ B := weierstrass_height_bound_lower d D h hd hD hh
  have h_loc_7209 : (1 / 4 : ℝ) < X := by have := quarter_lt_log_cube p hp; rw [hX]; linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h_mem_945 : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have exh_100 : 1 < log (l : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hK0 : (0 : ℝ) ≤ (⌊y⌋₊ : ℝ) := Nat.cast_nonneg _
  have hK : (⌊y⌋₊ : ℝ) ≤ 10 ^ 34 * d * X :=
    le_trans (le_mul_of_one_le_right hK0 exh_100.le) h_loc_4271
  have hlo_123 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  have hlo_200 : (0 : ℝ) < 3 * l := by linarith
  have h_loc_19086 : (p : ℝ) ^ (1 / 4 : ℝ) = 3 * l * y := by
    rw [hy]
    field_simp
  have h_loc_2165 : (0 : ℝ) ≤ d * X := by nlinarith
  have h_mem_828 : (1 : ℝ) ≤ 4 * (d * X) := by nlinarith
  have h1 : (p : ℝ) ^ (1 / 4 : ℝ) < 3 * l * (10 ^ 34 * d * X + 1) := by
    rw [h_loc_19086]
    exact mul_lt_mul_of_pos_left (by linarith) hlo_200
  have h2 : 3 * (l : ℝ) * (10 ^ 34 * d * X + 1) ≤ 3 * B * (10 ^ 34 * d * X + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by nlinarith)
  have h3 : 3 * B * (10 ^ 34 * d * X + 1) ≤ 3 * B * ((10 ^ 34 + 4) * (d * X)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have h4 : 3 * (10 ^ 34 + 4) * (d * X * B) ≤ (10 : ℝ) ^ 40 * (d * X * B) :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have h5 : 3 * B * ((10 ^ 34 + 4) * (d * X)) = 3 * (10 ^ 34 + 4) * (d * X * B) := by ring
  have abv_100 : (10 : ℝ) ^ 40 * (d * X * B) = 10 ^ 40 * d * B * X := by ring
  linarith

end Corollaries_1
