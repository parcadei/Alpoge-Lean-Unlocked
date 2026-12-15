module
public import P.PrescribedLocalFactors_M01398

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module

theorem small_error_estimate {η q h L S : ℝ} (hη : 0 < η) (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hq : 10 ^ 40 * (L ^ 3 + 1) ≤ η * q) (hS : q * S ≤ 10 ^ 36 * (h + L ^ 3)) :
    S ≤ η / 10 ^ 4 * (h + 1) := by
  have h_le_4846 : 0 < η * q := lt_of_lt_of_le (by positivity) hq
  have tan_101 : 0 < q := pos_of_mul_pos_right h_le_4846 hη.le
  have period_coordinates_2 : 0 ≤ L ^ 3 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ tan_101
  have h1 : q * (S * 10 ^ 4) ≤ 10 ^ 40 * (h + L ^ 3) := by nlinarith
  have h2 : h + L ^ 3 ≤ (L ^ 3 + 1) * (h + 1) := by nlinarith
  have h3 : 10 ^ 40 * ((L ^ 3 + 1) * (h + 1)) ≤ η * q * (h + 1) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hq (by linarith)
  nlinarith

theorem kappa_error_bound {κ : ℝ} (hκ₁ : 1 ≤ κ) (hκ : κ < 6 / 5) :
    κ * (5 / 6 + 2 / ⌈8 / (1 - 5 * κ / 6)⌉₊ + 2 * ((1 - 5 * κ / 6) / 10 ^ 4)) ≤
      1 - 3 * (1 - 5 * κ / 6) / 5 := by
  set η : ℝ := 1 - 5 * κ / 6 with h_loc_6048
  have hlt_103 : 0 < η := by rw [h_loc_6048]; linarith
  set M : ℕ := ⌈8 / η⌉₊ with h_loc_14898
  have hM : 8 / η ≤ (M : ℝ) := Nat.le_ceil _
  have h_le_3513 : 8 ≤ (M : ℝ) * η := (div_le_iff₀ hlt_103).mp hM
  have h_lt_1269 : 0 < (M : ℝ) := by
    by_contra hc
    have hc' := not_lt.mp hc
    nlinarith
  have ht : (2 : ℝ) / M ≤ η / 4 := by
    rw [div_le_iff₀ h_lt_1269]
    nlinarith
  have h_loc_8506 : 0 ≤ κ := by linarith
  have shifted_commutator_sandwich_eq_zero : κ * (2 / M) ≤ κ * (η / 4) := mul_le_mul_of_nonneg_left ht h_loc_8506
  have mul_106 : κ * (η / 4) ≤ 6 / 5 * (η / 4) :=
    mul_le_mul_of_nonneg_right hκ.le (by positivity)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : κ * (2 * (η / 10 ^ 4)) ≤ 6 / 5 * (2 * (η / 10 ^ 4)) :=
    mul_le_mul_of_nonneg_right hκ.le (by positivity)
  rw [mul_add, mul_add]
  linarith

theorem one_le_log_of_growth {p : ℕ} (hp : p.Prime) {η : ℝ} (hη : η ≤ 1)
    (h : 10 ^ 40 * (log p ^ 3 + 1) ≤ η * (p : ℝ) ^ (1 / 4 : ℝ)) : 1 ≤ log p := by
  have hp2 : 2 ≤ p := hp.two_le
  rcases hp2.eq_or_lt with h2 | h3
  · exfalso
    have hp' : (p : ℝ) = 2 := by exact_mod_cast h2.symm
    have exh_100 : 0 ≤ log (p : ℝ) := Real.log_nonneg (by rw [hp']; norm_num)
    have h_le_2791 : 0 ≤ log (p : ℝ) ^ 3 := by positivity
    have hr : (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le (x := (p : ℝ)) (by rw [hp']; norm_num)
        (show (1 / 4 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    have hr0 : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have hle : η * (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) :=
      mul_le_of_le_one_left hr0 hη
    nlinarith
  · have h_loc_24669 : (3 : ℝ) ≤ p := by exact_mod_cast h3
    rw [Real.le_log_iff_exp_le (by    linarith)]
    linarith [Real.exp_one_lt_d9]

theorem log_1728_lt_eight : log (1728 : ℝ) < 8 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : (2.7 : ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
  have ten_101 : (2.7 : ℝ) ^ 8 < exp 1 ^ 8 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have h_loc_9582 : exp 1 ^ 8 = exp 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [← h_loc_9582]
  linarith [show (1728 : ℝ) < 2.7 ^ 8 by norm_num]

end Corollaries_1
