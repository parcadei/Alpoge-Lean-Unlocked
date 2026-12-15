module

public import Mathlib

@[expose] public section

noncomputable section
namespace com_125

theorem scaled_coefficient_error_estimate {β T fin_100 pair_indexed_matrix e e₁ R₀ Ord : ℝ} {k q : ℕ} (hT : 100 ≤ T) (hβ : T ^ 200 ≤ β) (weight_le : pair_indexed_matrix ≤ β * T ^ 2)
    (h_le_3142 : 0 ≤ pair_indexed_matrix) (h_loc_4851 : 0 ≤ fin_100 * e) (h_le_6343 : fin_100 * e ≤ β / T ^ 10) (he₁ : 0 ≤ e₁) (h_loc_17232 : e₁ ≤ β / T ^ 10)
    (hk : T ^ 60 ≤ k) (hq : β / T ^ 10 ≤ q) (hq' : (q : ℝ) ≤ β / T ^ 10 + 1) (hR₀ : 0 ≤ R₀)
    (h_loc_13880 : R₀ ≤ 3 * β * T ^ 6) (h_loc_5865 : 0 ≤ Ord) (h_arg_2770 : Ord ≤ β ^ 2 * T ^ 40) :
    2 * (3 * (e₁ + fin_100 * e) + 2 * pair_indexed_matrix * T ^ 2 / k + 10) +
        √(4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1))) ≤ β / T := by
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  have hP : 0 < T ^ 10 := by positivity
  obtain ⟨B, h_arg_4920⟩ : ∃ B : ℝ, B = β / T ^ 10 := ⟨_, rfl⟩
  rw [← h_arg_4920] at h_le_6343 h_loc_17232 hq hq'
  have h_loc_4261 : β = B * T ^ 10 := by rw [h_arg_4920, div_mul_cancel₀ _ hP.ne']
  clear h_arg_4920
  subst h_loc_4261
  have h_le_1660 : T ^ 190 ≤ B := by
    have h : T ^ 190 * T ^ 10 ≤ B * T ^ 10 := by rw [← pow_add]; exact hβ
    exact le_of_mul_le_mul_right h hP
  have hB : 100 ≤ B := le_trans hT (le_trans (le_self_pow₀ pol_110 (by norm_num)) h_le_1660)
  have hB0 : 0 < B := by linarith
  have matrix_comparison_of_local_data : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have tan_101 : (0 : ℝ) < q := by linarith
  have h_ne_zero_1187 : (0 : ℝ) < q * k := mul_pos tan_101 matrix_comparison_of_local_data
  have hE : e₁ + fin_100 * e ≤ 2 * B := by linarith
  have h_le_5083 : pair_indexed_matrix * T ^ 2 / k ≤ B := by
    rw [div_le_iff₀ matrix_comparison_of_local_data]
    calc pair_indexed_matrix * T ^ 2 ≤ (B * T ^ 10 * T ^ 2) * T ^ 2 := mul_le_mul_of_nonneg_right weight_le (by positivity)
      _ = B * T ^ 14 := by ring
      _ ≤ B * T ^ 60 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num)) hB0.le
      _ ≤ B * k := mul_le_mul_of_nonneg_left hk hB0.le
  have h_le_3431 : Ord / (q * k) ≤ B := by
    rw [div_le_iff₀ h_ne_zero_1187]
    calc Ord ≤ (B * T ^ 10) ^ 2 * T ^ 40 := h_arg_2770
      _ = B * (B * T ^ 60) := by ring
      _ ≤ B * (q * k) := mul_le_mul_of_nonneg_left (mul_le_mul hq hk (by positivity) tan_101.le) hB0.le
  have hR : R₀ ≤ 3 * (B * T ^ 16) := by
    calc R₀ ≤ 3 * (B * T ^ 10) * T ^ 6 := h_loc_13880
      _ = 3 * (B * T ^ 16) := by ring
  have integral_finset : 1 ≤ B * T ^ 16 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ pol_110)
  have rat_norm_inv_two_le_one : (q : ℝ) ≤ 2 * B := by linarith
  have t1 : (q : ℝ) * R₀ ≤ (2 * B) * (3 * (B * T ^ 16)) := mul_le_mul rat_norm_inv_two_le_one hR hR₀ (by linarith)
  have t2 : (R₀ + 1) * Ord / (q * k) ≤ (4 * (B * T ^ 16)) * B := by
    rw [mul_div_assoc]
    exact mul_le_mul (by linarith) h_le_3431 (div_nonneg h_loc_5865 h_ne_zero_1187.le) (by linarith)
  have matrix_submodule_bound_combined : 20 * (R₀ + 1) ≤ B * (B * T ^ 16) := by
    have h80 := mul_le_mul_of_nonneg_right (show (80 : ℝ) ≤ B by linarith)
      (show 0 ≤ B * T ^ 16 by positivity)
    linarith
  have hsq : (17 * (B * T ^ 8)) ^ 2 = 289 * (B * (B * T ^ 16)) := by ring
  have h_loc_20404 : 0 ≤ B * (B * T ^ 16) := by positivity
  have combine_arithmetic_bounds : 4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1)) ≤ (17 * (B * T ^ 8)) ^ 2 := by
    have e1 : 8 * (q : ℝ) * R₀ = 8 * (q * R₀) := by ring
    have e2 : 4 * (R₀ + 1) * Ord / (q * k) = 4 * ((R₀ + 1) * Ord / (q * k)) := by ring
    have spe_100 : (2 * B) * (3 * (B * T ^ 16)) = 6 * (B * (B * T ^ 16)) := by ring
    have finite_prime_condition_of_max_valuation_diff : (4 * (B * T ^ 16)) * B = 4 * (B * (B * T ^ 16)) := by ring
    rw [hsq, e1, e2]
    linarith
  have hS : √(4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1))) ≤ 17 * (B * T ^ 8) :=
    (Real.sqrt_le_left (by positivity)).mpr combine_arithmetic_bounds
  have hr : B * T ^ 10 / T = B * T ^ 9 := by
    rw [div_eq_iff adj_101.ne']
    ring
  have h_loc_9582 : B ≤ B * T ^ 8 := le_mul_of_one_le_right hB0.le (one_le_pow₀ pol_110)
  have h_loc_102 : 100 * (B * T ^ 8) ≤ B * T ^ 9 := by
    calc 100 * (B * T ^ 8) ≤ T * (B * T ^ 8) := mul_le_mul_of_nonneg_right hT (by positivity)
      _ = B * T ^ 9 := by ring
  have integral_polynomial_hypothesis_of_aux_conditions : 2 * pair_indexed_matrix * T ^ 2 / k = 2 * (pair_indexed_matrix * T ^ 2 / k) := by ring
  rw [hr, integral_polynomial_hypothesis_of_aux_conditions]
  linarith

theorem amplified_error_le {β T ρ err : ℝ} (hT : 100 ≤ T) (hρ : 0 ≤ ρ) (h_loc_17569 : ρ ≤ T) (hlo_101 : 0 ≤ err)
    (h_loc_12056 : err ≤ β ^ 2 * T ^ 30) :
    (1 + 1 / (1 / T)) * (5 * (1 + ρ) * err) ≤ β ^ 2 * T ^ 40 := by
  have pol_110 : 1 ≤ T := by linarith
  rw [one_div_one_div]
  have h1 : 5 * (1 + ρ) * err ≤ 5 * (1 + T) * (β ^ 2 * T ^ 30) :=
    mul_le_mul (by linarith) h_loc_12056 hlo_101 (by linarith)
  have h2 : (1 + T) * (5 * (1 + ρ) * err) ≤ (1 + T) * (5 * (1 + T) * (β ^ 2 * T ^ 30)) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h_loc_20097 : 100 ≤ T ^ 8 := le_trans hT (le_self_pow₀ pol_110 (by norm_num))
  have h3 : 5 * (1 + T) * (1 + T) ≤ T ^ 10 := by
    have h_loc_18083 : T ^ 2 * 100 ≤ T ^ 2 * T ^ 8 := mul_le_mul_of_nonneg_left h_loc_20097 (by positivity)
    have hlo_156 : T ^ 10 = T ^ 2 * T ^ 8 := by ring
    rw [hlo_156]
    nlinarith
  calc (1 + T) * (5 * (1 + ρ) * err) ≤ (1 + T) * (5 * (1 + T) * (β ^ 2 * T ^ 30)) := h2
    _ = (5 * (1 + T) * (1 + T)) * (β ^ 2 * T ^ 30) := by ring
    _ ≤ T ^ 10 * (β ^ 2 * T ^ 30) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = β ^ 2 * T ^ 40 := by ring

end com_125
