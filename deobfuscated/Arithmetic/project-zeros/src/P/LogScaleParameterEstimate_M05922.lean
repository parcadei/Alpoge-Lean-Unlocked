module
public import P.LevelParameterBound_M23598
public import P.QuarterPowerLogBound_M03037
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section
namespace com_125.Field.Quantitative_1
namespace ComplexLogarithm_1

theorem log_scale_parameter_estimate_1 {S G L l B Q Λ k R d extension_set_of_finset : ℝ} (hS : 100 ≤ S) (h_loc_22808 : S ^ 50 ≤ G) (hΛ : G ^ 1000 ≤ Λ)
    (h_loc_3728 : L ^ 40 ≤ S) (hL : 2 ≤ L) (val_151 : 1 ≤ k) (h_le_3510 : k ≤ L ^ 2) (hR1 : 1 ≤ R)
    (hR : R ≤ 100 * l * L ^ 2 + 4) (level_ne_one : 1 ≤ l) (h_loc_18329 : l ^ 2 ≤ G) (hB : B ≤ l * S) (hQ : 1 ≤ Q)
    (h_loc_2990 : Real.log Q ≤ S ^ (1 / 4 : ℝ)) (has_matrix_derivative_at_ratio : 0 ≤ d) (hdc : d ≤ extension_set_of_finset) (h_le_3426 : extension_set_of_finset ^ 10 ≤ S) :
    (k + 1) * (d * (4 * (k * R + 1) * (extension_set_of_finset / 1000 * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) / Λ) ≤ (S ^ 9)⁻¹ := by
  have hS1 : 1 ≤ S := by linarith
  have h_ne_zero_383 : S ≤ G := (le_self_pow₀ hS1 (by norm_num)).trans h_loc_22808
  have h_le_50 : 100 ≤ G := by linarith
  have continuous_matrix_eq : 1 ≤ G := by linarith
  have hne_106 : 0 ≤ G := by linarith
  have coefficient_norm_4 : 1 ≤ L := by linarith
  have h_loc_10339 : L ≤ G := ((le_self_pow₀ coefficient_norm_4 (by norm_num)).trans h_loc_3728).trans h_ne_zero_383
  have h_le_7966 : l ≤ G := (le_self_pow₀ level_ne_one (by norm_num)).trans h_loc_18329
  have matrix_comparison_of_local_data : 0 ≤ k := by linarith
  have hlo_118 : 0 ≤ R := by linarith
  have hlo_200 : 0 ≤ l := by linarith
  have differential_eq : G ^ 2 = G * G := by ring
  have h_loc_213 : k ≤ G ^ 2 := h_le_3510.trans (pow_le_pow_left₀ (by linarith) h_loc_10339 2)
  have h_loc_18130 : l * L ^ 2 ≤ G ^ 3 := by
    have h1 : L ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (by linarith) h_loc_10339 2
    calc l * L ^ 2 ≤ G * G ^ 2 := mul_le_mul h_le_7966 h1 (by positivity) hne_106
      _ = G ^ 3 := by ring
  have lift_compatibility_1 : 1 ≤ G ^ 3 := one_le_pow₀ continuous_matrix_eq
  have h_le_173 : 10000 ≤ G ^ 2 := by
    have h := mul_le_mul h_le_50 h_le_50 (by norm_num) hne_106
    linarith
  have h_loc_22470 : R ≤ G ^ 5 := by
    have h := mul_le_mul_of_nonneg_right h_le_173 (by positivity : (0 : ℝ) ≤ G ^ 3)
    have h5 : G ^ 5 = G ^ 2 * G ^ 3 := by ring
    rw [h5]; linarith
  have hK1 : 1 ≤ k * R + 1 := by have := mul_nonneg matrix_comparison_of_local_data hlo_118; linarith
  have hK0 : 0 ≤ k * R + 1 := by linarith
  have hKG : k * R + 1 ≤ G ^ 8 := by
    have h7 : k * R ≤ G ^ 7 := by
      calc k * R ≤ G ^ 2 * G ^ 5 := mul_le_mul h_loc_213 h_loc_22470 hlo_118 (by positivity)
        _ = G ^ 7 := by ring
    have h_loc_9582 : G ^ 8 = G * G ^ 7 := by ring
    have h_le_4737 : 1 ≤ G ^ 7 := one_le_pow₀ continuous_matrix_eq
    have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 7)
    rw [h_loc_9582]; linarith
  have h_le_7700 : k + 1 ≤ G ^ 3 := by
    have h3 : G ^ 3 = G * G ^ 2 := by ring
    have h21 : 1 ≤ G ^ 2 := one_le_pow₀ continuous_matrix_eq
    have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 2)
    rw [h3]; linarith
  have hle_127 : l * B ≤ G ^ 2 := by
    calc l * B ≤ l * (l * S) := mul_le_mul_of_nonneg_left hB hlo_200
      _ = l ^ 2 * S := by ring
      _ ≤ G * G := mul_le_mul h_loc_18329 h_ne_zero_383 (by linarith) hne_106
      _ = G ^ 2 := by ring
  have hX : k * (l * B) ≤ G ^ 4 := by
    calc k * (l * B) ≤ k * G ^ 2 := mul_le_mul_of_nonneg_left hle_127 matrix_comparison_of_local_data
      _ ≤ G ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_right h_loc_213 (by positivity)
      _ = G ^ 4 := by ring
  have h_loc_12726 : Real.log (2 * k * (k * R + 1)) ≤ G ^ 11 := by
    have hpos : 0 ≤ 2 * k * (k * R + 1) := by positivity
    have hb : 2 * k * (k * R + 1) ≤ G ^ 11 := by
      have hlo_156 : k * (k * R + 1) ≤ G ^ 10 := by
        calc k * (k * R + 1) ≤ G ^ 2 * G ^ 8 := mul_le_mul h_loc_213 hKG hK0 (by positivity)
          _ = G ^ 10 := by ring
      calc 2 * k * (k * R + 1) = 2 * (k * (k * R + 1)) := by ring
        _ ≤ G * G ^ 10 := mul_le_mul (by linarith) hlo_156 (by positivity) hne_106
        _ = G ^ 11 := by ring
    exact (Real.log_le_self hpos).trans hb
  have h_le_3759 : Real.log Q ≤ G := by
    have h : S ^ (1 / 4 : ℝ) ≤ S ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
    rw [Real.rpow_one] at h
    linarith
  have h_le_7928 : Real.log k ≤ G ^ 2 := (Real.log_le_self matrix_comparison_of_local_data).trans h_loc_213
  have hY : Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k ≤ G ^ 12 := by
    have h_le_5658 : G ≤ G ^ 11 := le_self_pow₀ continuous_matrix_eq (by norm_num)
    have hle_102 : G ^ 2 ≤ G ^ 11 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
    have h12 : G ^ 12 = G * G ^ 11 := by ring
    have h := mul_le_mul_of_nonneg_right (by linarith : (3 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 11)
    rw [h12]; linarith
  have hK2 : (k * R + 1) ^ 2 ≤ G ^ 16 := by
    calc (k * R + 1) ^ 2 ≤ (G ^ 8) ^ 2 := pow_le_pow_left₀ hK0 hKG 2
      _ = G ^ 16 := by ring
  have int_109 : k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k) ≤ G ^ 29 := by
    have h1 : (k * R + 1) ^ 2 *
        (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k) ≤ G ^ 28 := by
      calc _ ≤ (k * R + 1) ^ 2 * G ^ 12 := mul_le_mul_of_nonneg_left hY (by positivity)
        _ ≤ G ^ 16 * G ^ 12 := mul_le_mul_of_nonneg_right hK2 (by positivity)
        _ = G ^ 28 := by ring
    have h4 : G ^ 4 ≤ G ^ 28 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
    have h_loc_21370 : G ^ 29 = G * G ^ 28 := by ring
    have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 28)
    rw [h_loc_21370]; linarith
  have hN : (k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) +
      (k * R + 1) ^ 2 * (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))
      ≤ 8000 * G ^ 56 := by
    have hA : 2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
        (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k)) ≤ 2000 * G ^ 45 := by
      calc _ ≤ 2000 * (k * R + 1) ^ 2 * G ^ 29 := mul_le_mul_of_nonneg_left int_109 (by positivity)
        _ ≤ 2000 * G ^ 16 * G ^ 29 := by gcongr
        _ = 2000 * G ^ 45 := by ring
    have hA' : 4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
        (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))) ≤ 8000 * G ^ 53 := by
      calc _ ≤ 4 * (k * R + 1) * (2000 * G ^ 45) := mul_le_mul_of_nonneg_left hA (by positivity)
        _ ≤ 4 * G ^ 8 * (2000 * G ^ 45) := by gcongr
        _ = 8000 * G ^ 53 := by ring
    calc _ ≤ (k + 1) * (8000 * G ^ 53) := mul_le_mul_of_nonneg_left hA' (by positivity)
      _ ≤ G ^ 3 * (8000 * G ^ 53) := by gcongr
      _ = 8000 * G ^ 56 := by ring
  have h_le_3902 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_lt_20 : 0 < S ^ 9 := by positivity
  have h_mem_621 : extension_set_of_finset ≤ S := by
    rcases le_or_gt extension_set_of_finset 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num)).trans h_le_3426
  have hc0 : 0 ≤ extension_set_of_finset := has_matrix_derivative_at_ratio.trans hdc
  have combine_polynomial_atlases : d * extension_set_of_finset / 1000 ≤ G ^ 2 := by
    have h1 : d * extension_set_of_finset ≤ S * S := mul_le_mul (hdc.trans h_mem_621) h_mem_621 hc0 (by linarith)
    have h2 : S * S ≤ G ^ 2 := by
      rw [sq]; exact mul_le_mul h_ne_zero_383 h_ne_zero_383 (by linarith) hne_106
    have h3 : 0 ≤ d * extension_set_of_finset := mul_nonneg has_matrix_derivative_at_ratio hc0
    linarith
  have hfin : G ^ 2 * (8000 * G ^ 56) * S ^ 9 ≤ Λ := by
    have h_loc_102 : S ^ 9 ≤ G ^ 9 := pow_le_pow_left₀ (by linarith) h_ne_zero_383 9
    have h_le_6117 : 8000 ≤ G ^ 2 := by linarith
    calc G ^ 2 * (8000 * G ^ 56) * S ^ 9 ≤ G ^ 2 * (G ^ 2 * G ^ 56) * G ^ 9 := by gcongr
      _ = G ^ 69 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
      _ ≤ Λ := hΛ
  have h_le_5496 : 0 ≤ d * extension_set_of_finset / 1000 := by have := mul_nonneg has_matrix_derivative_at_ratio hc0; linarith
  have key : d * extension_set_of_finset / 1000 * ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) ≤ G ^ 2 * (8000 * G ^ 56) := by
    rcases le_total 0 ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) with h | h
    · exact mul_le_mul combine_polynomial_atlases hN h (by positivity)
    · have h1 : d * extension_set_of_finset / 1000 * ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_le_5496 h
      have h2 : 0 ≤ G ^ 2 * (8000 * G ^ 56) := by positivity
      linarith
  have hrw : (k + 1) * (d * (4 * (k * R + 1) * (extension_set_of_finset / 1000 * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) / Λ) =
      d * extension_set_of_finset / 1000 * ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) / Λ := by ring
  rw [hrw, div_le_iff₀ h_le_3902, inv_mul_eq_div, le_div_iff₀ h_lt_20]
  calc _ ≤ G ^ 2 * (8000 * G ^ 56) * S ^ 9 := mul_le_mul_of_nonneg_right key h_lt_20.le
    _ ≤ Λ := hfin

theorem log_scale_quarter_power_bound {S L l a lq k R d extension_set_of_finset : ℝ} (hS : 100 ≤ S) (hL : 2 ≤ L) (h_loc_3728 : L ^ 42 ≤ S) (hl : S ^ 60 ≤ l)
    (h_le_7037 : Real.log l ≤ L) (ha0 : 0 ≤ a) (ha : a ≤ 4 * S ^ (-(1 / 2) : ℝ)) (tan_101 : 0 ≤ lq)
    (hq : lq ≤ S ^ (1 / 4 : ℝ)) (prime_measure_eq_4 : 3 ≤ k) (h_le_3510 : k ≤ L ^ 2) (hR1 : 1 ≤ R) (hR : R ≤ 100 * l * L ^ 2 + 4)
    (exists_normalized_moment_derivative : 1 ≤ d) (hdc : d ≤ extension_set_of_finset) (extension_size_le : extension_set_of_finset ≤ L) :
    (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) + extension_set_of_finset * k ^ 3 * R ^ 2 * Real.log (4 * d * k ^ 2 * R)) /
      (k * l) ≤ l * L ^ 42 := by
  have h_le_4220 : L ^ 40 ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) h_loc_3728
  have h0 := com_125.quarter_power_log_bound hS hL h_le_4220 hl h_le_7037 ha0 ha tan_101 hq prime_measure_eq_4 h_le_3510 hR1 hR
  have level_ne_one : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) hl
  have exists_compatible_local_transform : 0 < k * l := by positivity
  rw [div_le_iff₀ exists_compatible_local_transform] at h0 ⊢
  have hT : 0 ≤ 20 * k ^ 2 * (l * a + 4) * (l + l * a + 4) := by positivity
  have h_loc_21707 : 36 ≤ 4 * k ^ 2 * R := by nlinarith
  have h_loc_12726 : 1 ≤ Real.log (4 * k ^ 2 * R) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have h_le_6383 : Real.log (4 * d * k ^ 2 * R) = Real.log (4 * k ^ 2 * R) + Real.log d := by
    rw [show 4 * d * k ^ 2 * R = (4 * k ^ 2 * R) * d by ring, Real.log_mul (by positivity) (by positivity)]
  have h_le_6173 : 0 ≤ Real.log d := Real.log_nonneg exists_normalized_moment_derivative
  have h_diff_61 : Real.log d ≤ L := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hc0 : 0 ≤ extension_set_of_finset := by linarith
  have hA : extension_set_of_finset * (Real.log (4 * k ^ 2 * R) + Real.log d) ≤ 2000 * L ^ 2 * Real.log (4 * k ^ 2 * R) := by
    have h1 : extension_set_of_finset * (Real.log (4 * k ^ 2 * R) + Real.log d) ≤ L * (Real.log (4 * k ^ 2 * R) + L) :=
      mul_le_mul extension_size_le (by linarith) (by positivity) (by linarith)
    have h2 : L * Real.log (4 * k ^ 2 * R) ≤ L ^ 2 * Real.log (4 * k ^ 2 * R) := by
      have : L ≤ L ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by linarith)
    have h3 : L ^ 2 ≤ L ^ 2 * Real.log (4 * k ^ 2 * R) := le_mul_of_one_le_right (by positivity) h_loc_12726
    have h4 : 0 ≤ L ^ 2 * Real.log (4 * k ^ 2 * R) := by positivity
    nlinarith
  have matrix_comparison_of_local_data : 0 ≤ k ^ 3 * R ^ 2 := by positivity
  have hB' : extension_set_of_finset * k ^ 3 * R ^ 2 * Real.log (4 * d * k ^ 2 * R) ≤
      L ^ 2 * (2000 * k ^ 3 * R ^ 2 * Real.log (4 * k ^ 2 * R)) := by
    rw [h_le_6383]
    calc extension_set_of_finset * k ^ 3 * R ^ 2 * (Real.log (4 * k ^ 2 * R) + Real.log d)
        = k ^ 3 * R ^ 2 * (extension_set_of_finset * (Real.log (4 * k ^ 2 * R) + Real.log d)) := by ring
      _ ≤ k ^ 3 * R ^ 2 * (2000 * L ^ 2 * Real.log (4 * k ^ 2 * R)) := mul_le_mul_of_nonneg_left hA matrix_comparison_of_local_data
      _ = _ := by ring
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hC : lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) ≤
      L ^ 2 * (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4))) :=
    le_mul_of_one_le_left (mul_nonneg tan_101 hT) hL2
  calc _ ≤ L ^ 2 * (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) +
        2000 * k ^ 3 * R ^ 2 * Real.log (4 * k ^ 2 * R)) := by linarith
    _ ≤ L ^ 2 * (l * L ^ 40 * (k * l)) := mul_le_mul_of_nonneg_left h0 (by positivity)
    _ = l * L ^ 42 * (k * l) := by ring

end ComplexLogarithm_1
end com_125.Field.Quantitative_1
