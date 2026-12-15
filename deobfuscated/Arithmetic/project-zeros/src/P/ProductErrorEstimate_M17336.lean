module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.LogarithmicBlockBounds

theorem log_growth_bounds {T G N : ℝ} (a : ℕ) (hT : 100 ≤ T) (hG : T ^ (a + 8) ≤ G) (hN1 : 1 ≤ N)
    (hN : N ≤ 2 * T) :
    2 * (N * (G + 2)) ≤ G ^ 2 ∧
    N * G + 2000 * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / (T ^ (a + 3))⁻¹) ≤ G ^ 4 ∧
    8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) *
      Real.log (2 * (N * (G + 2)) / (T ^ (a + 3))⁻¹)) / ((T ^ (a + 3))⁻¹) ^ 3 ≤ G ^ 20 ∧
    20 * N * (T ^ (a + 3))⁻¹ ≤ (T ^ a)⁻¹ / 2 := by
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  have lie_103 : 0 ≤ N := by linarith
  have h_loc_10516 : 100 * T ≤ T ^ 2 := by
    calc 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT adj_101.le
      _ = T ^ 2 := by ring
  have polynomial_relation_iff : 10 ^ 4 ≤ T ^ 2 := by linarith
  have h_loc_23783 : 100 * T ^ 2 ≤ T ^ 3 := by
    calc 100 * T ^ 2 ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right hT (pow_nonneg adj_101.le 2)
      _ = T ^ 3 := by ring
  have combined_bound_eq : 10 ^ 4 * T ≤ T ^ 3 := by linarith
  have continuous_matrix_eq_2 : 10 ^ 4 * T ^ 3 ≤ T ^ 5 := by
    calc 10 ^ 4 * T ^ 3 ≤ T ^ 2 * T ^ 3 := mul_le_mul_of_nonneg_right polynomial_relation_iff (pow_nonneg adj_101.le 3)
      _ = T ^ 5 := by ring
  have h_le_4975 : 10 ^ 6 * T ^ 2 ≤ T ^ 5 := by linarith
  have mem_base_of_mem_dvr_localizations : 1 ≤ T ^ (a + 3) := one_le_pow₀ pol_110
  have exc_101 : 0 < T ^ (a + 3) := by linarith
  have h_loc_2815 : T ^ (a + 3) * T ^ 5 ≤ G := by
    calc T ^ (a + 3) * T ^ 5 = T ^ (a + 8) := by ring
      _ ≤ G := hG
  have h_le_5390 : 1 ≤ T ^ 5 := one_le_pow₀ pol_110
  have real_log_identity : T ^ 5 ≤ G := le_trans (le_mul_of_one_le_left (pow_nonneg adj_101.le 5) mem_base_of_mem_dvr_localizations) h_loc_2815
  have h_le_2945 : T ^ (a + 3) ≤ G := le_trans (le_mul_of_one_le_right exc_101.le h_le_5390) h_loc_2815
  have h_le_6769 : 8 * T ≤ T ^ 5 := by linarith
  have h_le_1643 : 8 * T * T ^ (a + 3) ≤ G := by
    calc 8 * T * T ^ (a + 3) = T ^ (a + 3) * (8 * T) := by ring
      _ ≤ T ^ (a + 3) * T ^ 5 := mul_le_mul_of_nonneg_left h_le_6769 exc_101.le
      _ ≤ G := h_loc_2815
  have hne_106 : 0 < G := by linarith
  have h_le_3696 : 8 * T ≤ G := by linarith
  have hS : N * (G + 2) ≤ 4 * T * G := by
    calc N * (G + 2) ≤ (2 * T) * (2 * G) := mul_le_mul hN (by linarith) (by linarith) (by linarith)
      _ = 4 * T * G := by ring
  have hS0 : 0 ≤ N * (G + 2) := mul_nonneg lie_103 (by linarith)
  have hS1 : 1 ≤ N * (G + 2) := one_le_mul_of_one_le_of_one_le hN1 (by linarith)
  have r1 : 2 * (N * (G + 2)) ≤ G ^ 2 := by
    have : 8 * T * G ≤ G * G := mul_le_mul_of_nonneg_right h_le_3696 hne_106.le
    nlinarith
  set X : ℝ := 2 * (N * (G + 2)) / (T ^ (a + 3))⁻¹ with h_loc_21112
  have hXe : X = 2 * (N * (G + 2)) * T ^ (a + 3) := by rw [h_loc_21112, div_inv_eq_mul]
  have hX1 : 1 ≤ X := by
    rw [hXe]
    exact one_le_mul_of_one_le_of_one_le (by linarith) mem_base_of_mem_dvr_localizations
  have h_loc_4101 : X ≤ G ^ 2 := by
    rw [hXe]
    calc 2 * (N * (G + 2)) * T ^ (a + 3) ≤ 2 * (4 * T * G) * T ^ (a + 3) :=
          mul_le_mul_of_nonneg_right (by linarith) exc_101.le
      _ = G * (8 * T * T ^ (a + 3)) := by ring
      _ ≤ G * G := mul_le_mul_of_nonneg_left h_le_1643 hne_106.le
      _ = G ^ 2 := by ring
  have hL : Real.log X ≤ G ^ 2 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_lt_325 : 0 ≤ Real.log X := Real.log_nonneg hX1
  have h_le_6183 : 0 ≤ 2 * T * (4 * T * G) := by
    have := mul_pos (mul_pos adj_101 adj_101) hne_106
    nlinarith
  have h_le_7064 : N * (N * (G + 2)) ≤ 2 * T * (4 * T * G) := mul_le_mul hN hS hS0 (by linarith)
  have hB : 2000 * N * (N * (G + 2)) * Real.log X ≤ G ^ 4 / 2 := by
    have com_109 := mul_le_mul h_le_7064 hL h_lt_325 h_le_6183
    have shifted_commutator_sandwich_eq_zero : 2000 * N * (N * (G + 2)) * Real.log X = 2000 * (N * (N * (G + 2)) * Real.log X) := by ring
    have mul_106 : 32000 * T ^ 2 ≤ G := by linarith
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 2000 * ((2 * T * (4 * T * G)) * G ^ 2) = (32000 * T ^ 2) * G ^ 3 / 2 := by ring
    have scaled_product_le_scaled_sq : (32000 * T ^ 2) * G ^ 3 ≤ G * G ^ 3 := mul_le_mul_of_nonneg_right mul_106 (pow_nonneg hne_106.le 3)
    have connected_invariant_open_comparison : G * G ^ 3 = G ^ 4 := by ring
    linarith
  have hA : N * G ≤ G ^ 4 / 2 := by
    have shifted_commutator_sandwich_eq_zero : N * G ≤ G * G := mul_le_mul_of_nonneg_right (by linarith) hne_106.le
    have mul_106 : 2 ≤ G * G := by nlinarith
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : G * G * 2 ≤ G * G * (G * G) := mul_le_mul_of_nonneg_left mul_106 (by positivity)
    nlinarith
  have r2 : N * G + 2000 * N * (N * (G + 2)) * Real.log X ≤ G ^ 4 := by linarith
  refine ⟨r1, r2, ?_, ?_⟩
  · have hD0 : 0 ≤ N * G + 2000 * N * (N * (G + 2)) * Real.log X :=
      add_nonneg (mul_nonneg lie_103 hne_106.le) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) lie_103) hS0) h_lt_325)
    have a1 : 8 * (N * (G + 2)) ≤ 8 * G ^ 2 := by
      have : 4 * T * G ≤ G * G := mul_le_mul_of_nonneg_right (by linarith) hne_106.le
      nlinarith
    have a2 : N ^ 3 ≤ G := by
      have h1 : N ^ 3 ≤ (2 * T) ^ 3 := pow_le_pow_left₀ lie_103 hN 3
      have h2 : (2 * T) ^ 3 = 8 * T ^ 3 := by ring
      linarith
    have le_one_sub_inv_mul : (T ^ (a + 3)) ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ exc_101.le h_le_2945 3
    have h_le_7418 : 8 ≤ G ^ 10 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ G) 10)
    have p1 : 0 ≤ 8 * (N * (G + 2)) := mul_nonneg (by norm_num) hS0
    have p2 : 0 ≤ N ^ 3 := pow_nonneg lie_103 3
    have projection_eq_of_bracket_eq_zero : 0 ≤ 8 * G ^ 2 * G := mul_nonneg (by positivity) hne_106.le
    have transpose_mul_form_eq_form_mul : 0 ≤ 8 * G ^ 2 * G * G ^ 4 := mul_nonneg projection_eq_of_bracket_eq_zero (by positivity)
    calc 8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) * Real.log X) / ((T ^ (a + 3))⁻¹) ^ 3
        = 8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) * Real.log X) * (T ^ (a + 3)) ^ 3 := by
          rw [inv_pow, div_inv_eq_mul]
      _ ≤ 8 * G ^ 2 * G * G ^ 4 * G ^ 3 :=
          mul_le_mul (mul_le_mul (mul_le_mul a1 a2 p2 (by positivity)) r2 hD0 projection_eq_of_bracket_eq_zero) le_one_sub_inv_mul
            (pow_nonneg exc_101.le 3) transpose_mul_form_eq_form_mul
      _ = 8 * G ^ 10 := by ring
      _ ≤ G ^ 10 * G ^ 10 := mul_le_mul_of_nonneg_right h_le_7418 (by positivity)
      _ = G ^ 20 := by ring
  · have hs0 : 0 < (T ^ a)⁻¹ := inv_pos.2 (pow_pos adj_101 a)
    have h3 : 20 * N * (T ^ 3)⁻¹ ≤ 1 / 2 := by
      rw [mul_inv_le_iff₀ (pow_pos adj_101 3)]
      linarith
    rw [pow_add, mul_inv]
    calc 20 * N * ((T ^ a)⁻¹ * (T ^ 3)⁻¹) = (T ^ a)⁻¹ * (20 * N * (T ^ 3)⁻¹) := by ring
      _ ≤ (T ^ a)⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left h3 hs0.le
      _ = (T ^ a)⁻¹ / 2 := by ring

theorem product_error_estimate {T : ℝ} (a : ℕ) (hT : 100 ≤ T) :
    (T ^ a)⁻¹ / 2 + (T ^ (a + 3))⁻¹ + T * (3 * (T ^ (a + 2))⁻¹) ≤ (T ^ a)⁻¹ := by
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  have h_ne_zero_192 : T ≠ 0 := adj_101.ne'
  have hs0 : 0 < (T ^ a)⁻¹ := inv_pos.2 (pow_pos adj_101 a)
  have h3 : (T ^ (a + 3))⁻¹ = (T ^ a)⁻¹ * (T ^ 3)⁻¹ := by rw [pow_add, mul_inv]
  have h2 : T * (3 * (T ^ (a + 2))⁻¹) = 3 * (T ^ a)⁻¹ * T⁻¹ := by
    rw [pow_add, mul_inv, sq, mul_inv,
      show T * (3 * ((T ^ a)⁻¹ * (T⁻¹ * T⁻¹))) = 3 * (T ^ a)⁻¹ * T⁻¹ * (T * T⁻¹) by ring,
      mul_inv_cancel₀ h_ne_zero_192, mul_one]
  have ist_101 : T⁻¹ ≤ 1 / 100 := by
    rw [inv_le_comm₀ adj_101 (by norm_num)]
    norm_num
    linarith
  have ite_102 : (T ^ 3)⁻¹ ≤ T⁻¹ := inv_anti₀ adj_101 (le_self_pow₀ pol_110 (by norm_num))
  rw [h3, h2]
  nlinarith [mul_le_mul_of_nonneg_left ite_102 hs0.le, mul_le_mul_of_nonneg_left ist_101 hs0.le]

end ExtendedRiemannHypothesis_1.BlockNormalForm.LogarithmicBlockBounds
