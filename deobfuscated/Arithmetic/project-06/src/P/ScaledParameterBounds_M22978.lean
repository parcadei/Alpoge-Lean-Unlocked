import Mathlib

namespace w_arith.AllDegreesForm_1

theorem scaled_parameter_bounds {a k n₀ w : ℕ} {B D L h : ℝ} (ha : 1 ≤ a) (hk : 16 * a ≤ k) (hn : n₀ + 1 ≤ k) (hw : w ≤ k)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hL : 1 ≤ L) (hh : 4 * (k * (D + 1) * (B + 1)) * L ≤ h) :
    0 < 8 * a * h ∧ L ≤ h ∧ B * L ≤ 8 * a * h ∧ (h + L) / (8 * a * h) * a ≤ 1 / 4 ∧
      (h + L) / (8 * a * h) * n₀ + 1 / k ≤ (n₀ + 1 : ℕ) * ((h - L) / (8 * a * h)) ∧
      D * (1 + L) + 2 * w * (h + L) ≤ k * (8 * a * h) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hk' : (16 : ℝ) * a ≤ k := by exact_mod_cast hk
  have hn' : (n₀ : ℝ) + 1 ≤ k := by exact_mod_cast hn
  have hw' : (w : ℝ) ≤ k := by exact_mod_cast hw
  have val_151 : (16 : ℝ) ≤ k := by linarith
  have hP1 : (k : ℝ) ≤ k * (D + 1) * (B + 1) := by
    have : (1 : ℝ) ≤ (D + 1) * (B + 1) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    nlinarith
  have hP2 : 16 * (D + 1) ≤ k * (D + 1) * (B + 1) := by
    have : (D + 1) ≤ (D + 1) * (B + 1) := le_mul_of_one_le_right (by linarith) (by linarith)
    nlinarith
  have h_loc_4302 : 16 * (B + 1) ≤ k * (D + 1) * (B + 1) := by
    have : (B + 1) ≤ (D + 1) * (B + 1) := le_mul_of_one_le_left (by linarith) (by linarith)
    nlinarith
  have h_lt_325 : (0 : ℝ) ≤ L := by linarith
  have h_le_3510 : 4 * k * L ≤ h := le_trans (by nlinarith) hh
  have hDL : 64 * (D + 1) * L ≤ h := le_trans (by nlinarith) hh
  have h_loc_12207 : 64 * (B + 1) * L ≤ h := le_trans (by nlinarith) hh
  have h_loc_25219 : L ≤ h := by nlinarith
  have log_height_linear_family : 0 < h := by linarith
  have blo_104 : 0 < 8 * a * h := by positivity
  refine ⟨blo_104, h_loc_25219, by nlinarith, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ blo_104]
    nlinarith
  · have matrix_comparison_of_local_data : (0 : ℝ) < k := by linarith
    have e : (h + L) / (8 * a * h)    * n₀ + 1 / k = (n₀ * (h + L) + 8 * a * h / k) / (8 * a * h) := by
      field_simp
    rw [e, mul_div_assoc', div_le_div_iff_of_pos_right blo_104]
    have h1 : 8 * a * h / k ≤ h /     2 := by
      rw [div_le_iff₀ matrix_comparison_of_local_data]
      nlinarith
    push_cast
    nlinarith
  · have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
    have e1 : D * (1 + L) ≤ h := by nlinarith [mul_le_mul_of_nonneg_left hL hD]
    have e2 : 2 * w * (h + L) ≤ 4 * k * h := by nlinarith [mul_le_mul_of_nonneg_left h_loc_25219 hw0]
    have h_loc_10353 : (0 : ℝ) ≤ k * h := by positivity
    have spe_100 : 8 * k * h ≤ k * (8 * a * h) := by nlinarith [mul_le_mul_of_nonneg_left ha' h_loc_10353]
    nlinarith

end w_arith.AllDegreesForm_1
