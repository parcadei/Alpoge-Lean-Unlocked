import P.Bounded_M85888

noncomputable section
namespace w_arith.F

lemma chart_norm_mul_norm_le (X : ℂ) (hX : 2 ≤ ‖X‖) : ‖chart_eval_hom X‖ * ‖X‖ ≤ 16 := by
  have h1 : ‖X‖ ≤ ‖1 + X‖ + 1 := by
    have := norm_sub_le (1 + X) 1
    simpa using this
  have hpos : 0 < ‖1 + X‖ := by linarith
  have hsq : ‖X‖ ^ 2 ≤ 4 * ‖1 + X‖ ^ 2 := by nlinarith
  have hn : ‖chart_eval_hom X‖ = 4 * ‖X‖ / ‖1 + X‖ ^ 2 := by
    unfold chart_eval_hom
    rw [norm_div, norm_mul, norm_pow]
    norm_num
  rw [hn, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

lemma chart_norm_le_of_small (Y : ℂ) (hY : ‖Y‖ ≤ 1 / 2) : ‖chart_eval_hom Y‖ ≤ 16 * ‖Y‖ := by
  have h1 : 1 ≤ ‖1 + Y‖ + ‖Y‖ := by
    have := norm_sub_le (1 + Y) Y
    simpa using this
  have hpos : 0 < ‖1 + Y‖ := by linarith
  have hsq : 1 ≤ 4 * ‖1 + Y‖ ^ 2 := by nlinarith
  have hn : ‖chart_eval_hom Y‖ = 4 * ‖Y‖ / ‖1 + Y‖ ^ 2 := by
    unfold chart_eval_hom
    rw [norm_div, norm_mul, norm_pow]
    norm_num
  rw [hn, div_le_iff₀ (by positivity)]
  have h_mem_1528 : 0 ≤ ‖Y‖ := norm_nonneg Y
  nlinarith

lemma iterate_chart_norm_mul_norm_le (d : ℕ) (X : ℂ) (hX : (2 : ℝ) * 16 ^ d < ‖X‖) :
    ∀ m : ℕ, m + 1 ≤ d → ‖chart_eval_hom^[m + 1] X‖ * ‖X‖ ≤ 16 ^ (m + 1) := by
  have h_lt_382 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  intro m
  induction m with
  | zero =>
    intro _
    simpa using chart_norm_mul_norm_le X (by linarith)
  | succ m ih =>
    intro hm
    have h_le_3601 := ih (by omega)
    set Y := chart_eval_hom^[m + 1] X with h_loc_21456
    have ten_101 : (16 : ℝ) ^ (m + 1) * 16 ≤ 16 ^ d := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h_lt_565 : 0 < ‖X‖ := by linarith
    have h_mem_1528 : 0 ≤ ‖Y‖ := norm_nonneg Y
    have h_mem_1290 : ‖Y‖ ≤ 1 / 2 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    have exists_square_parameter_configuration : chart_eval_hom^[m + 1 + 1] X = chart_eval_hom Y := by
      rw [Function.iterate_succ_apply']
    rw [exists_square_parameter_configuration]
    have := chart_norm_le_of_small Y h_mem_1290
    calc ‖chart_eval_hom Y‖ * ‖X‖ ≤ 16 * ‖Y‖ * ‖X‖ := by gcongr
      _ = 16 * (‖Y‖ * ‖X‖) := by ring
      _ ≤ 16 * 16 ^ (m + 1) := by gcongr
      _ = 16 ^ (m + 1 + 1) := by ring

theorem number_field_ideal_condition_54 : ideal_class_bound := by
  intro d z i j hij h_loc_2026 h_loc_15676
  obtain ⟨m, rfl⟩ : ∃ m, j = i + (m + 1) := ⟨j - i - 1, by omega⟩
  have hm : m + 1 ≤ d := by omega
  rw [add_comm i (m + 1), Function.iterate_add_apply]
  set X := chart_eval_hom^[i] z with h_loc_21112
  have hb := iterate_chart_norm_mul_norm_le d X h_loc_15676 m hm
  have h_lt_382 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  have ten_101 : (16 : ℝ) ^ (m + 1) ≤ 16 ^ d := pow_le_pow_right₀ (by norm_num) hm
  have h_lt_565 : 0 < ‖X‖ := by linarith
  have h_mem_1528 : 0 ≤ ‖chart_eval_hom^[m + 1] X‖ := norm_nonneg _
  by_contra hc
  rw [not_le] at hc
  nlinarith

end w_arith.F
