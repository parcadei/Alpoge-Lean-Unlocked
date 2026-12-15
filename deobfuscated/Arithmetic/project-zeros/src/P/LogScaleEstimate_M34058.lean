module

public import Mathlib

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.EquivariantLogBounds

theorem log_scale_estimate {d extension_set_of_finset valuation_filtration_piece block_fractional_action e₁ e G Λ M S₀ HeightAxioms S : ℝ} (exists_normalized_moment_derivative : 1 ≤ d) (hdc : d ≤ extension_set_of_finset) (hcM : extension_set_of_finset ≤ M)
    (hR1 : 1 ≤ valuation_filtration_piece) (h_loc_6413 : valuation_filtration_piece ≤ M) (hB0 : 0 ≤ block_fractional_action) (h_le_2943 : block_fractional_action ≤ M) (he₁ : 0 < e₁) (h_arg_10885 : e₁ ≤ 1)
    (h_le_7141 : 1 ≤ e₁ * M ^ 3) (he : 0 < e) (he1 : e ≤ 1) (h_mem_1342 : 1 ≤ e * M) (hne_106 : 0 ≤ G) (h_loc_3028 : G ≤ M) (hM : 100 ≤ M)
    (hΛ : M ^ 20 ≤ Λ) (h_loc_5334 : S₀ = d * (valuation_filtration_piece + 2))
    (h_loc_19150 : HeightAxioms = d * block_fractional_action + extension_set_of_finset * d * S₀ * Real.log (2 * S₀ / e₁)) (hS : S = 2 * S₀ + G + 2 * e) :
    d * (8 * S₀ * d ^ 3 * HeightAxioms) / e ^ 3 ≤ Λ ∧
      d * (HeightAxioms + G + extension_set_of_finset * S * (2 * S / e)) / (e ^ 2 / (8 * S) * Λ) ≤ 1 / 2 := by
  have hM1 : 1 ≤ M := by linarith
  have first_period_eq : 0 < M := by linarith
  have has_matrix_derivative_at_ratio : 0 ≤ d := by linarith
  have h_loc_23842 : d ≤ M := hdc.trans hcM
  have hc0 : 0 ≤ extension_set_of_finset := by linarith
  have h_le_277 : 0 < S₀ := by rw [h_loc_5334]; positivity
  have h_le_780 : S₀ ≤ 3 * M ^ 2 := by rw [h_loc_5334]; nlinarith
  have h_le_4180 : e₁⁻¹ ≤ M ^ 3 := by
    rw [inv_eq_one_div, div_le_iff₀ he₁]; linarith [mul_comm e₁ (M ^ 3)]
  have h_loc_7060 : e⁻¹ ≤ M := by
    rw [inv_eq_one_div, div_le_iff₀ he]; linarith [mul_comm e M]
  have h_le_2798 : 0 ≤ e⁻¹ := inv_nonneg.2 he.le
  have tan_101 : 0 < 2 * S₀ / e₁ := by positivity
  have hle_124 : 0 ≤ Real.log (2 * S₀ / e₁) := Real.log_nonneg (by rw [le_div_iff₀ he₁]; nlinarith)
  have hq : 2 * S₀ / e₁ ≤ 6 * M ^ 5 := by
    rw [div_eq_mul_inv]
    calc 2 * S₀ * e₁⁻¹ ≤ (2 * (3 * M ^ 2)) * M ^ 3 :=
          mul_le_mul (by linarith) h_le_4180 (inv_nonneg.2 he₁.le) (by positivity)
      _ = 6 * M ^ 5 := by ring
  have exh_100 : Real.log (2 * S₀ / e₁) ≤ 6 * M ^ 5 := by
    have := Real.log_le_sub_one_of_pos tan_101; linarith
  have h_le_3381 : 0 ≤ HeightAxioms := by rw [h_loc_19150]; positivity
  have h_le_463 : HeightAxioms ≤ 19 * M ^ 9 := by
    rw [h_loc_19150]
    have h1 : d * block_fractional_action ≤ M * M := mul_le_mul h_loc_23842 h_le_2943 hB0 first_period_eq.le
    have h2 : extension_set_of_finset * d * S₀ * Real.log (2 * S₀ / e₁) ≤ M * M * (3 * M ^ 2) * (6 * M ^ 5) :=
      mul_le_mul (mul_le_mul (mul_le_mul hcM h_loc_23842 has_matrix_derivative_at_ratio first_period_eq.le) h_le_780 h_le_277.le (by positivity)) exh_100 hle_124
        (by positivity)
    have h3 : M * M ≤ M ^ 9 := by
      rw [← pow_two]; exact pow_le_pow_right₀ hM1 (by norm_num)
    have h4 : M * M * (3 * M ^ 2) * (6 * M ^ 5) = 18 * M ^ 9 := by ring
    linarith
  constructor
  · have hnum : d * (8 * S₀ * d ^ 3 * HeightAxioms) ≤ M * (8 * (3 * M ^ 2) * M ^ 3 * (19 * M ^ 9)) :=
      mul_le_mul h_loc_23842 (mul_le_mul (mul_le_mul (by linarith) (pow_le_pow_left₀ has_matrix_derivative_at_ratio h_loc_23842 3) (by positivity)
        (by positivity)) h_le_463 h_le_3381 (by positivity)) (by positivity) first_period_eq.le
    have h_loc_2967 : (456 : ℝ) ≤ M ^ 2 := by nlinarith
    calc d * (8 * S₀ * d ^ 3 * HeightAxioms) / e ^ 3 = d * (8 * S₀ * d ^ 3 * HeightAxioms) * e⁻¹ ^ 3 := by
          rw [div_eq_mul_inv, inv_pow]
      _ ≤ (M * (8 * (3 * M ^ 2) * M ^ 3 * (19 * M ^ 9))) * M ^ 3 :=
          mul_le_mul hnum (pow_le_pow_left₀ h_le_2798 h_loc_7060 3) (by positivity) (by positivity)
      _ = 456 * M ^ 18 := by ring
      _ ≤ M ^ 2 * M ^ 18 := mul_le_mul_of_nonneg_right h_loc_2967 (by positivity)
      _ = M ^ 20 := by ring
      _ ≤ Λ := hΛ
  · have h_loc_10984 : M ≤ M ^ 2 := by nlinarith
    have hSM : S ≤ 8 * M ^ 2 :=     by rw [hS]; linarith
    have hS0 : 0 < S := by rw [hS]; positivity
    have h_le_3902 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
    have h_le_950 : 2 * S / e ≤ 16 * M ^ 3 := by
      rw [div_eq_mul_inv]
      calc 2 * S * e⁻¹ ≤ (2 * (8    * M ^ 2)) * M := mul_le_mul (by linarith) h_loc_7060 h_le_2798 (by positivity)
        _ = 16 * M ^ 3 := by ring
    have h_le_5049 : 0 ≤ 2 * S / e := by positivity
    have h_mem_621 : extension_set_of_finset * S * (2 * S / e) ≤ M * (8 * M ^ 2) * (16 * M ^ 3) :=
      mul_le_mul (mul_le_mul hcM    hSM hS0.le first_period_eq.le) h_le_950 h_le_5049 (by positivity)
    have rational_field_compatibility : G ≤ M ^ 9 := h_loc_3028.trans (le_self_pow₀ hM1 (by norm_num))
    have h_loc_17018 : M ^ 6 ≤ M ^ 9 := pow_le_pow_right₀ hM1 (by norm_num)
    have combine_arithmetic_bounds : HeightAxioms + G + extension_set_of_finset * S * (2 * S / e) ≤ 148 * M ^ 9 := by nlinarith
    have h_loc_2407 : 0 ≤ HeightAxioms + G + extension_set_of_finset * S * (2 * S / e) := by positivity
    have hA : d * (HeightAxioms + G + extension_set_of_finset * S * (2 * S / e)) ≤ M * (148 * M ^ 9) := mul_le_mul h_loc_23842 combine_arithmetic_bounds h_loc_2407 first_period_eq.le
    have h_loc_565 : (2 * 9472 : ℝ) ≤ M ^ 6 := by
      have : (100 : ℝ) ^ 6 ≤ M ^    6 := pow_le_pow_left₀ (by norm_num) hM 6
      linarith
    have key : d * (HeightAxioms + G + extension_set_of_finset * S * (2 * S / e)) * (8 * S) * e⁻¹ ^ 2 ≤ Λ / 2 := by
      calc d * (HeightAxioms + G + extension_set_of_finset * S * (2 * S / e)) * (8 * S) * e⁻¹ ^ 2
          ≤ (M * (148 * M ^ 9))     * (8 * (8 * M ^ 2)) * M ^ 2 :=
            mul_le_mul (mul_le_mul  hA (by linarith) (by positivity) (by positivity))
              (pow_le_pow_left₀     h_le_2798 h_loc_7060 2) (by positivity) (by positivity)
        _ = 9472 * M ^ 14 := by     ring
        _ ≤ M ^ 6 * M ^ 14 / 2 :=   by
          have := mul_le_mul_of_nonneg_right h_loc_565 (pow_pos first_period_eq 14).le
          linarith
        _ = M ^ 20 / 2 := by ring
        _ ≤ Λ / 2 := by linarith
    have h_loc_23496 : e ≠ 0 := he.ne'
    have h_loc_22759 : S ≠ 0 := hS0.ne'
    rw [div_le_iff₀ (by positivity)]
    have hk : 0 ≤ e ^ 2 / (8 * S)   := by positivity
    generalize d * (HeightAxioms + G + extension_set_of_finset * S * (2 * S / e)) = A at key ⊢
    have local_valuation_transfer_of_variable_family : A = A * (8 * S) * e⁻¹ ^ 2 * (e ^ 2 / (8 * S)) := by
      field_simp
    calc A = A * (8 * S) * e⁻¹ ^    2 * (e ^ 2 / (8 * S)) := local_valuation_transfer_of_variable_family
      _ ≤ (Λ / 2) * (e ^ 2 / (8     * S)) := mul_le_mul_of_nonneg_right key hk
      _ = 1 / 2 * (e ^ 2 / (8 *     S) * Λ) := by ring

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.EquivariantLogBounds
