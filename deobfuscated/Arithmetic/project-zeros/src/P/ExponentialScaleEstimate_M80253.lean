module
public import P.NumberFieldApproximationData_M04769

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate.FiniteLogarithmicBounds

theorem exponential_scale_estimate {n eq₁ G : ℕ} {C₂ h_arg_4863 X : ℝ} (hC₂ : 0 ≤ C₂) (h_lt_236 : 0 ≤ h_arg_4863) (hL : 700 ≤ Real.log n)
    (h1 : (C₂ + 4 + 2 * h_arg_4863) * n * Real.log n ≤ eq₁ * Real.log 2) (h_loc_24386 : 0 < X)
    (hX : X ≤ Real.exp 1 * (n : ℝ) ^ h_arg_4863) (hG : (G : ℝ) + 1 ≤ C₂ * Real.log n + 2) :
    eq₁ - 3 * (1200 * n) - 6 * n + 3 * (1200 * n) + 6 * n ≤ eq₁ ∧
      (n : ℝ) * Real.log (8 * X) + n ≤ ((eq₁ - 3 * (1200 * n) - 6 * n : ℕ) : ℝ) * Real.log 2 ∧
      6 * n + (G + 1) * n + 2 * n ≤ eq₁ - 3 * (1200 * n) - 6 * n ∧ n ≤ eq₁ := by
  have exc_100 := Real.log_two_gt_d9
  have h_loc_11107 := Real.log_two_lt_d9
  have h_lt_262 : 0 < Real.log 2 := by linarith
  have hnpos : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.cast_zero, Real.log_zero] at hL; linarith
    · exact_mod_cast h
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := hnpos.le
  have h_le_1351 : (n : ℝ) * Real.log 2 ≤ n * 0.6931471808 := mul_le_mul_of_nonneg_left h_loc_11107.le form_nonneg_of_mem
  have four_mul_sq_le_size : 0 ≤ (n : ℝ) * Real.log n := mul_nonneg form_nonneg_of_mem (by linarith)
  have h_loc_582 : 700 * (n : ℝ) ≤ n * Real.log n := by nlinarith
  have h_le_5771 : 0 ≤ C₂ * (n * Real.log n) := mul_nonneg hC₂ four_mul_sq_le_size
  have h_le_4385 : 0 ≤ h_arg_4863 * (n * Real.log n) := mul_nonneg h_lt_236 four_mul_sq_le_size
  have e1 : (C₂ + 4 + 2 * h_arg_4863) * n * Real.log n = C₂ * (n * Real.log n) + 4 * (n * Real.log n) +
      2 * (h_arg_4863 * (n * Real.log n)) := by ring
  have hA : (C₂ * (n * Real.log n) + 4000 * n) * Real.log 2 ≤ eq₁ * Real.log 2 := by
    have t1 : C₂ * (n * Real.log n) * Real.log 2 ≤ C₂ * (n * Real.log n) :=
      mul_le_of_le_one_right h_le_5771 (by linarith)
    nlinarith
  have hA' : C₂ * (n * Real.log n) + 4000 * n ≤ eq₁ := le_of_mul_le_mul_right hA h_lt_262
  have hN : 3 * (1200 * n) + 6 * n ≤ eq₁ := by
    have : ((3 * (1200 * n) + 6 * n : ℕ) : ℝ) ≤ eq₁ := by push_cast; linarith
    exact_mod_cast this
  have hcast : ((eq₁ - 3 * (1200 * n) - 6 * n : ℕ) : ℝ) = eq₁ - 3606 * n := by
    rw [Nat.sub_sub, Nat.cast_sub hN]; push_cast; ring
  refine ⟨by omega, ?_, ?_, by omega⟩
  · rw [hcast]
    have h_le_3053 : Real.log X ≤ 1 + h_arg_4863 * Real.log n := by
      have h := Real.log_le_log h_loc_24386 hX
      rwa [Real.log_mul (Real.exp_pos 1).ne' (Real.rpow_pos_of_pos hnpos _).ne', Real.log_exp,
        Real.log_rpow hnpos] at h
    have h_loc_9582 : Real.log (8 * X) = 3 * Real.log 2 + Real.log X := by
      rw [Real.log_mul (by norm_num) h_loc_24386.ne', show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
    rw [h_loc_9582]
    have matrix_submodule_bound_combined := mul_le_mul_of_nonneg_left h_le_3053 form_nonneg_of_mem
    nlinarith
  · have : ((6 * n + (G + 1) * n + 2 * n : ℕ) : ℝ) ≤ ((eq₁ - 3 * (1200 * n) - 6 * n : ℕ) : ℝ) := by
      rw [hcast]; push_cast
      have valuation_of_lie_reduction_1 : ((G : ℝ) + 1) * n ≤ (C₂ * Real.log n + 2) * n := mul_le_mul_of_nonneg_right hG form_nonneg_of_mem
      nlinarith
    exact_mod_cast this

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate.FiniteLogarithmicBounds
