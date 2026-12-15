module

public import P.AdjointInvariantProjector_M93831

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.NonnegativeLog

theorem log_size_power_bound {S bounded_range_condition T z L : ℝ} (k : ℕ) (hS : 100 ≤ S) (hN1 : 1 ≤ bounded_range_condition) (h_loc_17465 : bounded_range_condition ≤ T)
    (hT : Real.log T ≤ z) (hz : z ≤ S) (h_lt_325 : 1 ≤ L) (hL : L ≤ 2 * S ^ 7) :
    2000 * (L * (2 * bounded_range_condition * S ^ k + 2)) * Real.log (2 * (L * (2 * bounded_range_condition * S ^ k + 2)) / (S ^ 10)⁻¹) ≤
      bounded_range_condition * S ^ (2 * k + 30) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_mem_2526 : (1 : ℝ) ≤ S ^ k := one_le_pow₀ hS1
  have h_le_5725 : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ hS1
  have hA : L * (2 * bounded_range_condition * S ^ k + 2) ≤ 8 * bounded_range_condition * S ^ (k + 7) := by
    have h1 : 2 * bounded_range_condition * S ^ k + 2 ≤ 4 * bounded_range_condition * S ^ k := by nlinarith
    calc L * (2 * bounded_range_condition * S ^ k + 2) ≤ (2 * S ^ 7) * (4 * bounded_range_condition * S ^ k) := by gcongr
      _ = 8 * bounded_range_condition * S ^ (k + 7) := by ring
  have h_ne_zero_861 : 1 ≤ L * (2 * bounded_range_condition * S ^ k + 2) := by
    have h2 : (1 : ℝ) ≤ 2 * bounded_range_condition * S ^ k + 2 := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ bounded_range_condition) (by linarith : (0 : ℝ) ≤ S ^ k)]
    exact one_le_mul_of_one_le_of_one_le h_lt_325 h2
  have hx : 2 * (L * (2 * bounded_range_condition * S ^ k + 2)) / (S ^ 10)⁻¹ ≤ 16 * bounded_range_condition * S ^ (k + 17) := by
    rw [div_inv_eq_mul]
    calc 2 * (L * (2 * bounded_range_condition * S ^ k + 2)) * S ^ 10 ≤ 2 * (8 * bounded_range_condition * S ^ (k + 7)) * S ^ 10 := by gcongr
      _ = 16 * bounded_range_condition * S ^ (k + 17) := by ring
  have hx1 : 1 ≤ 2 * (L * (2 * bounded_range_condition * S ^ k + 2)) / (S ^ 10)⁻¹ := by
    rw [div_inv_eq_mul]; nlinarith
  have hle_124 : 0 ≤ Real.log (2 * (L * (2 * bounded_range_condition * S ^ k + 2)) / (S ^ 10)⁻¹) := Real.log_nonneg hx1
  have exh_100 : Real.log (2 * (L * (2 * bounded_range_condition * S ^ k + 2)) / (S ^ 10)⁻¹) ≤ Real.log (16 * bounded_range_condition * S ^ (k + 17)) :=
    Real.log_le_log (by linarith) hx
  have h_loc_5194 : Real.log (16 * bounded_range_condition * S ^ (k + 17)) = Real.log 16 + Real.log bounded_range_condition + ((k : ℝ) + 17) * Real.log S := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  have h_le_4203 : Real.log 16 ≤ S := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by linarith)
  have h_ne_zero_180 : Real.log bounded_range_condition ≤ S := (Real.log_le_log (by linarith) h_loc_17465).trans (hT.trans hz)
  have h_mem_1551 : Real.log S ≤ S := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_le_6483 : 0 ≤ Real.log S := Real.log_nonneg hS1
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_loc_23286 : Real.log (2 * (L * (2 * bounded_range_condition * S ^ k + 2)) / (S ^ 10)⁻¹) ≤ ((k : ℝ) + 19) * S := by
    have : ((k : ℝ) + 17) * Real.log S ≤ ((k : ℝ) + 17) * S := mul_le_mul_of_nonneg_left h_mem_1551 (by linarith)
    linarith
  have hk : ((k : ℝ) + 19) ≤ S ^ (k + 19) := by
    have h2 : ((k + 19 : ℕ) : ℝ) < 2 ^ (k + 19) := by exact_mod_cast Nat.lt_two_pow_self
    calc (k : ℝ) + 19 = ((k + 19 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 2 ^ (k + 19) := h2.le
      _ ≤ S ^ (k + 19) := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have root_relations : (16000 : ℝ) ≤ S ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 3
    norm_num at this ⊢; linarith
  calc 2000 * (L * (2 * bounded_range_condition * S ^ k + 2)) * Real.log (2 * (L * (2 * bounded_range_condition * S ^ k + 2)) / (S ^ 10)⁻¹)
      ≤ 2000 * (8 * bounded_range_condition * S ^ (k + 7)) * (S ^ (k + 19) * S) := by
        gcongr
        exact h_loc_23286.trans (mul_le_mul_of_nonneg_right hk (by linarith))
    _ = 16000 * (bounded_range_condition * S ^ (2 * k + 27)) := by ring
    _ ≤ S ^ 3 * (bounded_range_condition * S ^ (2 * k + 27)) := by gcongr
    _ = bounded_range_condition * S ^ (2 * k + 30) := by ring

theorem absorb_polynomial_terms {S M bounded_range_condition β : ℝ} (h_arg_6443 h_arg_10760 : ℕ) (h_loc_2220 : 100 ≤ S) (lie_103 : 0 ≤ bounded_range_condition) (hNM : bounded_range_condition ≤ M)
    (h_le_1699 : 1 ≤ β) :
    2 * M * β * S ^ h_arg_6443 + 2 * bounded_range_condition * β * S ^ h_arg_10760 + bounded_range_condition * S ^ (2 * h_arg_10760 + 30) ≤
      2 * M * β * S ^ (h_arg_6443 + 2 * h_arg_10760 + 33) := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have ten_101 : ∀ m, m + 1 ≤ h_arg_6443 + 2 * h_arg_10760 + 33 → S ^ m * 100 ≤ S ^ (h_arg_6443 + 2 * h_arg_10760 + 33) := fun m hm =>
    calc S ^ m * 100 ≤ S ^ m * S := mul_le_mul_of_nonneg_left h_loc_2220 (pow_nonneg hS0.le m)
      _ = S ^ (m + 1) := (pow_succ S m).symm
      _ ≤ S ^ (h_arg_6443 + 2 * h_arg_10760 + 33) := pow_le_pow_right₀ hS1 hm
  have h_ne_zero_1056 : 0 < β := by linarith
  have first_period_eq : 0 ≤ M := lie_103.trans hNM
  have h_le_6692 : 0 ≤ M * β := mul_nonneg first_period_eq h_ne_zero_1056.le
  have h_loc_5238 : 0 ≤ bounded_range_condition * β := mul_nonneg lie_103 h_ne_zero_1056.le
  have hP0 : 0 ≤ S ^ (h_arg_6443 + 2 * h_arg_10760 + 33) := pow_nonneg hS0.le _
  have p1 := mul_le_mul_of_nonneg_left (ten_101 h_arg_6443 (by omega)) h_le_6692
  have p2 := mul_le_mul_of_nonneg_left (ten_101 h_arg_10760 (by omega)) h_loc_5238
  have projection_eq_of_bracket_eq_zero := mul_le_mul_of_nonneg_left (ten_101 (2 * h_arg_10760 + 30) (by omega)) lie_103
  have transpose_mul_form_eq_form_mul := mul_le_mul_of_nonneg_right hNM (mul_nonneg h_ne_zero_1056.le hP0)
  have h_le_7397 : bounded_range_condition ≤ M * β := hNM.trans (le_mul_of_one_le_right first_period_eq h_le_1699)
  have closed_pair_orbit_bound := mul_le_mul_of_nonneg_right h_le_7397 hP0
  have mul_vec_mem := mul_nonneg h_le_6692 hP0
  linarith

theorem sum_inverse_power_errors {Λ M β S : ℝ} (h_loc_2220 : 100 ≤ S) (hE : 0 ≤ Λ * M * β) :
    Λ * M * β / S ^ 4 + 4 * (Λ * M * β / S ^ 4) + 48 * (Λ * M * β / S ^ 8) + 2 * (Λ * M * β / S ^ 5) ≤
      Λ * M * β / S ^ 3 := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have hu : 0 ≤ Λ * M * β / S ^ 3 := div_nonneg hE (pow_nonneg hS0.le 3)
  have height_ratio_le : ∀ k : ℕ, 4 ≤ k → Λ * M * β / S ^ k ≤ Λ * M * β / S ^ 3 / 100 := fun k hk => by
    rw [div_div]
    apply div_le_div_of_nonneg_left hE (by positivity)
    calc S ^ 3 * 100 ≤ S ^ 3 * S := mul_le_mul_of_nonneg_left h_loc_2220 (pow_nonneg hS0.le 3)
      _ = S ^ 4 := by ring
      _ ≤ S ^ k := pow_le_pow_right₀ hS1 hk
  linarith [height_ratio_le 4 le_rfl, height_ratio_le 5 (by norm_num), height_ratio_le 8 (by norm_num)]

end ExtendedRiemannHypothesis_1.NonnegativeLog

end
