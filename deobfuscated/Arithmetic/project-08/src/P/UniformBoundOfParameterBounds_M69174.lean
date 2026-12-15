module
public import P.AnalyticTruncationOrder_M64584

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.ContinuousFamily

open Real

private lemma analytic_growth_factor_exp_bound {p N T : ℕ} {l w : ℝ} (hl : 0 ≤ l) (hw : 0 < w)
    (hwl : w⁻¹ ≤ exp (l / 100)) (mat_106 : (p : ℝ) ≤ exp (l / 100)) (h_lt_359 : N ≤ p ^ 4) :
    analytic_growth_factor p N T l w ≤ 2 * exp (4 * (l / 100) + (4 * (l / 100) + T + l) +
      2 * (4 * (l / 100) + 150 * l * (l ^ 7) ^ 2)) := by
  have h_le_3848 : (p : ℝ) ^ 4 ≤ exp (4 * (l / 100)) := by
    calc (p : ℝ) ^ 4 ≤ exp (l / 100) ^ 4 := by gcongr
      _ = exp (4 * (l / 100)) := by rw [← Real.exp_nat_mul]; norm_num
  have hN : (N : ℝ) ≤ exp (4 * (l / 100)) :=
    le_trans (by exact_mod_cast h_lt_359) h_le_3848
  have h2 : (2 : ℝ) ^ T ≤ exp T := by
    calc (2 : ℝ) ^ T ≤ exp 1 ^ T := by
          gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = exp T := by rw [← Real.exp_nat_mul, mul_one]
  have hlo_148 : ((p : ℝ) / w) ^ 2 ≤ exp (4 * (l / 100)) := by
    calc ((p : ℝ) / w) ^ 2 = ((p : ℝ) * w⁻¹) ^ 2 := by rw [div_eq_mul_inv]
      _ ≤ (exp (l / 100) * exp (l / 100)) ^ 2 := by
          gcongr
      _ = exp (4 * (l / 100)) := by rw [← Real.exp_add, ← Real.exp_nat_mul]; ring_nf
  have hX : (p : ℝ) ^ 4 * (N * 2 ^ T * exp l) *
      (((p : ℝ) / w) ^ 2 * exp (150 * l * (l ^ 7) ^ 2)) ^ 2 ≤
      exp (4 * (l / 100) + (4 * (l / 100) + T + l) + 2 * (4 * (l / 100) + 150 * l * (l ^ 7) ^ 2)) := by
    calc _ ≤ exp (4 * (l / 100)) * (exp (4 * (l / 100)) * exp T * exp l) *
          (exp (4 * (l / 100)) * exp (150 * l * (l ^ 7) ^ 2)) ^ 2 := by gcongr
      _ = _ := by rw [sq]; simp only [← Real.exp_add]; ring_nf
  have h1 : 1 ≤ exp (4 * (l / 100) + (4 * (l / 100) + T + l) +
      2 * (4 * (l / 100) + 150 * l * (l ^ 7) ^ 2)) := Real.one_le_exp (by positivity)
  unfold analytic_growth_factor
  linarith

private lemma normalized_growth_factor_bound {p N T : ℕ} {l w : ℝ} (hl : 10 ^ 8 ≤ l) (hw : 0 < w)
    (hwl : w⁻¹ ≤ exp (l / 100)) (mat_106 : (p : ℝ) ≤ exp (l / 100)) (h_lt_359 : N ≤ p ^ 4)
    (hT : l ^ 15 ≤ T) :
    5 * analytic_growth_factor p N T l w / exp (-(3 * l ^ 2 * T)) ≤ exp (4 * l ^ 2 * T) := by
  have hM := analytic_growth_factor_exp_bound (T := T) (by linarith) hw hwl mat_106 h_lt_359
  set Q := 4 * (l / 100) + (4 * (l / 100) + T + l) + 2 * (4 * (l / 100) + 150 * l * (l ^ 7) ^ 2)
    with h_loc_22225
  have level_ne_one : 1 ≤ l := by linarith
  have hll : l ≤ l ^ 15 := le_self_pow₀ level_ne_one (by norm_num)
  have pol_110 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ level_ne_one) hT
  have exc_100 : (10 : ℝ) ^ 16 ≤ l ^ 2 := by
    calc (10 : ℝ) ^ 16 = (10 ^ 8) ^ 2 := by norm_num
      _ ≤ l ^ 2 := by gcongr
  have hQ : 9 + Q + 3 * l ^ 2 * T ≤ 4 * l ^ 2 * T := by
    have h_loc_1603 : 150 * l * (l ^ 7) ^ 2 = 150 * l ^ 15 := by ring
    have h_lt_382 : (10 : ℝ) ^ 16 * T ≤ l ^ 2 * T := by gcongr
    rw [h_loc_22225, h_loc_1603]
    linarith
  have h5 : 5 * analytic_growth_factor p N T l w ≤ exp 9 * exp Q := by
    have hlo_156 : (10 : ℝ) ≤ exp 9 := by linarith [Real.add_one_le_exp (9 : ℝ)]
    nlinarith [mul_le_mul_of_nonneg_right hlo_156 (exp_pos Q).le]
  rw [Real.exp_neg, div_inv_eq_mul]
  calc 5 * analytic_growth_factor p N T l w * exp (3 * l ^ 2 * T) ≤ exp 9 * exp Q * exp (3 * l ^ 2 * T) :=
        mul_le_mul_of_nonneg_right h5 (exp_pos _).le
    _ = exp (9 + Q + 3 * l ^ 2 * T) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ exp (4 * l ^ 2 * T) := Real.exp_le_exp.mpr hQ

private lemma uni_113 {T : ℕ} {l : ℝ} (hl : 0 < l) :
    ((2 * (analytic_truncation_order l T * (2 * T)) : ℕ) : ℝ) ≤ 4 * T * (2 * (T / l ^ 5) + 3) := by
  have hc : (⌈l ^ 2 * T / l ^ 7⌉₊ : ℝ) < T / l ^ 5 + 1 := by
    have h : l ^ 2 * T / l ^ 7 = T / l ^ 5 := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [← h]
    exact Nat.ceil_lt_add_one (by positivity)
  have adj_101 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  unfold analytic_truncation_order
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hc.le adj_101]

theorem exponential_estimate : analytic_order_condition_3 := by
  intro p N T l w _ hl hw hwl mat_106 hT _ h_lt_359 h_le_5949
  have hlo_200 : 0 < l := by linarith
  have level_ne_one : 1 ≤ l := by linarith
  have pol_110 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ level_ne_one) hT
  have adj_101 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have lie_103 : N ≠ 0 := by
    rintro rfl
    have h0 : (T : ℝ) ^ 2 ≤ 0 := by exact_mod_cast (show T ^ 2 ≤ 0 by simpa using h_le_5949)
    nlinarith
  have h_ne_zero_861 : 0 ≤ 5 * analytic_growth_factor p N T l w / exp (-(3 * l ^ 2 * T)) := by
    unfold analytic_growth_factor; positivity
  have hA := normalized_growth_factor_bound hl hw hwl mat_106 h_lt_359 hT
  have hE := uni_113 (T := T) hlo_200
  have hu : l ^ 2 * (T / l ^ 5) * 10 ^ 24 ≤ T := by
    have h3 : (10 : ℝ) ^ 24 ≤ l ^ 3 := by
      calc (10 : ℝ) ^ 24 = (10 ^ 8) ^ 3 := by norm_num
        _ ≤ l ^ 3 := by gcongr
    have h : l ^ 2 * (T / l ^ 5) = T / l ^ 3 := by
      rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [h, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h3 adj_101
  have h_iff_20 : (10 : ℝ) ^ 104 * l ^ 2 ≤ T := by
    have h13 : (10 : ℝ) ^ 104 ≤ l ^ 13 := by
      calc (10 : ℝ) ^ 104 = (10 ^ 8) ^ 13 := by norm_num
        _ ≤ l ^ 13 := by gcongr
    calc (10 : ℝ) ^ 104 * l ^ 2 ≤ l ^ 13 * l ^ 2 := by gcongr
      _ = l ^ 15 := by ring
      _ ≤ T := hT
  have h_le_1146 : (T : ℝ) ^ 2 ≤ 10 ^ 13 * N := by exact_mod_cast h_le_5949
  have hlo_102 : ((2 * (analytic_truncation_order l T * (2 * T)) : ℕ) : ℝ) * (4 * l ^ 2 * T) ≤ N * (T * log 2) := by
    have s1 := mul_le_mul_of_nonneg_right hE (by positivity : (0 : ℝ) ≤ 4 * l ^ 2 * T)
    have s2 : 4 * T * (2 * (T / l ^ 5) + 3) * (4 * l ^ 2 * T) =
        32 * T ^ 2 * (l ^ 2 * (T / l ^ 5)) + 48 * (l ^ 2 * T ^ 2) := by ring
    have mul_vec_eq_zero_of_det_ne_zero := mul_le_mul_of_nonneg_left hu (sq_nonneg (T : ℝ))
    have determinant_product_equations_of_pos := mul_le_mul_of_nonneg_right h_iff_20 (sq_nonneg (T : ℝ))
    have det_102 := mul_le_mul_of_nonneg_right h_le_1146 adj_101
    have dominates_ackermann_of_graded_generators := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (mul_nonneg (Nat.cast_nonneg N) adj_101 : (0 : ℝ) ≤ N * T)
    have inv_seven_mem_valuation_subring : (0 : ℝ) ≤ N * T := mul_nonneg (Nat.cast_nonneg N) adj_101
    have h_loc_5823 : (0 : ℝ) ≤ T ^ 3 := pow_nonneg adj_101 3
    nlinarith
  calc (5 * analytic_growth_factor p N T l w / exp (-(3 * l ^ 2 * T))) ^ (2 * (analytic_truncation_order l T * (2 * T)))
      ≤ exp (4 * l ^ 2 * T) ^ (2 * (analytic_truncation_order l T * (2 * T))) := by gcongr
    _ = exp (((2 * (analytic_truncation_order l T * (2 * T)) : ℕ) : ℝ) * (4 * l ^ 2 * T)) := by
        rw [← Real.exp_nat_mul]
    _ ≤ exp (N * (T * log 2)) := Real.exp_le_exp.mpr hlo_102
    _ = (exp (log 2) ^ T) ^ N := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    _ = ((2 : ℝ) ^ T) ^ N := by rw [Real.exp_log two_pos]
    _ < (((2 ^ T : ℕ) : ℝ) + 1) ^ N := by
        push_cast
        exact pow_lt_pow_left₀ (by linarith) (by positivity) lie_103

end Corollaries_1.zilber_pink_conjecture_1.ContinuousFamily
