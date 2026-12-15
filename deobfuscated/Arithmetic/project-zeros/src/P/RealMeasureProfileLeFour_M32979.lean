module
public import P.PrimeScale_M40988
public import Mathlib

@[expose] public section

noncomputable section
namespace com_125.ValuativeRankOneBounds

theorem mul_measure_profile (y : ℝ) : y * real_measure_profile y = 1 - (max (1 - y) 0) ^ 4 := by
  rcases eq_or_ne y 0 with rfl | hy
  · norm_num [real_measure_profile]
  · rw [real_measure_profile, mul_div_assoc']
    exact mul_div_cancel_left₀ _ hy

theorem real_measure_profile_nonneg_1 {y : ℝ} (hy : 0 < y) : 0 ≤ real_measure_profile y := by
  have h1 : max (1 - y) 0 ≤ 1 := max_le (by linarith) zero_le_one
  have h4 : (max (1 - y) 0) ^ 4 ≤ 1 := pow_le_one₀ (le_max_right _ _) h1
  exact div_nonneg (by linarith) hy.le

theorem real_measure_profile_le_four_1 {y : ℝ} (hy : 0 < y) : real_measure_profile y ≤ 4 := by
  rw [real_measure_profile, div_le_iff₀ hy]
  rcases le_or_gt 1 y with h | h
  · rw [max_eq_right (by linarith)]
    norm_num
    linarith
  · rw [max_eq_left (by linarith)]
    nlinarith [sq_nonneg y, mul_nonneg (sq_nonneg y) (sq_nonneg (y - 2))]

theorem monotone_mul_measure_profile : Monotone fun y : ℝ => y * real_measure_profile y := by
  intro a b hab
  simp only [mul_measure_profile]
  have h : max (1 - b) 0 ≤ max (1 - a) 0 := max_le_max (by linarith) le_rfl
  have h4 : (max (1 - b) 0) ^ 4 ≤ (max (1 - a) 0) ^ 4 := pow_le_pow_left₀ (le_max_right _ _) h 4
  linarith

end com_125.ValuativeRankOneBounds
