module

public import P.SmoothMollifierCommutatorDerivBound_M36208

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.local_sum_add_base_le_bound

open ExtendedRiemannHypothesis_1 ExtendedRiemannHypothesis_1.DiscreteScaleBounds

theorem ten_le_quartic_coordinate (A x : ℝ) : 10 ≤ quartic_coordinate A x := by
  unfold quartic_coordinate; omega

theorem two_rpow_mul_logb {A x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ ((2 * A + 7) * Real.logb 2 x) = x ^ (2 * A + 7) := by
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx]

theorem polynomial_le_two_pow_quartic {A x : ℝ} (hA : 0 ≤ A) (hx : 1 ≤ x) :
    2 ^ 10 * x ^ (2 * A + 7) ≤ (2 : ℝ) ^ quartic_coordinate A x := by
  have hy : 0 ≤ (2 * A + 7) * Real.logb 2 x :=
    mul_nonneg (by linarith) (Real.logb_nonneg (by norm_num) hx)
  have h1 : x ^ (2 * A + 7) ≤ (2 : ℝ) ^ (⌈(2 * A + 7) * Real.logb 2 x⌉₊ : ℝ) := by
    rw [← two_rpow_mul_logb (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  rw [Real.rpow_natCast] at h1
  unfold quartic_coordinate
  rw [pow_add]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) ⌈(2 * A + 7) * Real.logb 2 x⌉₊]

theorem two_pow_quartic_coordinate_le {A x : ℝ} (hA : 0 ≤ A) (hx : 1 ≤ x) :
    (2 : ℝ) ^ quartic_coordinate A x ≤ 2 ^ 11 * x ^ (2 * A + 7) := by
  have hy : 0 ≤ (2 * A + 7) * Real.logb 2 x :=
    mul_nonneg (by linarith) (Real.logb_nonneg (by norm_num) hx)
  have h1 : (2 : ℝ) ^ (⌈(2 * A + 7) * Real.logb 2 x⌉₊ : ℝ) ≤ 2 * x ^ (2 * A + 7) := by
    rw [← two_rpow_mul_logb (by linarith)]
    calc (2 : ℝ) ^ (⌈(2 * A + 7) * Real.logb 2 x⌉₊ : ℝ) ≤ (2 : ℝ) ^ ((2 * A + 7) * Real.logb 2 x + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.ceil_lt_add_one hy).le
      _ = 2 * (2 : ℝ) ^ ((2 * A + 7) * Real.logb 2 x) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
  rw [Real.rpow_natCast] at h1
  unfold quartic_coordinate
  rw [pow_add]
  have : (2 : ℝ) ^ 11 = 2 * 2 ^ 10 := by norm_num
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) 10]

theorem quartic_coordinate_le_log {A x : ℝ} (hA : 0 ≤ A) (hx : 1 ≤ x) :
    (quartic_coordinate A x : ℝ) ≤ (2 * A + 7) * Real.logb 2 x + 11 := by
  have hy : 0 ≤ (2 * A + 7) * Real.logb 2 x :=
    mul_nonneg (by linarith) (Real.logb_nonneg (by norm_num) hx)
  unfold quartic_coordinate
  push_cast
  linarith [Nat.ceil_lt_add_one hy]

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.local_sum_add_base_le_bound
