module
public import P.PrescribedLocalFactors_M01398

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module

theorem log_pow_le_mul_eighth_power {x : ℝ} (hx : 1 ≤ x) (m : ℕ) :
    log x ^ m ≤ (8 * m) ^ m * x ^ (1 / 8 : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 8)
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h_le_4931 : (0 : ℝ) < 8 * m := by positivity
    set t := log x / (8 * m) with ht
    have exc_101 : 0 ≤ t := div_nonneg (Real.log_nonneg hx) h_le_4931.le
    have hte : t ≤ exp t := by linarith [Real.add_one_le_exp t]
    have exh_100 : log x = 8 * m * t := by rw [ht]; field_simp
    have ten_101 : t ^ m ≤ exp t ^ m := pow_le_pow_left₀ exc_101 hte m
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : exp t ^ m = x ^ (1 / 8 : ℝ) := by
      rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (by linarith), exh_100]
      congr 1
      ring
    rw [exh_100, mul_pow, ← parabolic_lie_automorphism_exp_of_nilpotent_ad]
    exact mul_le_mul_of_nonneg_left ten_101 (by positivity)

end Corollaries_1
