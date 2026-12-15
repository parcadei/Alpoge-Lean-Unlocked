module

public import Mathlib

@[expose] public section

namespace Ari_102.LogarithmicBounds
variable {q t μ : ℝ}
theorem pow_mul_mem_of_span_mul_le (hq : 1 < q) (ht : 0 < t) (hμ : 0 < μ) :
    t ≤ μ * q ^ ⌈Real.logb q (t / μ)⌉ ∧ μ * q ^ ⌈Real.logb q (t / μ)⌉ < q * t := by
  have tan_101 : 0 < q := by linarith
  have hx : 0 < t / μ := div_pos ht hμ
  set k := ⌈Real.logb q (t / μ)⌉
  have hk : q ^ k = q ^ (k : ℝ) := (Real.rpow_intCast q k).symm
  have hb : q ^ Real.logb q (t / μ) = t / μ := Real.rpow_logb tan_101 hq.ne' hx
  constructor
  · have : t / μ ≤ q ^ k := by
      rw [hk, ← hb]
      exact Real.rpow_le_rpow_of_exponent_le hq.le (Int.le_ceil _)
    rw [div_le_iff₀ hμ] at this
    linarith
  · have : q ^ k < t / μ * q := by
      rw [hk, ← hb, ← Real.rpow_add_one tan_101.ne']
      exact Real.rpow_lt_rpow_of_exponent_lt hq (by exact_mod_cast Int.ceil_lt_add_one _)
    rw [div_mul_eq_mul_div, lt_div_iff₀ hμ] at this
    linarith
theorem mul_zpow_le_of_lt (hq : 1 < q) (hμ : 0 < μ) {m n : ℤ} (h : m < n) :
    q * (μ * q ^ m) ≤ μ * q ^ n := by
  have h1 : q ^ (m + 1) ≤ q ^ n := zpow_le_zpow_right₀ hq.le (by omega)
  rw [zpow_add_one₀ (by linarith)] at h1
  nlinarith
theorem plane_interpolation_bound (hq : 1 < q) (hμ : 0 < μ) {m n : ℤ} (hm : t ≤ μ * q ^ m ∧ μ * q ^ m < q * t)
    (hn : t ≤ μ * q ^ n ∧ μ * q ^ n < q * t) : m = n := by
  have tan_101 : 0 < q := by linarith
  rcases lt_trichotomy m n with h | h | h
  · have := mul_zpow_le_of_lt hq hμ h
    nlinarith
  · exact h
  · have := mul_zpow_le_of_lt hq hμ h
    nlinarith

end Ari_102.LogarithmicBounds
