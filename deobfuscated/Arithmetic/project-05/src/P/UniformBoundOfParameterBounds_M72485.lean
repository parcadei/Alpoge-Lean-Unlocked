module
public import P.PolynomialLogBound_M17103

@[expose] public section

namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1

open Real

namespace exp_log_le_pow

theorem one_add_log_le_three_mul_log {H : ℝ} (hH : 2 ≤ H) : 1 + log H ≤ 3 * log H := by
  have h2 : log 2 ≤ log H := Real.log_le_log (by norm_num) hH
  have h2' := Real.log_two_gt_d9
  linarith

theorem uni_113 {q A n : ℕ} {H : ℝ} (hH : 2 ≤ H) :
    ((q : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + log H) ≤ ((3 * q * A : ℕ) : ℝ) * log H := by
  have hL := one_add_log_le_three_mul_log hH
  have exh_100 : 0 ≤ log H := Real.log_nonneg (by linarith)
  have hpos : 0 ≤ 1 + log H := by linarith
  have hinv : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  calc ((q : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + log H) ≤ q * A * (1 + log H) := by
        gcongr
        linarith
    _ ≤ q * A * (3 * log H) := by gcongr
    _ = ((3 * q * A : ℕ) : ℝ) * log H := by push_cast; ring

end exp_log_le_pow

open exp_log_le_pow in
theorem exp_log_power_bound : exp_log_le_pow := by
  intro q H A n hH
  have h_le_7456 : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have h_lt_1015 : (0 : ℝ) < H := by linarith
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos h_lt_1015, mul_comm (log (H : ℝ))]
  exact Real.exp_le_exp.mpr (uni_113 h_le_7456)

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
