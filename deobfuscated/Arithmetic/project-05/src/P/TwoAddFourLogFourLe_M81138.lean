module
public import P.ScaledPowLtFactorial_M65462
public import P.FactorialShiftLogBound_M04541

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1

open scoped Nat

namespace effective_factorial_shift_bound

theorem two_add_four_log_four_le : 2 + 4 * Real.log 4 ≤ Real.log 2400 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h_loc_22203 : Real.log 2400 = Real.log (2400 / 256) + 8 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have he : Real.exp 2 ≤ 2400 / 256 := by
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hl : 2 ≤ Real.log (2400 / 256) := (Real.le_log_iff_exp_le (by norm_num)).mpr he
  rw [h4, h_loc_22203]
  linarith

theorem four_log_four_le_six : 4 * Real.log 4 ≤ 6 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [h4]
  linarith [Real.log_two_lt_d9]

end effective_factorial_shift_bound

open effective_factorial_shift_bound w_arith.FiniteIndexFilters.factorial_shift_log_lower_bound in
theorem factorial_shift_estimate : effective_factorial_shift_bound := by
  intro hR hLog K₀ hK b hb n hn
  unfold logarithmic_size_bound at hn
  have hn1 : b.natAbs < n := by omega
  have hnA : 2400 * ((K₀ + 1) * b.natAbs ^ 3) ^ 2 ≤ n := by omega
  have h_le_5527 := factorial_shift_log_bound hR hK hb hn1
  rw [abs_of_nonneg (Nat.cast_nonneg K₀)] at h_le_5527
  set A : ℝ := ((K₀ : ℝ) + 1) * |(b : ℝ)| ^ 3 with hA
  set P := log_parameter_integrality ((Nat.factorial n : ℤ) + b).natAbs with hP
  have h_le_4427 : |(b : ℝ)| = (b.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by
    rw [h_le_4427]
    exact_mod_cast Int.natAbs_pos.mpr hb
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (by linarith [(Nat.cast_nonneg K₀ : (0 : ℝ) ≤ K₀)]) (one_le_pow₀ hb1)
  have h_le_1322 : 2400 * A ^ 2 ≤ (n : ℝ) := by
    rw [hA, h_le_4427]
    exact_mod_cast hnA
  have hx1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hy : 2 + 4 * Real.log 4 + 2 * Real.log A ≤ Real.log n := by
    have hl := Real.log_le_log (by positivity) h_le_1322
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
    push_cast at hl
    linarith [two_add_four_log_four_le]
  have hpos : (0 : ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  have exh_100 := Real.log_le_log hpos h_le_5527
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at exh_100
  push_cast at exh_100
  have height_matrix_bound_of_local_estimates := hLog n
  have hL : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have ha : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have h1 : (n : ℝ) * (2 + 4 * Real.log 4 + 2 * Real.log A) ≤ (n : ℝ) * Real.log n :=
    mul_le_mul_of_nonneg_left hy (by linarith)
  have h2 : Real.log A ≤ (n : ℝ) * Real.log A := by nlinarith
  have h3 : (n : ℝ) * Real.log n ≤ 4 * Real.log 4 * P := by nlinarith
  have h4 : 4 * Real.log 4 * (P : ℝ) ≤ 6 * P :=
    mul_le_mul_of_nonneg_right four_log_four_le_six hP0
  linarith

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
