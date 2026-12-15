import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878
import P.BaseConditionHolds_M52441

namespace w_arith.E.RationalUltrascale
open w_arith.E

theorem hundred_mul_cube_le_pow_two (m : ℕ) : 100 * m ^ 3 ≤ 2 ^ (3 * m + 7) := by
  have hm : m ^ 3 ≤ (2 ^ m) ^ 3 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := m)).le 3
  calc 100 * m ^ 3 ≤ 2 ^ 7 * (2 ^ m) ^ 3 := Nat.mul_le_mul (by norm_num) hm
    _ = 2 ^ (3 * m + 7) := by rw [← pow_mul, ← pow_add, Nat.mul_comm m 3, Nat.add_comm]

theorem cubic_pow_le_two_pow (m k : ℕ) : (100 * m ^ 3) ^ k ≤ 2 ^ ((3 * m + 7) * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (hundred_mul_cube_le_pow_two m) k

theorem twice_cubic_power_le_pow_two (m : ℕ) :
    2 * (100 * m ^ 3) ^ 200 ≤ 2 ^ (100000 * m + 100000) :=
  calc 2 * (100 * m ^ 3) ^ 200 ≤ 2 * 2 ^ ((3 * m + 7) * 200) :=
        Nat.mul_le_mul_left 2 (cubic_pow_le_two_pow m 200)
    _ = 2 ^ ((3 * m + 7) * 200 + 1) := (pow_succ' 2 _).symm
    _ ≤ 2 ^ (100000 * m + 100000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem log_auxiliary_constant (m : ℕ) : Real.log (auxiliaryConstant_1 m : ℝ) = (2 : ℝ) ^ (100000 * m + 100000) * Real.log 2 := by
  simp only [auxiliaryConstant_1, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

theorem auxiliary_constant_log_bounds : real_comparison_condition := by
  intro n m J hnm blo_104
  have hP : (0 : ℝ) < (auxiliaryConstant_1 m : ℝ) := by
    have : 0 < auxiliaryConstant_1 m := by unfold auxiliaryConstant_1; exact Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero)
    exact_mod_cast this
  refine ⟨((Nat.cast_le (α := ℝ)).2 (w_arith.E.FlatUltrafilterModel.base_condition_holds_2 n m hnm)).trans blo_104, ?_, ?_⟩
  · have exh_100 : Real.log (auxiliaryConstant_1 m : ℝ) ≤ Real.log J := Real.log_le_log hP blo_104
    rw [log_auxiliary_constant] at exh_100
    have hR : (2 : ℝ) * ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ (2 : ℝ) ^ (100000 * m + 100000) := by
      exact_mod_cast twice_cubic_power_le_pow_two m
    have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h_ne_zero_861 : (0 : ℝ) ≤ (2 : ℝ) ^ (100000 * m + 100000) := pow_nonneg zero_le_two _
    have h_loc_24386 : (0 : ℝ) ≤ ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 := pow_nonneg (Nat.cast_nonneg _) _
    generalize (2 : ℝ) ^ (100000 * m + 100000) = A at hR h_ne_zero_861 exh_100
    generalize ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 = X at hR h_loc_24386 ⊢
    calc X ≤ A * (1 / 2) := by linarith
      _ ≤ A * Real.log 2 := mul_le_mul_of_nonneg_left hl h_ne_zero_861
      _ ≤ Real.log J := exh_100
  · have hE : (3 * m + 7) * 12 ≤ 2 ^ (100000 * m + 100000) := by
      have := Nat.lt_two_pow_self (n := 100000 * m + 100000)
      omega
    unfold auxiliaryConstant_1
    exact (cubic_pow_le_two_pow m 12).trans (Nat.pow_le_pow_right (by norm_num) hE)

theorem nonnegative_log_estimate_1 : real_norm_condition := fun _ => auxiliary_constant_log_bounds

end w_arith.E.RationalUltrascale
