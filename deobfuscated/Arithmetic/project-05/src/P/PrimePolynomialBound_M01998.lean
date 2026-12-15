module
public import P.PrimeBound_M29757

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

private lemma le_inv_fourth_of_power_bounds {c F r : ℝ} (hc : 0 < c) (hF : 0 < F)
    (hei_109 : c * F ^ (1 - (1 / 4) : ℝ) ≤ r) (height_linear_forms_le : r ^ 2 ≤ F) : F ≤ c⁻¹ ^ 4 := by
  set x : ℝ := F ^ (1 / 4 : ℝ) with h_arg_1444
  have hx : 0 < x := Real.rpow_pos_of_pos hF _
  have h_le_4468 : x ^ 4 = F := by
    rw [h_arg_1444, ← Real.rpow_natCast, ← Real.rpow_mul hF.le]; norm_num
  have hx3 : F ^ (1 - (1 / 4) : ℝ) = x ^ 3 := by
    rw [h_arg_1444, ← Real.rpow_natCast, ← Real.rpow_mul hF.le]; norm_num
  rw [hx3] at hei_109
  have hsq : (c * x ^ 3) ^ 2 ≤ x ^ 4 :=
    (pow_le_pow_left₀ (by positivity) hei_109 2).trans (h_le_4468 ▸ height_linear_forms_le)
  have h_le_1978 : (c * x) ^ 2 * x ^ 4 ≤ 1 * x ^ 4 := by
    linarith [show (c * x ^ 3) ^ 2 = (c * x) ^ 2 * x ^ 4 by ring]
  have hcx : c * x ≤ 1 := by nlinarith [le_of_mul_le_mul_right h_le_1978 (pow_pos hx 4), mul_pos hc hx]
  have hxc : x ≤ c⁻¹ := by rw [← one_div, le_div_iff₀ hc]; linarith
  rw [← h_le_4468]
  exact pow_le_pow_left₀ hx.le hxc 4

theorem prime_polynomial_bound_8 : prime_polynomial_count_condition_1 := by
  intro h_loc_12449 h_loc_1568
  obtain ⟨c, hc, hb⟩ := h_loc_1568 (1 / 4) (by norm_num)
  refine (Set.finite_Iic (⌈c⁻¹ ^ 4⌉₊ + 1)).subset fun n hn => ?_
  have hpos : 0 < Nat.fib n := hn.1
  have hn1 : 1 ≤ n := Nat.fib_pos.mp hpos
  have height_linear_forms_le : naturalRadical_1 (Nat.fib n) ^ 2 ≤ Nat.fib n := h_loc_12449 2 _ hn
  have hle := le_inv_fourth_of_power_bounds hc (by exact_mod_cast hpos) (hb n hn1)
    (by exact_mod_cast height_linear_forms_le)
  have hceil : Nat.fib n ≤ ⌈c⁻¹ ^ 4⌉₊ := by exact_mod_cast hle.trans (Nat.le_ceil _)
  have := Nat.le_fib_add_one n
  simp only [Set.mem_Iic]
  omega

end Corollaries_1
