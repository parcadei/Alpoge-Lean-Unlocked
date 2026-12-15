module
public import P.PrimeIdealExtensionStep_M04317

@[expose] public section

noncomputable section



namespace w_arith.scalar_extension_condition_1

private theorem quarter_le_liouville_fract : (1 / 4 : ℝ) ≤ Int.fract (liouvilleNumber 2) := by
  have hm : (1 : ℝ) < 2 := by norm_num
  have hL := LiouvilleNumber.partialSum_add_remainder hm 2
  have hpos := LiouvilleNumber.remainder_pos hm 2
  have hlt := LiouvilleNumber.remainder_lt 2 (m := (2 : ℝ)) le_rfl
  have hS : LiouvilleNumber.partialSum 2 2 = 5 / 4 := by
    simp [LiouvilleNumber.partialSum, Finset.sum_range_succ, Nat.factorial]
    norm_num
  rw [hS] at hL
  norm_num [Nat.factorial] at hlt
  have hfl : ⌊liouvilleNumber 2⌋ = 1 := by
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  rw [Int.fract, hfl]
  push_cast
  linarith

theorem norm_inv_difference_le {D j k : ℕ} (hj : j ≤ D) (hk : k ≤ D) (hjk : j ≠ k) :
    ‖(prime_ideal_extension_step j - prime_ideal_extension_step k)⁻¹‖ ≤ 4 * ((D : ℝ) + 1) ^ 2 := by
  set τ := Int.fract (liouvilleNumber 2) with hτ
  have h_loc_17262 : (1 / 4 : ℝ) ≤ τ := quarter_le_liouville_fract
  have h_le_4907 : (0 : ℝ) < τ := by linarith
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have val_151 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsub : prime_ideal_extension_step j - prime_ideal_extension_step k = ((τ * ((k : ℝ) - j) / (((j : ℝ) + 1) * ((k : ℝ) + 1)) : ℝ) : ℂ) := by
    simp only [prime_ideal_extension_step, ← hτ, ← Complex.ofReal_sub]
    congr 1
    field_simp
    ring
  have hkj : (1 : ℝ) ≤ |(k : ℝ) - j| := by
    have : (k : ℤ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Ne.symm hjk))
    have h1 : (1 : ℤ) ≤ |(k : ℤ) - j| := Int.one_le_abs this
    exact_mod_cast h1
  have h_le_1623 : (j : ℝ) + 1 ≤ (D : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hj
  have h_ne_93 : (k : ℝ) + 1 ≤ (D : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
  rw [hsub, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos h_le_4907,
    abs_of_pos (mul_pos hj1 val_151), inv_div]
  have hden : (0 : ℝ) < τ * |(k : ℝ) - j| := mul_pos h_le_4907 (by linarith)
  rw [div_le_iff₀ hden]
  calc ((j : ℝ) + 1) * ((k : ℝ) + 1) ≤ ((D : ℝ) + 1) * ((D : ℝ) + 1) :=
        mul_le_mul h_le_1623 h_ne_93 val_151.le (by positivity)
    _ = 4 * ((D : ℝ) + 1) ^ 2 * (1 / 4) * 1 := by ring
    _ ≤ 4 * ((D : ℝ) + 1) ^ 2 * (τ * |(k : ℝ) - j|) := by
        rw [mul_assoc (4 * ((D : ℝ) + 1) ^ 2)]
        gcongr

end w_arith.scalar_extension_condition_1
