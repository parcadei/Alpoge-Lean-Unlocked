module

public import P.PrimeBound_M29757

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

private theorem radical_sq_le_succ_cube (h_loc_23921 : prime_polynomial_condition_2) (h_loc_12449 : prime_polynomial_condition_1)
    {n : ℕ} (h0 : is_positive_squarefull n) (h1 : is_positive_squarefull (n + 1)) (h2 : is_positive_squarefull (n + 2)) :
    naturalRadical_1 (1 * (n * (n + 2)) * (n + 1) ^ 2) ^ 2 ≤ (n + 1) ^ 3 := by
  obtain ⟨hmul, ten_101, -, -⟩ := h_loc_23921
  have h_loc_1568 : naturalRadical_1 (1 * (n * (n + 2)) * (n + 1) ^ 2) ≤ naturalRadical_1 n * naturalRadical_1 (n + 2) * naturalRadical_1 (n + 1) := by
    rw [one_mul]
    calc naturalRadical_1 (n * (n + 2) * (n + 1) ^ 2) ≤ naturalRadical_1 (n * (n + 2)) * naturalRadical_1 ((n + 1) ^ 2) := hmul _ _
      _ ≤ naturalRadical_1 n * naturalRadical_1 (n + 2) * naturalRadical_1 (n + 1) := by
        rw [ten_101 _ _ two_pos]
        exact Nat.mul_le_mul_right _ (hmul _ _)
  calc naturalRadical_1 (1 * (n * (n + 2)) * (n + 1) ^ 2) ^ 2
      ≤ (naturalRadical_1 n * naturalRadical_1 (n + 2) * naturalRadical_1 (n + 1)) ^ 2 := Nat.pow_le_pow_left h_loc_1568 2
    _ = naturalRadical_1 n ^ 2 * naturalRadical_1 (n + 2) ^ 2 * naturalRadical_1 (n + 1) ^ 2 := by ring
    _ ≤ n * (n + 2) * (n + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (h_loc_12449 2 n h0) (h_loc_12449 2 _ h2)) (h_loc_12449 2 _ h1)
    _ ≤ (n + 1) ^ 3 := by nlinarith

theorem prime_polynomial_growth : prime_factor_bound_1 := by
  intro h_loc_23921 h_loc_12449 K habc n h0 h1 h2
  have hR := radical_sq_le_succ_cube h_loc_23921 h_loc_12449 h0 h1 h2
  have h_loc_3967 := habc 1 (n * (n + 2)) ((n + 1) ^ 2) one_pos (Nat.mul_pos h0.1 (by omega))
    (Nat.coprime_one_left _) (by ring)
  have hlo_102 : ((n : ℝ) + 1) ^ 2 ≤
      K * (naturalRadical_1 (1 * (n * (n + 2)) * (n + 1) ^ 2) : ℝ) ^ (1 + 1 / 6 : ℝ) := by
    exact_mod_cast h_loc_3967
  have hcast : (naturalRadical_1 (1 * (n * (n + 2)) * (n + 1) ^ 2) : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by
    exact_mod_cast hR
  set R := naturalRadical_1 (1 * (n * (n + 2)) * (n + 1) ^ 2)
  set N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by positivity
  have h_mem_710 : (R : ℝ) ^ (1 + 1 / 6 : ℝ) ≤ N ^ (7 / 4 : ℝ) := by
    calc (R : ℝ) ^ (1 + 1 / 6 : ℝ) = ((R : ℝ) ^ 2) ^ (7 / 12 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
          norm_num
      _ ≤ (N ^ 3) ^ (7 / 12 : ℝ) := Real.rpow_le_rpow (by positivity) hcast (by norm_num)
      _ = N ^ (7 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
          norm_num
  have hK : 0 ≤ K := by
    by_contra hK
    have := Real.rpow_nonneg (Nat.cast_nonneg R) (1 + 1 / 6 : ℝ)
    nlinarith
  have h_le_6844 : N ^ (1 / 4 : ℝ) ≤ K := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hN (7 / 4 : ℝ))
    calc N ^ (1 / 4 : ℝ) * N ^ (7 / 4 : ℝ) = N ^ 2 := by
          rw [← Real.rpow_add hN]
          norm_num
      _ ≤ K * N ^ (7 / 4 : ℝ) := hlo_102.trans (mul_le_mul_of_nonneg_left h_mem_710 hK)
  calc ((n + 1 : ℕ) : ℝ) = (N ^ (1 / 4 : ℝ)) ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
        norm_num [N]
    _ ≤ K ^ 4 := pow_le_pow_left₀ (Real.rpow_nonneg hN.le _) h_le_6844 4

end Corollaries_1
