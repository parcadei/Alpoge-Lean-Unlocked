import P.ArithmeticConditionOfPrimeReduction_M03282

namespace w_arith.E.FlatUltrafilterModel
open w_arith.E

theorem permutation_bound_le_exponential (n : ℕ) : permutation_bound_condition 2000 n ≤ 2 ^ 110 * (2 ^ n) ^ 24 := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 2 ^ n := ⟨_, rfl⟩
  rw [← hA]
  have hnA : n < A := hA ▸ Nat.lt_two_pow_self (n := n)
  have hA1 : 1 ≤ A := hA ▸ Nat.one_le_two_pow
  have hle : ∀ i j : ℕ, i ≤ j → A ^ i ≤ A ^ j := fun i j h => Nat.pow_le_pow_right hA1 h
  have hm : mem_sup_multiples_iff 2000 n ≤ 2001 * A := by
    unfold mem_sup_multiples_iff
    exact max_le (max_le (by omega) (by omega)) (by omega)
  have h_le_5398 : 1755 ^ n ≤ A ^ 11 := by
    calc 1755 ^ n ≤ 2048 ^ n := Nat.pow_le_pow_left (by norm_num) n
      _ = A ^ 11 := by
        rw [hA, show (2048 : ℕ) = 2 ^ 11 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have h_loc_24500 : A ^ 1 ≤ A ^ 11 := hle 1 11 (by norm_num)
  have residue_bound : A ^ 0 ≤ A ^ 11 := hle 0 11 (by norm_num)
  rw [pow_one] at h_loc_24500
  rw [pow_zero] at residue_bound
  have hb : auxiliary_coefficient_bound 2000 n ≤ 2023 * A ^ 11 := by
    unfold auxiliary_coefficient_bound
    omega
  have hc : bounded_projection_weight n = 1729 * A := by unfold bounded_projection_weight; rw [hA]
  have hbc : auxiliary_coefficient_bound 2000 n * bounded_projection_weight n ≤ 3497767 * A ^ 12 := by
    calc auxiliary_coefficient_bound 2000 n * bounded_projection_weight n ≤ (2023 * A ^ 11) * (1729 * A) := Nat.mul_le_mul hb hc.le
      _ = 3497767 * A ^ 12 := by ring
  have h_le_229 : A ^ 1 ≤ A ^ 12 := hle 1 12 (by norm_num)
  have hle_128 : A ^ 11 ≤ A ^ 12 := hle 11 12 (by norm_num)
  have ad_mul_vec_eq_zero_2 : A ^ 0 ≤ A ^ 12 := hle 0 12 (by norm_num)
  rw [pow_one] at h_le_229
  rw [pow_zero] at ad_mul_vec_eq_zero_2
  have hC : prime_level_bound 2000 n ≤ 3497767 * A ^ 12 := by
    unfold prime_level_bound
    exact max_le hbc (by omega)
  have hK : modular_index_bound 2000 n ≤ 7016064 * A ^ 12 := by
    unfold modular_index_bound
    omega
  have hK2 : modular_index_bound 2000 n ^ 2 ≤ 7016064 ^ 2 * A ^ 24 := by
    calc modular_index_bound 2000 n ^ 2 ≤ (7016064 * A ^ 12) ^ 2 := Nat.pow_le_pow_left hK 2
      _ = 7016064 ^ 2 * A ^ 24 := by ring
  have hm1 : mem_sup_multiples_iff 2000 n + 1 ≤ 2002 * A := by omega
  have thr_100 : (mem_sup_multiples_iff 2000 n + 1) ^ 3 ≤ 2002 ^ 3 * A ^ 3 := by
    calc (mem_sup_multiples_iff 2000 n + 1) ^ 3 ≤ (2002 * A) ^ 3 := Nat.pow_le_pow_left hm1 3
      _ = 2002 ^ 3 * A ^ 3 := by ring
  have h_le_31 : A ^ 1 ≤ A ^ 24 := hle 1 24 (by norm_num)
  have h_le_875 : A ^ 3 ≤ A ^ 24 := hle 3 24 (by norm_num)
  have h_le_4156 : A ^ 12 ≤ A ^ 24 := hle 12 24 (by norm_num)
  have h_le_4232 : A ^ 0 ≤ A ^ 24 := hle 0 24 (by norm_num)
  rw [pow_one] at h_le_31
  rw [pow_zero] at h_le_4232
  unfold permutation_bound_condition
  norm_num at hK2 thr_100 ⊢
  omega

theorem base_condition_holds_2 : submodule_expr_le_auxiliary_constant := by
  intro n m hnm
  unfold SubmoduleExpr auxiliaryConstant_1
  have h2 : 2 * permutation_bound_condition 2000 n ≤ 2 ^ (100000 * m + 100000) := by
    have hr := permutation_bound_le_exponential n
    calc 2 * permutation_bound_condition 2000 n ≤ 2 * (2 ^ 110 * (2 ^ n) ^ 24) := Nat.mul_le_mul_left 2 hr
      _ = 2 ^ (24 * n + 111) := by
        rw [← pow_mul, pow_add, Nat.mul_comm n 24]
        ring
      _ ≤ 2 ^ (100000 * m + 100000) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 3 ^ permutation_bound_condition 2000 n ≤ 4 ^ permutation_bound_condition 2000 n := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (2 * permutation_bound_condition 2000 n) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ 2 ^ (100000 * m + 100000) := Nat.pow_le_pow_right (by norm_num) h2

end w_arith.E.FlatUltrafilterModel
