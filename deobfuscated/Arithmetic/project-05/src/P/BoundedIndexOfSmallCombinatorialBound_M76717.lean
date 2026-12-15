module
public import P.FactorizationEqProgressionCount_M49491

@[expose] public section

namespace Corollaries_1

theorem bounded_index_of_small_combinatorial_bound : ∃ K : ℕ, ∀ n d k y l : ℕ, admissible_counting_parameters n d k y l → 3 ≤ l →
    combinatorial_bound n d k * combinatorial_bound n d k < k ^ 3 → k < K := by
  refine ⟨64, fun n d k y l h hl hH => ?_⟩
  by_contra hk
  push Not at hk
  obtain ⟨hn, has_matrix_derivative_at_ratio, -, -, hy⟩ := h
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (k / 2) (by omega)
  have hpk : p ≤ k := by omega
  have hkp : k < 2 * p := by omega
  set H := combinatorial_bound n d k with h_arg_11003
  have factorial_smul_divided_power : d < p := by
    by_contra hd
    push Not at hd
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h_loc_17746 : m * p ≤ H := by
      simp only [h_arg_11003, combinatorial_bound, Nat.add_sub_cancel]
      exact (Nat.mul_le_mul_left m hd).trans (Nat.le_add_left _ _)
    have h1 : m * (m + 2) ≤ 2 * (m * p) := by
      rw [← mul_assoc, mul_comm 2 m, mul_assoc]
      exact Nat.mul_le_mul_left m (by omega)
    have h2 : (m * (m + 2)) * (m * (m + 2)) < 4 * (m + 1) ^ 3 := by
      have := Nat.mul_le_mul h1 h1
      have := Nat.mul_le_mul h_loc_17746 h_loc_17746
      nlinarith
    have hm : 63 ≤ m := by omega
    nlinarith [Nat.mul_le_mul hm hm]
  have hpd : p.Coprime d := Nat.coprime_of_lt_prime has_matrix_derivative_at_ratio.ne' factorial_smul_divided_power hp
  have hHp : H < p ^ 2 := by
    have h4 : H * H < p ^ 2 * p ^ 2 := by
      have h_le_8537 : 16 * k ^ 3 ≤ k ^ 4 := by
        rw [pow_succ k 3, mul_comm (k ^ 3) k]
        exact Nat.mul_le_mul_right _ (by omega)
      have : k ^ 4 ≤ (2 * p) ^ 4 := Nat.pow_le_pow_left hkp.le 4
      nlinarith
    exact Nat.mul_self_lt_mul_self_iff.mp h4
  have h_loc_18314 := factorization_eq_progression_count (d := d) k hn hp hHp
  have hlo := div_le_card_progression (d := d) n k hp.pos hpd
  have hhi := card_dvd_progression_le (d := d) n k hp.pos hpd
  have h_loc_4766 : k / p = 1 := by
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hy, Nat.factorization_pow] at h_loc_18314
  simp only [Finsupp.smul_apply, smul_eq_mul] at h_loc_18314
  rw [h_loc_4766] at hlo hhi
  rcases Nat.eq_zero_or_pos (y.factorization p) with h0 | h0
  · rw [h0, mul_zero] at h_loc_18314
    omega
  · have : 3 ≤ l * y.factorization p := le_trans hl (Nat.le_mul_of_pos_right l h0)
    omega

end Corollaries_1
