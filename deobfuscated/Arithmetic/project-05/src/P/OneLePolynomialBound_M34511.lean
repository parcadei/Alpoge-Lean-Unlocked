module
public import P.PrimeFactorCondition_M77324

@[expose] public section

namespace Corollaries_1.power_nonresonance

open Finset Real

private theorem one_le_polynomial_bound (K : ℕ → ℕ → ℕ → ℕ) (a b : ℕ) :
    1 ≤ polynomial_pair_bound_1 K a b := by
  unfold polynomial_pair_bound_1 polynomial_count_bound iterated_polynomial_family_bound
  exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

private theorem half_lt_squarefree_density : (1 : ℝ) / 2 < 6 / π ^ 2 := by
  have hpi := Real.pi_lt_d2
  have hpos := Real.pi_pos
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

theorem prime_polynomial_density_estimate : prime_polynomial_global_condition := by
  intro h_loc_18314 K hK a N L hN h_loc_4797 h_loc_21568
  have hbound := h_loc_18314 K hK a 1 N L hN h_loc_4797 h_loc_21568
  have hN1 : 1 ≤ N := le_trans (one_le_polynomial_bound K a 1) hN
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · subst h0
      rw [zero_pow (Nat.succ_ne_zero a)] at h_loc_4797
      omega
    · exact h0
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  by_contra eva_108
  push Not at eva_108
  have hempty : {m ∈ Ioc N (N + L) | Squarefree m} = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun m hm hsq => eva_108 m hm hsq
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
    abs_of_pos (by positivity)] at hbound
  have hlt : (1 : ℝ) / 2 * L < 6 / π ^ 2 * L :=
    mul_lt_mul_of_pos_right half_lt_squarefree_density hLr
  have hb : (L : ℝ) / ((1 : ℕ) + 1) = 1 / 2 * L := by norm_num; ring
  rw [hb] at hbound
  linarith

end Corollaries_1.power_nonresonance
